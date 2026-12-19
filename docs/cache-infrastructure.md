# Lake artifact cache infrastructure

Where the build cache lives, who owns it, and which knob feeds which workflow.

## Cloudflare account

The live bucket sits in the `tauceti` account. An R2 custom domain must be in a zone of the
bucket's own account, and `taucetiproject.org` lives there, as does the Riemann-hypothesis
cache (`rh-cache.taucetiproject.org`).

| | |
|---|---|
| Account | `tauceti` (accessible to `kim@lean-fro.org`) |
| Account ID | `ec2169bdf033f56b009956d4b64ba8ef` |
| Dashboard | https://dash.cloudflare.com/ec2169bdf033f56b009956d4b64ba8ef |
| R2 bucket | `hex-cache` |
| Public host | `https://hex-cache.taucetiproject.org` (R2 custom domain) |

The account ID is not a secret: it is the subdomain of the S3 endpoint below. If the dashboard
link 404s, the login you used is not a member of that account.

The previous bucket, `hex-cache` in the `hex` account (`5acf032f740d48aa656788e28cabcf2e`,
public host `pub-1ad7cebeb89e49d5afe6887b57e7956a.r2.dev`), is kept, unused,
until the new host has served a verified `main` publication and restore.

## Endpoints

Reads are anonymous. Lake's download path issues plain unauthenticated `curl` GETs and has no way
to sign them, so the read host must be public; only uploads use a key.

| Purpose | Value | Used by |
|---|---|---|
| `LAKE_CACHE_ARTIFACT_ENDPOINT_PUBLIC` | `https://hex-cache.taucetiproject.org/artifacts` | `ci.yml` read |
| `LAKE_CACHE_REVISION_ENDPOINT_PUBLIC` | `https://hex-cache.taucetiproject.org/revisions` | `ci.yml` read |
| `LAKE_CACHE_ARTIFACT_ENDPOINT` | `https://ec2169bdf033f56b009956d4b64ba8ef.r2.cloudflarestorage.com/hex-cache/artifacts` | `ci.yml` upload |
| `LAKE_CACHE_REVISION_ENDPOINT` | `https://ec2169bdf033f56b009956d4b64ba8ef.r2.cloudflarestorage.com/hex-cache/revisions` | `ci.yml` upload |
| `LAKE_CACHE_KEY`, `HEX_LAKE_CACHE_KEY` (secrets) | `<ACCESS_KEY_ID>:<SECRET>`, read-write | `ci.yml` upload only |

Lake service names: `hex-public` for reads, `hex-r2` for uploads.

## Publisher credential

The GitHub Actions secrets `LAKE_CACHE_KEY` (hex-dev's `ci.yml`) and `HEX_LAKE_CACHE_KEY` (hex-dev
and the released mirrors, set by `scripts/release/provision_cache_secrets.sh`) contain the S3
access-key pair of the non-expiring R2 token **hex-cache-ci** in the `tauceti` account,
restricted to Object Read & Write on `hex-cache`. It has no bucket-administration, Worker, DNS,
Registrar, or billing authority.

When rotating it, create the replacement the same way, store it as
`<ACCESS_KEY_ID>:<SECRET_ACCESS_KEY>` in `~/.config/hex/lake-cache-key`, run
`provision_cache_secrets.sh --rotate`, set `LAKE_CACHE_KEY` on hex-dev to the same value, and
let a fully verified `main` run publish an exact revision before revoking the old token. Do not
put the token value in a repository variable or expose it to pull-request code.

## Read path

GitHub Actions cache is the primary CI read path. Its key is scoped by runner platform, Lean
toolchain, and Lake manifest; pull requests restore the latest compatible snapshot saved by
`main`. The workflow calls the public Lake/R2 cache only when that restore has no match.

Fallback reads go through the R2 custom domain `hex-cache.taucetiproject.org`, which is served
through Cloudflare's CDN without the variable rate limiting of the `r2.dev` development host.

`lake cache get` continues past failed downloads, and `ci.yml` discards its exit status:

```
lake cache get --max-revs=20 --service hex-public --repo kim-em/hex-dev \
  || echo "::warning::lake cache miss for this revision; building from source"
```

The 20-revision window bounds serial public-cache requests while still reaching
the recently published base of an ordinary pull-request merge commit. A
HEAD-only lookup cannot work: pull-request merge SHAs are never published, and
a main SHA is published only after the current run completes.

`ci.yml` builds with plain `lake build`, so an unresolvable cache entry makes Lake log a warning
and rebuild the module from source, and the build stays green. Adding `--iofail` or `--wfail`
would turn each such warning into a build failure, via
https://github.com/leanprover/lean4/issues/14670.

## Cost

Egress from R2 is free. Reads are Class B operations: 10M per month free, then $0.36 per million.

## Related

- https://github.com/leanprover/lean4/issues/14670, open: Lake fails a build over a cache miss it
  has already recovered from. Only bites under `--iofail` or `--wfail`.
- https://github.com/leanprover/lean4/pull/14651, merged: `lake cache get` could log download
  failures and still exit 0, so its exit status is untrustworthy before v4.34.0.
