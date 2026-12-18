# Shared moment-data assessment

This assessment covers the 26 named declarations in `HexSignDet/MomentCache.lean`.
The module lets every domain on one head reuse a moment row's reduction, signed
remainder chain and their replay result; endpoint signs, variations, systems
and supports are recomputed for each domain. Each cached entry carries the
producer equations and the exact replay result as proofs, so every cached
operation is proved equal to its uncached counterpart. It is partial
computational core review. No phase promotion or performance verdict follows
from this assessment.

| Declaration | Assessment |
| --- | --- |
| `rowCheck` | Isolates the row-shape guard of `checkMoment` (equal lengths and exponents at most two) from the reduction check, so a cached entry can store the combined result. Both branches are the exact guards `checkMoment` applies. |
| `checkEndpointSigns` | Isolates the endpoint sign, range and variation checks of `TarskiCertificate.checkQuery`. These depend on the endpoints and are never cached. |
| `checkUnshared` | `TarskiCertificate.check` without the query chain replay: bindings, domain replay and endpoint signs. It is the per-domain remainder of a moment check. |
| `checkRest` | The checks of `Sturm.checkCached` other than the chain replay. A shared domain is used only when it binds this context, head, interval and squarefree chain; otherwise the domain is replayed through `checkUnshared`. |
| `checkCached_split` | `Sturm.checkCached` is exactly the chain replay conjoined with `checkRest`, in every cache and binding case. It is the decomposition `checkMomentWith_eq` rewrites with. |
| `MomentCache.Entry` | One row's head-only data: operands, exponent row, reduction, chain and replay result. The three equation fields bind the reduction and chain to the producer's and `ok` to their exact replay, so an entry cannot carry foreign data. |
| `MomentCache` | A list of entries for one head, sign operation and reduction choice. These indices are part of the type, so an entry for another head or reduction choice cannot be looked up. |
| `MomentCache.Entry.make` | Computes an entry from a prepared domain, taking the chain from the domain so that query one reuses its squarefree chain. All three equation fields hold by computation or `Sturm.PreparedDomain.chain_eq`. |
| `MomentCache.find?` | Looks an entry up by exact equality of row and operands. A hit never depends on endpoints. |
| `MomentCache.find?_some` | A found entry binds exactly the requested operands and row; used by `get_bindings` and `checkMomentWith_eq`. |
| `MomentCache.get` | Returns the cached entry or a new one flagged for insertion. The flag tells the caller which entries to add to the cache. |
| `MomentCache.get_bindings` | The returned entry binds the requested operands and row in both branches. |
| `MomentCache.get_reduction` | Every returned reduction is `nodeReduction`'s, so cached and uncached nodes carry the same reductions. |
| `MomentCache.get_chain` | Every returned chain is the domain's chain for the row's query polynomial. |
| `buildNodeWith` | `buildNode` with each row's reduction and chain taken from `get`; returns the entries it computed. Shape guards, system solution and basis are those of `buildNode`. |
| `buildNodeWith_eq` | The node component is exactly `buildNode`'s, including every error branch; the cache changes only which entries are recomputed. |
| `buildTreeFromWith` | `buildTreeFrom` threading one cache through every node of the split tree; returns the union of the computed entries. |
| `buildTreeFromWith_eq` | The tree component is exactly `buildTreeFrom`'s, by the same recursion on the query count. |
| `checkMomentWith` | `checkMoment` that reuses a cached replay result only when the certificate's reduction and chain equal the cached ones; any mismatch or miss falls back to the full `checkMoment`. |
| `checkMomentWith_eq` | Cached moment replay has exactly the result of `checkMoment` for every certificate, including certificates that differ from the cached entry. |
| `Node.checkWith` | `Node.check` taking moment replay results from the cache, with the node's domain from `Node.cache`. The other checks are `Node.check`'s. |
| `Node.checkWith_eq` | Cached node replay has exactly the result of `Node.check`, for any shared domain. |
| `Replay.checkWith` | `Replay.check` with cached moment replay and one validated domain shared by every node. |
| `Replay.checkWith_eq` | Cached tree replay has exactly the result of `Replay.check`, for any shared domain. |
| `buildPreparedWith` | `buildPrepared` reusing and extending a cache for the domain's head; when the domain replays, every node shares that replay. It returns the extended cache even on failure. |
| `buildPreparedWith_eq` | The result component is exactly `buildPrepared`'s. `Descriptor.buildRootsWith_eq` and the `@[csimp]` lemma `Descriptor.buildRoots_eq_impl` rest on it. |
