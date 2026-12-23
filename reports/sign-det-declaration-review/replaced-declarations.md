# Declarations replaced after the core-use capture

The [core-use capture](core-use/README.md) at `5b4e41d` records this
declaration, which the merge sort of
[#12075](https://github.com/kim-em/hex-dev/pull/12075) replaced. Its root-list
assessment at that revision is retained here for the capture's disposition; the
[root-list group](core-root-list.md) assesses the current source.

| Declaration | Assessment |
| --- | --- |
| `Thom.insert_nil` | Normalizes empty-list insertion to the singleton supplied descriptor, without a comparator or arithmetic premise; used by the literal replay consumer. |
