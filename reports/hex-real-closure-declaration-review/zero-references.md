# Zero-reference dispositions

The 254 source-located constants of `HexRealClosure` with no named user in the [inventory](declaration-use.json), grouped by the reason they stay. Line numbers are those of the inventory commit `349a2f35d4`. Each row gives one use or retention reason; a constant can have further uses. Three are removed, two related declarations are also removed, and one is made private; these are listed at the end.

## Documented interface (75)

The SPEC ([hex-real-closure.md](../../HexRealClosure/SPEC/hex-real-closure.md)), the [overview](../../HexRealClosure/OVERVIEW.md), the manual chapter, the theory SPEC or the module docstring documents each of these as part of the interface. The evidence column gives one line that names the constant, except in the three rows marked "documented by convention": the `RecordReaders` module docstring states that each reader has an `_eq` theorem, without naming them.

| Constant | Module:line | Evidence |
| --- | --- | --- |
| `Hex.RealClosure.deflate?_quotient` | `HexRealClosure.Deflation`:78 | module docstring `HexRealClosure/Deflation.lean:18` |
| `Hex.RealClosure.BaseContext.Catalog.readPolynomial_write` | `HexRealClosure.BaseCatalog`:373 | module docstring `HexRealClosure/BaseCatalog.lean:23` |
| `Hex.RealClosure.BaseContext.Catalog.read_write` | `HexRealClosure.BaseCatalog`:362 | module docstring `HexRealClosure/BaseCatalog.lean:23` |
| `Hex.RealClosure.BaseContext.Catalog.Construction.preserved` | `HexRealClosure.ConstructedCatalog`:132 | module docstring `HexRealClosure/ConstructedCatalog.lean:21` |
| `Hex.RealClosure.BaseContext.Catalog.Construction.installed` | `HexRealClosure.ConstructedCatalog`:125 | module docstring `HexRealClosure/ConstructedCatalog.lean:21` |
| `Hex.RealClosure.BaseContext.BaseTower.adjacent_involution` | `HexRealClosure.BaseTower`:65 | module docstring `HexRealClosure/BaseTower.lean:19` |
| `Hex.RealClosure.BaseContext.BaseTower.Inclusion.make?_self` | `HexRealClosure.BasePermutationTotal`:86 | module docstring `HexRealClosure/BasePermutationTotal.lean:24` |
| `Hex.RealClosure.BaseContext.BaseTower.Inclusion.make?_rational` | `HexRealClosure.BasePermutationTotal`:100 | module docstring `HexRealClosure/BasePermutationTotal.lean:24` |
| `Hex.RealClosure.BaseContext.PackedContext.embedding?_self` | `HexRealClosure.BaseEmbedding`:45 | module docstring `HexRealClosure/BaseEmbedding.lean:15` |
| `Hex.RealClosure.BaseContext.PackedContext.embedding?_isSome` | `HexRealClosure.BaseContext`:1060 | module docstring `HexRealClosure/BaseContext.lean:30` |
| `Hex.RealClosure.Isolation.complete?_none_unprepared` | `HexRealClosure.IsolationRoots`:285 | module docstring `HexRealClosure/IsolationRoots.lean:25` |
| `Hex.RealClosure.Isolation.dispatch?_whole` | `HexRealClosure.Isolation`:92 | module docstring `HexRealClosure/Isolation.lean:20` |
| `Hex.RealClosure.Isolation.Policy.complete?_standard` | `HexRealClosure.IsolationPolicy`:62 | module docstring `HexRealClosure/IsolationPolicy.lean:19` |
| `Hex.RealClosure.Scaled.divModBy_inv` | `HexRealClosure.Scaled`:165 | module docstring `HexRealClosure/Scaled.lean:42` |
| `Hex.RealClosure.Tower.PackedPolynomial.repr_roundtrip` | `HexRealClosure.TowerRepr`:158 | `HexRealClosure/SPEC/hex-real-closure.md:667` |
| `Hex.RealClosure.Tower.PackedRootSet.repr_roundtrip` | `HexRealClosure.TowerRepr`:204 | `HexRealClosure/SPEC/hex-real-closure.md:667` |
| `Hex.RealClosure.Tower.Context.readPolyText_reject` | `HexRealClosure.TowerBytes`:189 | module docstring `HexRealClosure/TowerBytes.lean:23` |
| `Hex.RealClosure.Tower.Context.rootsWith_standard` | `HexRealClosure.TowerRootPolicy`:38 | module docstring `HexRealClosure/TowerRootPolicy.lean:18` |
| `Hex.RealClosure.Tower.Context.rootsWith?_standard` | `HexRealClosure.TowerRootPolicy`:42 | module docstring `HexRealClosure/TowerRootPolicy.lean:18` |
| `Hex.RealClosure.Tower.Context.readBytes_stale` | `HexRealClosure.TowerBytes`:126 | `HexRealClosure/SPEC/hex-real-closure.md:952` |
| `Hex.RealClosure.Tower.Context.enlargeWithParameter?_conversion` | `HexRealClosure.TowerEnlargement`:80 | module docstring `HexRealClosure/TowerEnlargement.lean:19` |
| `Hex.RealClosure.Tower.Context.readRoot_asSet` | `HexRealClosure.RootFormat`:178 | module docstring `HexRealClosure/RootFormat.lean:19` |
| `Hex.RealClosure.Tower.Context.readText_reject` | `HexRealClosure.TowerBytes`:118 | module docstring `HexRealClosure/TowerBytes.lean:22` |
| `Hex.RealClosure.Tower.Context.readRootBytes_stale` | `HexRealClosure.RootBytes`:137 | `HexRealClosure/SPEC/hex-real-closure.md:956` |
| `Hex.RealClosure.Tower.BaseReconciliation.one` | `HexRealClosure.BaseReconciliation`:142 | module docstring `HexRealClosure/BaseReconciliation.lean:20` |
| `Hex.RealClosure.Tower.BaseReconciliation.mul` | `HexRealClosure.BaseReconciliation`:163 | module docstring `HexRealClosure/BaseReconciliation.lean:20` |
| `Hex.RealClosure.Tower.BaseReconciliation.eq_ofOrdered` | `HexRealClosure.BaseReconciliation`:82 | `HexRealClosure/SPEC/hex-real-closure.md:205` |
| `Hex.RealClosure.Tower.BaseReconciliation.sub` | `HexRealClosure.BaseReconciliation`:152 | module docstring `HexRealClosure/BaseReconciliation.lean:20` |
| `Hex.RealClosure.Tower.BaseReconciliation.zero` | `HexRealClosure.BaseReconciliation`:130 | module docstring `HexRealClosure/BaseReconciliation.lean:20` |
| `Hex.RealClosure.Tower.BaseReconciliation.inv` | `HexRealClosure.BaseReconciliation`:174 | module docstring `HexRealClosure/BaseReconciliation.lean:20` |
| `Hex.RealClosure.Tower.BaseReconciliation.self_value` | `HexRealClosure.BaseReconciliation`:185 | module docstring `HexRealClosure/BaseReconciliation.lean:23` |
| `Hex.RealClosure.Tower.Sample.Region.sample_section` | `HexRealClosure.Sample`:448 | `HexRealClosure/OVERVIEW.md:2634` |
| `Hex.RealClosure.Tower.Sample.Family.sector?_eq` | `HexRealClosure.Sample`:469 | `HexRealClosure/OVERVIEW.md:2632` |
| `Hex.RealClosure.Tower.Live.Enlargement.maps` | `HexRealClosure.LiveRequest`:517 | `HexRealClosure/OVERVIEW.md:2393` |
| `Hex.RealClosure.Tower.Catalog.readPolynomial_write` | `HexRealClosure.TowerCatalog`:294 | module docstring `HexRealClosure/TowerCatalog.lean:21` |
| `Hex.RealClosure.Tower.Catalog.restoreRootText_origin` | `HexRealClosure.RootBytes`:168 | `HexRealClosure/SPEC/hex-real-closure.md:956` |
| `Hex.RealClosure.Tower.Catalog.restoreElementText_write` | `HexRealClosure.TowerBytes`:250 | `HexRealClosure/SPEC/hex-real-closure.md:952` |
| `Hex.RealClosure.Tower.Catalog.read_write` | `HexRealClosure.TowerCatalog`:287 | module docstring `HexRealClosure/TowerCatalog.lean:21` |
| `Hex.RealClosure.Tower.BaseInclusion.mul` | `HexRealClosure.BaseInclusion`:109 | module docstring `HexRealClosure/BaseInclusion.lean:21` |
| `Hex.RealClosure.Tower.BaseInclusion.one` | `HexRealClosure.BaseInclusion`:88 | module docstring `HexRealClosure/BaseInclusion.lean:21` |
| `Hex.RealClosure.Tower.BaseInclusion.sub` | `HexRealClosure.BaseInclusion`:98 | module docstring `HexRealClosure/BaseInclusion.lean:21` |
| `Hex.RealClosure.Tower.BaseInclusion.zero` | `HexRealClosure.BaseInclusion`:76 | module docstring `HexRealClosure/BaseInclusion.lean:21` |
| `Hex.RealClosure.Tower.BaseInclusion.inv` | `HexRealClosure.BaseInclusion`:120 | module docstring `HexRealClosure/BaseInclusion.lean:21` |
| `Hex.RealClosure.Tower.RootSet.repr_roundtrip` | `HexRealClosure.TowerRepr`:114 | `HexRealClosure/SPEC/hex-real-closure.md:667` |
| `Hex.RealClosure.Tower.Shared.add?_maps` | `HexRealClosure.LiveContext`:338 | `HexRealClosure/OVERVIEW.md:2121` |
| `Hex.RealClosure.Tower.Shared.registerReconciledOrigin?_ordered` | `HexRealClosure.ReconciledGather`:75 | module docstring `HexRealClosure/ReconciledGather.lean:22` |
| `Hex.RealClosure.Tower.RestoredRoot.frame_data` | `HexRealClosure.RootFrame`:178 | `HexRealClosure/OVERVIEW.md:1734` |
| `Hex.RealClosure.Tower.InclusionCache.rebuild?_cached` | `HexRealClosure.TowerCache`:318 | module docstring `HexRealClosure/TowerCache.lean:27` |
| `Hex.RealClosure.Tower.PackedElement.repr_roundtrip` | `HexRealClosure.TowerRepr`:135 | `HexRealClosure/SPEC/hex-real-closure.md:667` |
| `Hex.RealClosure.Tower.PackedRoot.repr_roundtrip` | `HexRealClosure.TowerRepr`:181 | `HexRealClosure/SPEC/hex-real-closure.md:667` |
| `Hex.RealClosure.Tower.ReprFormat.quote_utf8` | `HexRealClosure.ReprFormat`:34 | module docstring `HexRealClosure/ReprFormat.lean:18` |
| `Hex.RealClosure.Tower.Inclusion.id_comp` | `HexRealClosure.TowerInclusion`:105 | module docstring `HexRealClosure/TowerInclusion.lean:18` |
| `Hex.RealClosure.Tower.Inclusion.comp_id` | `HexRealClosure.TowerInclusion`:111 | module docstring `HexRealClosure/TowerInclusion.lean:18` |
| `Hex.RealClosure.Tower.Inclusion.comp_assoc` | `HexRealClosure.TowerInclusion`:117 | module docstring `HexRealClosure/TowerInclusion.lean:19` |
| `Hex.RealClosure.Algebraic.Dag.validateCached_eq` | `HexRealClosure.SignReplay`:54 | module docstring `HexRealClosure/SignReplay.lean:19` |
| `Hex.RealClosure.Algebraic.InverseFact.readPacketOperations_eq` | `HexRealClosure.RecordReaders`:186 | documented by convention: module docstring `HexRealClosure/RecordReaders.lean:21` ("Each has an `_eq` theorem") |
| `Hex.RealClosure.Algebraic.InverseFact.readPacket_bindings` | `HexRealClosure.InversePackets`:68 | module docstring `HexRealClosure/InversePackets.lean:21` |
| `Hex.RealClosure.Algebraic.RootReplay.decodeDescriptor_covered` | `HexRealClosure.RootReplay`:172 | `HexManual/Chapters/HexRealClosure.lean:474` |
| `Hex.RealClosure.Algebraic.Packing.Inverse.Equation.make?_self` | `HexRealClosure.InverseEquation`:76 | `HexManual/Chapters/HexRealClosure.lean:202` |
| `Hex.RealClosure.Algebraic.Packing.readPacket_bindings` | `HexRealClosure.RecordPackets`:95 | module docstring `HexRealClosure/RecordPackets.lean:23` |
| `Hex.RealClosure.Algebraic.Packing.readPacketOperations_eq` | `HexRealClosure.RecordReaders`:99 | documented by convention: module docstring `HexRealClosure/RecordReaders.lean:21` ("Each has an `_eq` theorem") |
| `Hex.RealClosure.Algebraic.Element.inv_zero` | `HexRealClosure.InversePacking`:189 | `HexManual/Chapters/HexRealClosure.lean:237` |
| `Hex.RealClosure.Algebraic.Element.inv?_isNone` | `HexRealClosure.Algebraic`:759 | `HexRealClosure/SPEC/hex-real-closure.md:947` |
| `Hex.RealClosure.Algebraic.Element.signCodec_encode` | `HexRealClosure.SignCodec`:107 | module docstring `HexRealClosure/SignCodec.lean:21` |
| `Hex.RealClosure.Algebraic.ValueSign.readPacket_value` | `HexRealClosure.RecordPackets`:130 | module docstring `HexRealClosure/RecordPackets.lean:23` |
| `Hex.RealClosure.Algebraic.ValueSign.readPacketOperations_eq` | `HexRealClosure.RecordReaders`:141 | documented by convention: module docstring `HexRealClosure/RecordReaders.lean:21` ("Each has an `_eq` theorem") |
| `Hex.RealClosure.Algebraic.Context.changeOps_domains` | `HexRealClosure.ContextOperations`:158 | module docstring `HexRealClosure/ContextOperations.lean:20` |
| `Hex.RealClosure.Algebraic.Context.reencode_adjoin` | `HexRealClosure.AlgebraicReencode`:45 | `HexRealClosure/OVERVIEW.md:1531` |
| `Hex.RealClosure.Algebraic.Context.changeOps_reduce` | `HexRealClosure.ContextOperations`:199 | module docstring `HexRealClosure/ContextOperations.lean:21` |
| `Hex.RealClosure.Algebraic.SignEvidence.codec_bytes` | `HexRealClosure.SignEvidence`:126 | module docstring `HexRealClosure/SignEvidence.lean:21` |
| `Hex.RealClosure.Bisection.select_none` | `HexRealClosure.BisectionFrontier`:141 | module docstring `HexRealClosure/BisectionFrontier.lean:18` |
| `Hex.RealClosure.Bisection.select_count` | `HexRealClosure.BisectionFrontier`:208 | module docstring `HexRealClosure/BisectionFrontier.lean:18` |
| `Hex.RealClosure.Element.packedPoly_degree` | `HexRealClosure.Element`:69 | `HexRealClosureTheory/SPEC/hex-real-closure-theory.md:262` |
| `Hex.RealClosure.Root.validate_context` | `HexRealClosure.Basic`:41 | `HexRealClosure/OVERVIEW.md:43` |
| `Hex.RealClosure.ZeroFactor.remove_zero` | `HexRealClosure.ZeroFactor`:35 | module docstring `HexRealClosure/ZeroFactor.lean:18` |

## Characterising lemmas of a used interface (97)

Each states a property of an operation that has users, alongside lemmas about the same or related operations that have users. The evidence column names such a lemma, or the characterised definition and its user count.

| Constant | Module:line | Evidence |
| --- | --- | --- |
| `Hex.RealClosure.Yun.check_multiplicities` | `HexRealClosure.Yun`:407 | `Yun.check_*` lemmas; sibling `check_coprime` has users |
| `Hex.RealClosure.Expression.inverse?_zero` | `HexRealClosure.Basic`:139 | characterises `Expression.inverse?`, which has 17 users |
| `Hex.RealClosure.BaseContext.Syntax.ofLiterals_literals` | `HexRealClosure.BaseJson`:102 | `BaseContext.Syntax.*_literals` lemmas; sibling `ofLiteralsLoop_literals` has users |
| `Hex.RealClosure.BaseContext.Polynomial.embedConstant_degree` | `HexRealClosure.BasePolynomial`:216 | characterises `BaseContext.Polynomial.embedConstant`, which has 11 users |
| `Hex.RealClosure.BaseContext.Polynomial.embed_neg` | `HexRealClosure.BasePolynomial`:92 | characterises `BaseContext.Polynomial.embed`, which has 10 users |
| `Hex.RealClosure.BaseContext.Polynomial.embedConstant_one` | `HexRealClosure.BasePolynomial`:181 | characterises `BaseContext.Polynomial.embedConstant`, which has 11 users |
| `Hex.RealClosure.BaseContext.Polynomial.embedConstant_zero` | `HexRealClosure.BasePolynomial`:176 | characterises `BaseContext.Polynomial.embedConstant`, which has 11 users |
| `Hex.RealClosure.BaseContext.Polynomial.embed_degree` | `HexRealClosure.BasePolynomial`:105 | characterises `BaseContext.Polynomial.embed`, which has 10 users |
| `Hex.RealClosure.BaseContext.Polynomial.embedConstant_sub` | `HexRealClosure.BasePolynomial`:192 | characterises `BaseContext.Polynomial.embedConstant`, which has 11 users |
| `Hex.RealClosure.BaseContext.Polynomial.embedConstant_size` | `HexRealClosure.BasePolynomial`:211 | characterises `BaseContext.Polynomial.embedConstant`, which has 11 users |
| `Hex.RealClosure.BaseContext.Polynomial.embed_add` | `HexRealClosure.BasePolynomial`:84 | characterises `BaseContext.Polynomial.embed`, which has 10 users |
| `Hex.RealClosure.BaseContext.Polynomial.embed_coeff` | `HexRealClosure.BasePolynomial`:65 | characterises `BaseContext.Polynomial.embed`, which has 10 users |
| `Hex.RealClosure.BaseContext.Polynomial.embed_sub` | `HexRealClosure.BasePolynomial`:88 | characterises `BaseContext.Polynomial.embed`, which has 10 users |
| `Hex.RealClosure.BaseContext.Polynomial.embedConstant_coeff` | `HexRealClosure.BasePolynomial`:162 | characterises `BaseContext.Polynomial.embedConstant`, which has 11 users |
| `Hex.RealClosure.BaseContext.Polynomial.embed_zero` | `HexRealClosure.BasePolynomial`:76 | characterises `BaseContext.Polynomial.embed`, which has 10 users |
| `Hex.RealClosure.BaseContext.Polynomial.embedConstant_mul` | `HexRealClosure.BasePolynomial`:204 | characterises `BaseContext.Polynomial.embedConstant`, which has 11 users |
| `Hex.RealClosure.BaseContext.Polynomial.embedConstant_add` | `HexRealClosure.BasePolynomial`:186 | characterises `BaseContext.Polynomial.embedConstant`, which has 11 users |
| `Hex.RealClosure.BaseContext.Polynomial.embedConstant_neg` | `HexRealClosure.BasePolynomial`:198 | characterises `BaseContext.Polynomial.embedConstant`, which has 11 users |
| `Hex.RealClosure.BaseContext.Polynomial.embed_size` | `HexRealClosure.BasePolynomial`:101 | characterises `BaseContext.Polynomial.embed`, which has 10 users |
| `Hex.RealClosure.BaseContext.Polynomial.embed_one` | `HexRealClosure.BasePolynomial`:80 | characterises `BaseContext.Polynomial.embed`, which has 10 users |
| `Hex.RealClosure.BaseContext.Polynomial.embed_mul` | `HexRealClosure.BasePolynomial`:96 | characterises `BaseContext.Polynomial.embed`, which has 10 users |
| `Hex.RealClosure.BaseContext.Catalog.read_missing` | `HexRealClosure.BaseCatalog`:337 | `BaseContext.Catalog.read_*` lemmas; sibling `read_self` has users |
| `Hex.RealClosure.BaseContext.Catalog.readElement_signature` | `HexRealClosure.BaseCatalog`:347 | `BaseContext.Catalog.*_signature` lemmas; sibling `read_signature` has users |
| `Hex.RealClosure.BaseContext.Catalog.insert_existing` | `HexRealClosure.BaseCatalog`:268 | `BaseContext.Catalog.insert_*` lemmas; sibling `insert_isSome_iff` has users |
| `Hex.RealClosure.BaseContext.Catalog.readElement_missing` | `HexRealClosure.BaseCatalog`:342 | characterises `BaseContext.Catalog.readElement`, which has 5 users |
| `Hex.RealClosure.BaseContext.Context.infinitesimalRat_chain` | `HexRealClosure.RatBase`:34 | characterises `BaseContext.Context.infinitesimalRat`, which has 2 users |
| `Hex.RealClosure.BaseContext.RealChain.registered` | `HexRealClosure.BaseContext`:242 | characterises `BaseContext.RealChain.keys`, which has 99 users |
| `Hex.RealClosure.BaseContext.Element.inv?_isNone` | `HexRealClosure.BaseContext`:617 | characterises `BaseContext.Element.inv?`, which has 2 users |
| `Hex.RealClosure.BaseContext.Element.embed_mul` | `HexRealClosure.BaseContext`:651 | `BaseContext.Element.embed_*` lemmas; sibling `embed_sub` has users |
| `Hex.RealClosure.BaseContext.Element.embed_one` | `HexRealClosure.BaseContext`:636 | `BaseContext.Element.embed_*` lemmas; sibling `embed_sub` has users |
| `Hex.RealClosure.BaseContext.Element.embedConstant_add` | `HexRealClosure.BaseContext`:690 | `BaseContext.Element.embedConstant_*` lemmas; sibling `embedConstant_sub` has users |
| `Hex.RealClosure.BaseContext.Element.embed_equal` | `HexRealClosure.BaseContext`:647 | `BaseContext.Element.embed_*` lemmas; sibling `embed_sub` has users |
| `Hex.RealClosure.BaseContext.Element.embedConstant_equal` | `HexRealClosure.BaseContext`:702 | `BaseContext.Element.embedConstant_*` lemmas; sibling `embedConstant_sub` has users |
| `Hex.RealClosure.BaseContext.Element.embedConstant_mul` | `HexRealClosure.BaseContext`:708 | `BaseContext.Element.embedConstant_*` lemmas; sibling `embedConstant_sub` has users |
| `Hex.RealClosure.BaseContext.Element.embed_inv` | `HexRealClosure.BaseContext`:655 | `BaseContext.Element.embed_*` lemmas; sibling `embed_sub` has users |
| `Hex.RealClosure.BaseContext.Element.embed_add` | `HexRealClosure.BaseContext`:639 | `BaseContext.Element.embed_*` lemmas; sibling `embed_sub` has users |
| `Hex.RealClosure.BaseContext.Element.embed_zero` | `HexRealClosure.BaseContext`:633 | `BaseContext.Element.embed_*` lemmas; sibling `embed_sub` has users |
| `Hex.RealClosure.BaseContext.Element.embedConstant_inv` | `HexRealClosure.BaseContext`:714 | `BaseContext.Element.embedConstant_*` lemmas; sibling `embedConstant_sub` has users |
| `Hex.RealClosure.BaseContext.Element.embedConstant_zero` | `HexRealClosure.BaseContext`:682 | `BaseContext.Element.embedConstant_*` lemmas; sibling `embedConstant_sub` has users |
| `Hex.RealClosure.BaseContext.Element.embedConstant_one` | `HexRealClosure.BaseContext`:686 | `BaseContext.Element.embedConstant_*` lemmas; sibling `embedConstant_sub` has users |
| `Hex.RealClosure.BaseContext.RealPrefix.append_embedding` | `HexRealClosure.BaseHistory`:74 | `BaseContext.RealPrefix.append_*` lemmas; sibling `append_keys` has users |
| `Hex.RealClosure.BaseContext.PackedContext.embedding?_context` | `HexRealClosure.BaseContext`:1052 | `BaseContext.PackedContext.embedding?_*` lemmas; sibling `embedding?_ofChain` has users |
| `Hex.RealClosure.Scaled.recip_none` | `HexRealClosure.Scaled`:170 | `Scaled.recip_*` lemmas; sibling `recip_modInv` has users |
| `Hex.RealClosure.Tower.Chain.frame_data` | `HexRealClosure.TowerContext`:239 | characterises `Tower.rootData`, which has 92 users: the `frame` field of `Chain.root` re-encodes it |
| `Hex.RealClosure.Tower.Rebuilt.root_shape` | `HexRealClosure.TowerTransport`:479 | `Rebuilt` lemmas; sibling `Rebuilt.input_spec` has users |
| `Hex.RealClosure.Tower.Sample.Partition.sections_length` | `HexRealClosure.Sample`:258 | `Tower.Sample.Partition.*_length` lemmas; sibling `sectors_length` has users |
| `Hex.RealClosure.Tower.Sample.Partition.cells_eq` | `HexRealClosure.Sample`:198 | `Tower.Sample.Partition.*_eq` lemmas; sibling `sector?_eq` has users |
| `Hex.RealClosure.Tower.Sample.Partition.sections_input` | `HexRealClosure.Sample`:324 | `Tower.Sample.Partition.*_input` lemmas; sibling `sectors_input` has users |
| `Hex.RealClosure.Tower.Sample.Partition.sector?_none` | `HexRealClosure.Sample`:348 | `Tower.Sample.Partition.sector?_*` lemmas; sibling `sector?_eq` has users |
| `Hex.RealClosure.Tower.Sample.Partition.sector?_mem` | `HexRealClosure.Sample`:354 | `Tower.Sample.Partition.sector?_*` lemmas; sibling `sector?_eq` has users |
| `Hex.RealClosure.Tower.Sample.Family.sector?_mem` | `HexRealClosure.Sample`:585 | `Tower.Sample.Family.*_mem` lemmas; sibling `rightRay_mem` has users |
| `Hex.RealClosure.Tower.Sample.Family.sector?_none` | `HexRealClosure.Sample`:577 | characterises `Tower.Sample.Family.sector?`, which has 7 users |
| `Hex.RealClosure.Tower.Sample.Family.sectorBetween?_mem` | `HexRealClosure.Sample`:596 | `Tower.Sample.Family.*_mem` lemmas; sibling `rightRay_mem` has users |
| `Hex.RealClosure.Tower.Sample.Family.cells_eq` | `HexRealClosure.Sample`:458 | characterises `Tower.Sample.Family.cells`, which has 33 users |
| `Hex.RealClosure.Tower.Sample.Family.sections_length` | `HexRealClosure.Sample`:505 | `Tower.Sample.Family.*_length` lemmas; sibling `sectors_length` has users |
| `Hex.RealClosure.Tower.Live.Enlargement.collection_frames` | `HexRealClosure.LiveRequest`:534 | characterises `Tower.Live.Enlargement.collection`, which has 83 users |
| `Hex.RealClosure.Tower.Live.Enlargement.collection_shared` | `HexRealClosure.LiveRequest`:499 | characterises `Tower.Live.Enlargement.collection`, which has 83 users |
| `Hex.RealClosure.Tower.Live.Enlargement.previous_eq` | `HexRealClosure.LiveRequest`:541 | characterises `Tower.Live.Enlargement.previous`, which has 54 users |
| `Hex.RealClosure.Tower.Live.Enlargement.parameter_eq` | `HexRealClosure.LiveRequest`:548 | characterises `Tower.Live.Enlargement.parameter`, which has 34 users |
| `Hex.RealClosure.Tower.Catalog.insert_existing` | `HexRealClosure.TowerCatalog`:274 | characterises `Tower.Catalog.insert`, which has 7 users |
| `Hex.RealClosure.Tower.Catalog.readPolynomial_signature` | `HexRealClosure.TowerCatalog`:240 | `Tower.Catalog.*_signature` lemmas; sibling `lookup_signature` has users |
| `Hex.RealClosure.Tower.Catalog.readPolynomial_missing` | `HexRealClosure.TowerCatalog`:262 | characterises `Tower.Catalog.readPolynomial`, which has 5 users |
| `Hex.RealClosure.Tower.Catalog.lookup_insert` | `HexRealClosure.TowerCatalog`:267 | `Tower.Catalog.lookup_*` lemmas; sibling `lookup_base` has users |
| `Hex.RealClosure.Tower.Catalog.lookup_insert_other` | `HexRealClosure.TowerCatalog`:279 | `Tower.Catalog.lookup_*` lemmas; sibling `lookup_base` has users |
| `Hex.RealClosure.Tower.Catalog.readElement_signature` | `HexRealClosure.TowerCatalog`:224 | `Tower.Catalog.*_signature` lemmas; sibling `lookup_signature` has users |
| `Hex.RealClosure.Tower.Catalog.restoreElement_signature` | `HexRealClosure.RootFrame`:274 | `Tower.Catalog.restoreElement_*` lemmas; sibling `restoreElement_write` has users |
| `Hex.RealClosure.Tower.Catalog.restorePolynomial_signature` | `HexRealClosure.RootFrame`:290 | `Tower.Catalog.restorePolynomial_*` lemmas; sibling `restorePolynomial_write` has users |
| `Hex.RealClosure.Tower.Catalog.readElement_missing` | `HexRealClosure.TowerCatalog`:257 | characterises `Tower.Catalog.readElement`, which has 6 users |
| `Hex.RealClosure.Tower.Shared.register?_shared` | `HexRealClosure.LiveContext`:193 | `Tower.Shared.register?_*` lemmas; sibling `register?_eq` has users |
| `Hex.RealClosure.Tower.Shared.registerOrigin?_spec` | `HexRealClosure.LiveContext`:227 | `Tower.Shared.registerOrigin?_*` lemmas; sibling `registerOrigin?_shared` has users |
| `Hex.RealClosure.Algebraic.InverseFact.find_head` | `HexRealClosure.InverseReplay`:50 | `Algebraic.InverseFact.find_*` lemmas; sibling `find_argument` has users |
| `Hex.RealClosure.Algebraic.InverseFact.find_cons` | `HexRealClosure.InverseReplay`:56 | `Algebraic.InverseFact.find_*` lemmas; sibling `find_argument` has users |
| `Hex.RealClosure.Algebraic.RootReplay.decodeDescriptor_subject` | `HexRealClosure.RootReplay`:190 | `Algebraic.RootReplay.decodeDescriptor_*` lemmas; sibling `decodeDescriptor_write` has users |
| `Hex.RealClosure.Algebraic.Packing.Inverse.queriesOperations_eq` | `HexRealClosure.QueryOperations`:98 | characterises `Algebraic.Packing.Inverse.queriesOperations`, which has 1 users |
| `Hex.RealClosure.Algebraic.Packing.Inverse.readMemoQueries_eq` | `HexRealClosure.RecordQueries`:143 | `Algebraic.Packing.Inverse.*_eq` lemmas; sibling `readMemoCandidate_eq` has users |
| `Hex.RealClosure.Algebraic.Packing.find_cons` | `HexRealClosure.Packing`:168 | `Algebraic.Packing.find_*` lemmas; sibling `find_native` has users |
| `Hex.RealClosure.Algebraic.Packing.find_head` | `HexRealClosure.Packing`:162 | `Algebraic.Packing.find_*` lemmas; sibling `find_native` has users |
| `Hex.RealClosure.Algebraic.Element.factInv_eq` | `HexRealClosure.FactOperations`:247 | `Algebraic.Element.*_eq` lemmas; sibling `factAdd_eq` has users |
| `Hex.RealClosure.Algebraic.Element.factDiv_eq` | `HexRealClosure.FactOperations`:288 | `Algebraic.Element.*_eq` lemmas; sibling `factAdd_eq` has users |
| `Hex.RealClosure.Algebraic.Element.restore?_zero` | `HexRealClosure.Algebraic`:514 | `Algebraic.Element.restore?_*` lemmas; sibling `restore?_stored` has users |
| `Hex.RealClosure.Algebraic.Element.stored_restore?` | `HexRealClosure.Algebraic`:499 | `Algebraic.Element.stored_*` lemmas; sibling `stored_zero` has users |
| `Hex.RealClosure.Algebraic.Element.factNeg_eq` | `HexRealClosure.FactOperations`:164 | `Algebraic.Element.*_eq` lemmas; sibling `factAdd_eq` has users |
| `Hex.RealClosure.Algebraic.Element.inverseOperations_eq` | `HexRealClosure.QueryOperations`:127 | characterises `Algebraic.Element.inverseOperations`, which has 1 users |
| `Hex.RealClosure.Algebraic.ValueSign.find_cons` | `HexRealClosure.ValueSigns`:98 | `Algebraic.ValueSign.find_*` lemmas; sibling `find_value` has users |
| `Hex.RealClosure.Algebraic.ValueSign.find_head` | `HexRealClosure.ValueSigns`:92 | `Algebraic.ValueSign.find_*` lemmas; sibling `find_value` has users |
| `Hex.RealClosure.Algebraic.ValueSign.make?_self` | `HexRealClosure.ValueSigns`:60 | `Algebraic.ValueSign.make?_*` lemmas; sibling `make?_value` has users |
| `Hex.RealClosure.Algebraic.Context.ofChecked_eq` | `HexRealClosure.Algebraic`:153 | `Algebraic.Context.ofChecked_*` lemmas; sibling `ofChecked_domains` has users |
| `Hex.RealClosure.Bisection.Frontier.domain?_eq` | `HexRealClosure.BisectionFrontier`:320 | `Bisection.Frontier.*_eq` lemmas; sibling `bisect_eq` has users |
| `Hex.RealClosure.Element.refinePolyWith_eq` | `HexRealClosure.Element`:314 | `Element.*_eq` lemmas; sibling `refineWith_eq` has users |
| `Hex.RealClosure.Element.transportPolyWith_eq` | `HexRealClosure.Element`:279 | `Element.*_eq` lemmas; sibling `refineWith_eq` has users |
| `Hex.RealClosure.Element.rebindPolyWith_eq` | `HexRealClosure.Element`:296 | `Element.*_eq` lemmas; sibling `refineWith_eq` has users |
| `Hex.RealClosure.Root.Handle.inverse?_eq` | `HexRealClosure.Element`:442 | `Root.Handle.*_eq` lemmas; sibling `inv_eq` has users |
| `Hex.RealClosure.Root.Handle.equal_eq` | `HexRealClosure.Element`:402 | `Root.Handle.*_eq` lemmas; sibling `inv_eq` has users |
| `Hex.RealClosure.Roots.Policy.factorEntries_standard` | `HexRealClosure.RootPolicy`:137 | `Roots.Policy.factorEntries_*` lemmas; sibling `factorEntries_cons_eq` has users |
| `Hex.RealClosure.Roots.Policy.assemble_standard` | `HexRealClosure.RootPolicy`:216 | `Roots.Policy.assemble_*` lemmas; sibling `assemble_of_runs` has users |
| `Hex.RealClosure.Roots.Policy.roots_standard` | `HexRealClosure.RootPolicy`:260 | `Roots.Policy.roots_*` lemmas; sibling `roots_of_success` has users |
| `Hex.RealClosure.Roots.Policy.assemble_ne_error` | `HexRealClosure.RootPolicy`:202 | `Roots.Policy.assemble_*` lemmas; sibling `assemble_of_runs` has users |

## Registered rules and generated companions (15)

The `@[simp]` theorems are registered in the default `simp` set, and the two `@[csimp]` theorems make the compiler replace a definition by a proved-equal implementation. No declaration in the inventory names them in its proof term. The three `ext_iff` theorems are not registered rules: `@[ext]` on the corresponding `ext` theorem generates each as a companion. They are named in the scoped `docBlameThm` of `HexRealClosureTheory.LintTests`.

| Constant | Module:line | Evidence |
| --- | --- | --- |
| `Hex.RealClosure.BaseContext.Polynomial.ext_iff` | `HexRealClosure.BasePolynomial`:38 | generated by `@[ext]` at `HexRealClosure/BasePolynomial.lean:38`; named in `HexRealClosureTheory/LintTests.lean:41` |
| `Hex.RealClosure.BaseContext.Element.stored_embed` | `HexRealClosure.BaseContext`:629 | `@[simp]` attribute, `HexRealClosure/BaseContext.lean:630` |
| `Hex.RealClosure.BaseContext.Element.ext_iff` | `HexRealClosure.BaseContext`:580 | generated by `@[ext]` at `HexRealClosure/BaseContext.lean:580`; named in `HexRealClosureTheory/LintTests.lean:40` |
| `Hex.RealClosure.BaseContext.PackedContext.extend_eq_impl` | `HexRealClosure.BaseContext`:448 | `@[csimp]` attribute, `HexRealClosure/BaseContext.lean:449` |
| `Hex.RealClosure.Isolation.Route.complete_eq_impl` | `HexRealClosure.IsolationRoots`:225 | `@[csimp]` attribute, `HexRealClosure/IsolationRoots.lean:226` |
| `Hex.RealClosure.Tower.Literals.toList_ofList` | `HexRealClosure.ContextData`:42 | `@[simp]` attribute, `HexRealClosure/ContextData.lean:43` |
| `Hex.RealClosure.Tower.Literals.toArray_eq` | `HexRealClosure.ContextData`:46 | `@[simp]` attribute, `HexRealClosure/ContextData.lean:47` |
| `Hex.RealClosure.Tower.Literals.ofList_toList` | `HexRealClosure.ContextData`:38 | `@[simp]` attribute, `HexRealClosure/ContextData.lean:39` |
| `Hex.RealClosure.Algebraic.Element.ext_iff` | `HexRealClosure.Algebraic`:447 | generated by `@[ext]` at `HexRealClosure/Algebraic.lean:447`; named in `HexRealClosureTheory/LintTests.lean:39` |
| `Hex.RealClosure.Bisection.Cell.transport_lower` | `HexRealClosure.BisectionFrontier`:51 | `@[simp]` attribute, `HexRealClosure/BisectionFrontier.lean:52` |
| `Hex.RealClosure.Bisection.Cell.transport_upper` | `HexRealClosure.BisectionFrontier`:55 | `@[simp]` attribute, `HexRealClosure/BisectionFrontier.lean:56` |
| `Hex.RealClosure.Bisection.Cell.transport_count` | `HexRealClosure.BisectionFrontier`:59 | `@[simp]` attribute, `HexRealClosure/BisectionFrontier.lean:60` |
| `Hex.RealClosure.Root.Handle.Value.stored_ofPoly` | `HexRealClosure.Element`:517 | `@[simp]` attribute, `HexRealClosure/Element.lean:518` |
| `Hex.RealClosure.Roots.Policy.factorEntries_nil` | `HexRealClosure.RootPolicy`:59 | `@[simp]` attribute, `HexRealClosure/RootPolicy.lean:60` |
| `Hex.RealClosure.Roots.factorEntries_nil` | `HexRealClosure.RootFactors`:77 | `@[simp]` attribute, `HexRealClosure/RootFactors.lean:78` |

## Checked by `#print axioms` in their module (32)

Each module states the axioms of its main results with a `#print axioms` check, which `#guard_msgs` turns into a test. The evidence column gives the line of the check.

| Constant | Module:line | Evidence |
| --- | --- | --- |
| `Hex.RealClosure.Yun.check_decompose_squarefree` | `HexRealClosure.Yun`:552 | `HexRealClosure/Yun.lean:652` |
| `Hex.RealClosure.BaseContext.Polynomial.embed_eval` | `HexRealClosure.BasePolynomial`:70 | `HexRealClosure/BasePolynomial.lean:228` |
| `Hex.RealClosure.BaseContext.Polynomial.embedConstant_eval` | `HexRealClosure.BasePolynomial`:168 | `HexRealClosure/BasePolynomial.lean:231` |
| `Hex.RealClosure.BaseContext.Polynomial.read_stale` | `HexRealClosure.BasePolynomial`:141 | `HexRealClosure/BasePolynomial.lean:237` |
| `Hex.RealClosure.BaseContext.Element.read_stale` | `HexRealClosure.BaseCodec`:165 | `HexRealClosure/BaseCodec.lean:177` |
| `Hex.RealClosure.BaseContext.Element.read_write` | `HexRealClosure.BaseCodec`:161 | `HexRealClosure/BaseCodec.lean:174` |
| `Hex.RealClosure.Tower.PackedPolynomial.reprPrec_eq` | `HexRealClosure.TowerRepr`:154 | `HexRealClosure/TowerRepr.lean:244` |
| `Hex.RealClosure.Tower.PackedRootSet.reprPrec_eq` | `HexRealClosure.TowerRepr`:200 | `HexRealClosure/TowerRepr.lean:260` |
| `Hex.RealClosure.Tower.Context.readRootText_write` | `HexRealClosure.RootBytes`:110 | `HexRealClosure/RootBytes.lean:266` |
| `Hex.RealClosure.Tower.Context.readRoot_frame` | `HexRealClosure.RootFormat`:78 | `HexRealClosure/RootFormat.lean:359` |
| `Hex.RealClosure.Tower.Context.readRootSetBytes_stale` | `HexRealClosure.RootBytes`:146 | `HexRealClosure/RootBytes.lean:314` |
| `Hex.RealClosure.Tower.Context.readRootSetText_write` | `HexRealClosure.RootBytes`:128 | `HexRealClosure/RootBytes.lean:274` |
| `Hex.RealClosure.Tower.Context.readPolyText_write` | `HexRealClosure.TowerBytes`:169 | `HexRealClosure/TowerBytes.lean:330` |
| `Hex.RealClosure.Tower.Live.Request.gatherFrom?_of_success` | `HexRealClosure.SharedBase`:199 | `HexRealClosure/SharedBase.lean:266` |
| `Hex.RealClosure.Tower.Catalog.restoreRootSet_signature` | `HexRealClosure.RootFormat`:273 | `HexRealClosure/RootFormat.lean:367` |
| `Hex.RealClosure.Tower.Catalog.restorePolynomialText_origin` | `HexRealClosure.RootBytes`:245 | `HexRealClosure/RootBytes.lean:306` |
| `Hex.RealClosure.Tower.Catalog.restoreRootSetText_origin` | `HexRealClosure.RootBytes`:194 | `HexRealClosure/RootBytes.lean:290` |
| `Hex.RealClosure.Tower.Catalog.restoreRoot_signature` | `HexRealClosure.RootFormat`:258 | `HexRealClosure/RootFormat.lean:363` |
| `Hex.RealClosure.Tower.Catalog.restoreElementText_origin` | `HexRealClosure.RootBytes`:232 | `HexRealClosure/RootBytes.lean:298` |
| `Hex.RealClosure.Tower.Catalog.restorePolynomialText_write` | `HexRealClosure.TowerBytes`:260 | `HexRealClosure/TowerBytes.lean:350` |
| `Hex.RealClosure.Tower.RootSet.reprPrec_eq` | `HexRealClosure.TowerRepr`:110 | `HexRealClosure/TowerRepr.lean:228` |
| `Hex.RealClosure.Tower.Shared.addOrigin?_spec` | `HexRealClosure.LiveContext`:282 | `HexRealClosure/LiveContext.lean:703` |
| `Hex.RealClosure.Tower.Root.readValueBytes_write` | `HexRealClosure.TowerBytes`:289 | `HexRealClosure/TowerBytes.lean:354` |
| `Hex.RealClosure.Tower.Root.reprPrec_eq` | `HexRealClosure.TowerRepr`:82 | `HexRealClosure/TowerRepr.lean:220` |
| `Hex.RealClosure.Tower.Root.readValueText_write` | `HexRealClosure.TowerBytes`:295 | `HexRealClosure/TowerBytes.lean:338` |
| `Hex.RealClosure.Tower.InclusionCache.find?_insert` | `HexRealClosure.TowerCache`:186 | `HexRealClosure/TowerCache.lean:334` |
| `Hex.RealClosure.Tower.PackedElement.reprPrec_eq` | `HexRealClosure.TowerRepr`:131 | `HexRealClosure/TowerRepr.lean:236` |
| `Hex.RealClosure.Tower.PackedRoot.reprPrec_eq` | `HexRealClosure.TowerRepr`:177 | `HexRealClosure/TowerRepr.lean:252` |
| `Hex.RealClosure.Tower.Inclusion.reconcileBase?_success` | `HexRealClosure.TowerInclusion`:205 | `HexRealClosure/TowerInclusion.lean:248` |
| `Hex.RealClosure.Algebraic.Dag.validatePacking_eq` | `HexRealClosure.PackingReplay`:140 | `HexRealClosure/PackingReplay.lean:287` |
| `Hex.RealClosure.Algebraic.Packing.Inverse.make?_self` | `HexRealClosure.InversePacking`:111 | `HexRealClosure/InversePacking.lean:196` |
| `Hex.RealClosure.Algebraic.Context.queryPoly_degree` | `HexRealClosure.Algebraic`:296 | `HexRealClosure/Algebraic.lean:772` |

## Propositional structure fields (5)

Fields of a structure. Values are built with the anonymous constructor and taken apart by pattern matching, so no constant names the projection.

| Constant | Module:line | Evidence |
| --- | --- | --- |
| `Hex.RealClosure.Tower.SharedBase.Reconciled.distinct` | `HexRealClosure.ReconciledBase`:35 | `HexRealClosure/ReconciledBase.lean:35` |
| `Hex.RealClosure.Tower.Refinement.repacked` | `HexRealClosure.TowerRefinement`:44 | `HexRealClosure/TowerRefinement.lean:44` |
| `Hex.RealClosure.Tower.RestoredRoot.accepted` | `HexRealClosure.RootFrame`:117 | `HexRealClosure/RootFrame.lean:117` |
| `Hex.RealClosure.Tower.Registration.maps_eq` | `HexRealClosure.LiveContext`:140 | `HexRealClosure/LiveContext.lean:140` |
| `Hex.RealClosure.Bisection.Frontier.nonempty` | `HexRealClosure.BisectionFrontier`:304 | `HexRealClosure/BisectionFrontier.lean:304` |

## Private `rfl` lemmas used by `simp` (5)

Each is proved by `rfl`, named in a `simp` call of its own module, and has no user in the inventory. When `simp` rewrites with a lemma proved by `rfl`, its `implicitDefEqProofs` option (on by default) lets it omit the proof of that step, so the proof term need not mention the lemma.

| Constant | Module:line | Evidence |
| --- | --- | --- |
| `Hex.RealClosure.BaseContext.Syntax.literals_nil` | `HexRealClosure.BaseJson`:50 | rfl lemma named in `simp` at `HexRealClosure/BaseJson.lean:96` |
| `Hex.RealClosure.BaseContext.signature_real` | `HexRealClosure.BaseContext`:956 | rfl lemma named in `simp` at `HexRealClosure/BaseContext.lean:990` |
| `Hex.RealClosure.BaseContext.signature_pack` | `HexRealClosure.BaseContext`:966 | rfl lemma named in `simp` at `HexRealClosure/BaseContext.lean:990` |
| `Hex.RealClosure.BaseContext.signature_ofChain` | `HexRealClosure.BaseContext`:970 | rfl lemma named in `simp` at `HexRealClosure/BaseContext.lean:1025` |
| `Hex.RealClosure.BaseContext.BaseTower.comp_identity` | `HexRealClosure.BasePermutationTotal`:53 | rfl lemma named in `simp` at `HexRealClosure/BasePermutationTotal.lean:92` |

## Checked by a conformance test (2)

Each is named in a `#guard_msgs` `#print axioms` check of a conformance module. A command creates no constant, so the check leaves no reference.

| Constant | Module:line | Evidence |
| --- | --- | --- |
| `Hex.RealClosure.Algebraic.Element.signCodec_bytes` | `HexRealClosure.SignCodec`:209 | `conformance/HexRealClosureTheory/SignCodecConformance.lean:147` |
| `Hex.RealClosure.Algebraic.SignRequests.codec_bytes_roundtrip` | `HexRealClosure.SignRequests`:174 | `conformance/HexRealClosureTheory/SignRequestsConformance.lean:212` |

## Definitions used outside the inventory (4)

Each is used by an executable root, which the producer does not import, or named by a quoted name (``` ``n ```), which leaves no reference.

| Constant | Module:line | Evidence |
| --- | --- | --- |
| `Hex.RealClosure.BaseContext.Element.infinitesimalRat` | `HexRealClosure.RatBase`:40 | `bench/HexRealClosure/NestedNormalization.lean:312`, `bench/HexRealClosure/TowerMeasurements.lean:122` |
| `Hex.RealClosure.Tower.Origin.length` | `HexRealClosure.TowerSuffix`:108 | `conformance/HexRealClosure/TowerTransportTests.lean:79` |
| `Hex.RealClosure.Algebraic.ValueSign.buildPacket` | `HexRealClosure.RecordPackets`:55 | quoted name at `HexRealClosureTheory/NativePackets.lean:105` |
| `Hex.RealClosure.Algebraic.Context.buildPackingPacket` | `HexRealClosure.RecordPackets`:45 | quoted name at `HexRealClosureTheory/NativePackets.lean:93` |

## Instances generated by a `deriving` clause (7)

They are part of the type's interface (`Repr` for `#eval`, `DecidableEq` for comparisons), whether or not a named declaration uses them now.

| Constant | Module:line | Evidence |
| --- | --- | --- |
| `Hex.RealClosure.Expression.instDecidableEqInverseError` | `HexRealClosure.Basic`:123 | `deriving` clause at `HexRealClosure/Basic.lean:123` |
| `Hex.RealClosure.Expression.instReprInverseError` | `HexRealClosure.Basic`:123 | `deriving` clause at `HexRealClosure/Basic.lean:123` |
| `Hex.RealClosure.BaseContext.Polynomial.instReprSerialized` | `HexRealClosure.BasePolynomial`:115 | `deriving` clause at `HexRealClosure/BasePolynomial.lean:115` |
| `Hex.RealClosure.BaseContext.instReprSerialized` | `HexRealClosure.BaseCodec`:145 | `deriving` clause at `HexRealClosure/BaseCodec.lean:145` |
| `Hex.RealClosure.Isolation.instReprPolicy` | `HexRealClosure.IsolationPolicy`:31 | `deriving` clause at `HexRealClosure/IsolationPolicy.lean:31` |
| `Hex.RealClosure.Isolation.instDecidableEqPolicy` | `HexRealClosure.IsolationPolicy`:31 | `deriving` clause at `HexRealClosure/IsolationPolicy.lean:31` |
| `Hex.RealClosure.Tower.instReprSignature` | `HexRealClosure.TowerContext`:42 | `deriving` clause at `HexRealClosure/TowerContext.lean:42` |

## Local notations (8)

The syntax definitions of `local notation` abbreviations. They are expanded by the parser and leave no reference.

| Constant | Module:line | Evidence |
| --- | --- | --- |
| `Hex.RealClosure.Algebraic.termCarrier` | `HexRealClosure.FactOperations`:32 | `local notation` at `HexRealClosure/FactOperations.lean:32` |
| `Hex.RealClosure.Algebraic.termFact` | `HexRealClosure.FactOperations`:34 | `local notation` at `HexRealClosure/FactOperations.lean:34` |
| `Hex.RealClosure.Algebraic.termNativeReduce` | `HexRealClosure.FactOperations`:36 | `local notation` at `HexRealClosure/FactOperations.lean:36` |
| `Hex.RealClosure.Algebraic.termRecord` | `HexRealClosure.ReplayOperations`:34 | `local notation` at `HexRealClosure/ReplayOperations.lean:34` |
| `Hex.RealClosure.Algebraic.termCarrier` | `HexRealClosure.ReplayOperations`:32 | `local notation` at `HexRealClosure/ReplayOperations.lean:32` |
| `Hex.RealClosure.Algebraic.termInverseRecord` | `HexRealClosure.InverseReplay`:115 | `local notation` at `HexRealClosure/InverseReplay.lean:115` |
| `Hex.RealClosure.Algebraic.termCarrier` | `HexRealClosure.InverseReplay`:111 | `local notation` at `HexRealClosure/InverseReplay.lean:111` |
| `Hex.RealClosure.Algebraic.termRecord` | `HexRealClosure.InverseReplay`:113 | `local notation` at `HexRealClosure/InverseReplay.lean:113` |

## Removed (3)

| Constant | Module:line | Evidence |
| --- | --- | --- |
| `Hex.RealClosure.Tower.Sample.Partition.sector?_success` | `HexRealClosure.Sample`:338 | Removed: implied by `Partition.sector?_none` (an iff) at Sample.lean:349 |
| `Hex.RealClosure.Tower.Sample.Family.sector?_success` | `HexRealClosure.Sample`:565 | Removed: implied by `Family.sector?_none` (an iff) at Sample.lean:578 |
| `Hex.RealClosure.Tower.Inclusion.extendBase` | `HexRealClosure.TowerInclusion`:154 | Removed: no caller; its other occurrence in the repository was the `TowerInclusion` module docstring, `HexRealClosure/TowerInclusion.lean:19` |

## Removed with their only users (2)

These two had users at the inventory commit and are not counted above; the user lists come from the full inventory of that commit (see the regeneration recipe in the [README](README.md)). Removing `Inclusion.extendBase` leaves `Conversion.extendBase_context` without a user. Removing that leaves `Conversion.extendBase` used only by its own `_sunfold`, which goes with it.

| Constant | Module:line | Evidence |
| --- | --- | --- |
| `Hex.RealClosure.Tower.Conversion.extendBase` | `HexRealClosure.TowerInclusion`:124 | Removed: its users were `Conversion.extendBase_context`, `Inclusion.extendBase` and the compiler-generated `Conversion.extendBase._sunfold` |
| `Hex.RealClosure.Tower.Conversion.extendBase_context` | `HexRealClosure.TowerInclusion`:136 | Removed: its only user was `Inclusion.extendBase` |

## Made private (1)

| Constant | Module:line | Evidence |
| --- | --- | --- |
| `Hex.RealClosure.BaseContext.BaseTower.bindings_empty` | `HexRealClosure.BasePermutationTotal`:95 | Made private: rfl lemma; its only use is the `simp only` at HexRealClosure/BasePermutationTotal.lean:108 |
