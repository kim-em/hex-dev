/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module
public import HexRealClosure.Yun
public import HexRealClosure.Bounds
public import HexRealClosure.Deflation
public import HexRealClosure.Bisection
public import HexRealClosure.BisectionFrontier
public import HexRealClosure.Isolation
public import HexRealClosure.IsolationPolicy
public import HexRealClosure.RootPolicy
public import HexRealClosure.TowerRootPolicy
public import HexRealClosure.IsolationRoots
public import HexRealClosure.RootMerge
public import HexRealClosure.RootOrder
public import HexRealClosure.ZeroFactor
public import HexRealClosure.RootFactors
public import HexRealClosure.CompleteRoots
public import HexRealClosure.Trivial
public import HexRealClosure.TrivialTower
public import HexRealClosure.BaseCodec
public import HexRealClosure.BasePolynomial
public import HexRealClosure.BaseCatalog
public import HexRealClosure.BaseHistory
public import HexRealClosure.RatBase
public import HexRealClosure.ConstructedCatalog
public import HexRealClosure.ConstructedGather
public import HexRealClosure.BaseInclusion
public import HexRealClosure.BaseReconciliation
public import HexRealClosure.BaseEmbedding
public import HexRealClosure.BaseSubsequence
public import HexRealClosure.BasePermutation
public import HexRealClosure.BasePermutationTotal
public import HexRealClosure.SignCodec
public import HexRealClosure.ContextOperations
public import HexRealClosure.ValueSigns
public import HexRealClosure.SignFacts
public import HexRealClosure.Packing
public import HexRealClosure.RecordPackets
public import HexRealClosure.RecordOperations
public import HexRealClosure.RecordQueries
public import HexRealClosure.RecordReaders
public import HexRealClosure.QueryOperations
public import HexRealClosure.InversePackets
public import HexRealClosure.ChildPackets
public import HexRealClosure.InverseReplay
public import HexRealClosure.PackingReplay
public import HexRealClosure.InversePacking
public import HexRealClosure.InverseEquation
public import HexRealClosure.ReplayOperations
public import HexRealClosure.FactOperations
public import HexRealClosure.SignReplay
public import HexRealClosure.SignRequests
public import HexRealClosure.RootReplay
public import HexRealClosure.SignEvidence
public import HexRealClosure.AlgebraicContext
public import HexRealClosure.AlgebraicReencode
public import HexRealClosure.TowerCatalog
public import HexRealClosure.TowerBytes
public import HexRealClosure.RootFrame
public import HexRealClosure.FrameRoundtrip
public import HexRealClosure.RootFormat
public import HexRealClosure.FrameFormat
public import HexRealClosure.TowerOrder
public import HexRealClosure.TowerRefinement
public import HexRealClosure.TowerTransport
public import HexRealClosure.TowerReuse
public import HexRealClosure.TowerSuffix
public import HexRealClosure.TowerPresentation
public import HexRealClosure.TowerEnlarge
public import HexRealClosure.TowerEnlargement
public import HexRealClosure.LiveContext
public import HexRealClosure.SharedBase
public import HexRealClosure.ReconciledGather
public import HexRealClosure.ReconciledLive
public import HexRealClosure.ReconciledBase
public import HexRealClosure.LiveRequest
public import HexRealClosure.TowerSplit
public import HexRealClosure.LiveTransport
public import HexRealClosure.LiveFrame
public import HexRealClosure.SharedPresentation
public import HexRealClosure.TowerRoots
public import HexRealClosure.RootTransport
public import HexRealClosure.RootCollection
public import HexRealClosure.Sample
public import HexRealClosure.SampleSigns
public import HexRealClosure.QAdjoin
public import HexRealClosure.NumberField
public import HexRealClosure.NumberFieldTower

public import HexRealClosure.RootBytes
public import HexRealClosure.TowerRepr

public import HexRealClosure.BaseStagedReorder

/-!
# HexRealClosure

Executable finite towers of real extensions over an ordered base: staged bases of
registered real constants and positive infinitesimals, followed by algebraic
levels that each adjoin one real root, selected by a checked descriptor whose defining
polynomial, interval and derivative signs together determine a unique root. Provides
exact arithmetic, signs and comparison at every level, Yun decomposition,
complete ordered root sets with multiplicities, section and sector samples,
checked enlargement and transport between contexts, and serialization. The
companion `HexRealClosureTheory` proves the correspondence with ordered real
closed fields.
-/
