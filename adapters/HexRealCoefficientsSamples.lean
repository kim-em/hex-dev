/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRealCoefficients.Basic
public import HexRealCoefficients.AlgebraicCells
public import HexRealCoefficients.AlgebraicPreparation
public import HexRealCoefficients.BoundarySigns
public import HexRealCoefficients.CellAlignment
public import HexRealCoefficients.CellBuild
public import HexRealCoefficients.CellCodec
public import HexRealCoefficients.CellDecision
public import HexRealCoefficients.CellDiscover
public import HexRealCoefficients.CellEncode
public import HexRealCoefficients.CellExecution
public import HexRealCoefficients.CellFootprint
public import HexRealCoefficients.CellOperations
public import HexRealCoefficients.CellPacketConvert
public import HexRealCoefficients.CellPacketRead
public import HexRealCoefficients.CellPacketTransport
public import HexRealCoefficients.CellPackets
public import HexRealCoefficients.CellProgress
public import HexRealCoefficients.CellQuote
public import HexRealCoefficients.CellRead
public import HexRealCoefficients.CellReplay
public import HexRealCoefficients.CellReuse
public import HexRealCoefficients.CompleteReplay
public import HexRealCoefficients.FieldSelection
public import HexRealCoefficients.FiniteQuote
public import HexRealCoefficients.FiniteSigns
public import HexRealCoefficients.Gather
public import HexRealCoefficients.GatherCells
public import HexRealCoefficients.InverseReplay
public import HexRealCoefficients.NativeFormula
public import HexRealCoefficients.NativeSamples
public import HexRealCoefficients.NativeSelection
public import HexRealCoefficients.NativeSources
public import HexRealCoefficients.NativeSpecialize
public import HexRealCoefficients.NumberField
public import HexRealCoefficients.NumberFieldCells
public import HexRealCoefficients.PointBuild
public import HexRealCoefficients.PointQuote
public import HexRealCoefficients.PointReplay
public import HexRealCoefficients.PointRows
public import HexRealCoefficients.Quote
public import HexRealCoefficients.RationalQuote
public import HexRealCoefficients.RealModel
public import HexRealCoefficients.Realization
public import HexRealCoefficients.ReconciledGather
public import HexRealCoefficients.RegisteredGather
public import HexRealCoefficients.RepresentationCells
public import HexRealCoefficients.RootBuild
public import HexRealCoefficients.RootCells
public import HexRealCoefficients.RootCodec
public import HexRealCoefficients.RootContext
public import HexRealCoefficients.RootHeader
public import HexRealCoefficients.RootPrepare
public import HexRealCoefficients.RootQuote
public import HexRealCoefficients.RootReplay
public import HexRealCoefficients.RootTable
public import HexRealCoefficients.RootTableCodec
public import HexRealCoefficients.RootTransport
public import HexRealCoefficients.RowEncode
public import HexRealCoefficients.RowOperations
public import HexRealCoefficients.RowPacketQuote
public import HexRealCoefficients.RowQuote
public import HexRealCoefficients.RowReplay
public import HexRealCoefficients.Samples
public import HexRealCoefficients.ScalarPacket
public import HexRealCoefficients.ScalarPacketQuote
public import HexRealCoefficients.ScalarQuote
public import HexRealCoefficients.SectionBuild
public import HexRealCoefficients.SectionQuote
public import HexRealCoefficients.SectionReplay
public import HexRealCoefficients.SectorEncode
public import HexRealCoefficients.SectorReplay
public import HexRealCoefficients.SectorRequest
public import HexRealCoefficients.SectorSamples
public import HexRealCoefficients.SelectedBytes
public import HexRealCoefficients.SelectedFormula
public import HexRealCoefficients.SignatureQuote
public import HexRealCoefficients.SourceBuild
public import HexRealCoefficients.SourceIdentity
public import HexRealCoefficients.SourceIdentityQuote
public import HexRealCoefficients.SourceSelection
public import HexRealCoefficients.TowerCompile
public import HexRealClosureTheory.LevelRealization
public import HexRealClosureTheory.LiveReplay
public import HexRealClosureTheory.OwnerLevels
public import HexRealClosureTheory.ReconciledReplay
public import HexRealClosureTheory.ReplayRealization
public import HexRealClosureTheory.SampleComplete
public import HexRealClosureTheory.SampleExport
public meta import HexRealCoefficients.TowerCompile
public meta import HexRealCoefficients.SourceIdentityQuote
public meta import HexRealCoefficients.SectionQuote
public meta import HexRealCoefficients.PointQuote
public meta import HexRealCoefficients.Quote
public meta import HexRealCoefficients.RowQuote
public meta import HexRealCoefficients.RootHeader
public meta import HexRealCoefficients.RootPrepare
public meta import HexRealCoefficients.RootContext
public meta import HexRealCoefficients.SignatureQuote
public meta import HexRealCoefficients.RootQuote
public meta import HexRealCoefficients.RationalQuote
public meta import HexRealCoefficients.ScalarQuote
public meta import HexRealCoefficients.ScalarPacketQuote
public meta import HexRealCoefficients.CellQuote
public meta import HexRealCoefficients.AlgebraicPreparation
public meta import HexRealCoefficients.RealModel
public meta import HexRealCoefficients.FiniteQuote

/-! Tower samples for the closed real coefficients of `rcf`: cell decompositions over
real-closure towers (`AlgebraicCells`, `GatherCells`), their native sample, source and
selection searches, the packet replays `CellReplay`, `CompleteReplay`, `SectionReplay` and
`PointReplay`, their kernel quotations, the one-infinitesimal realization
(`Realization`), and the nested sample exporter of `HexRealClosureTheory` with its
completeness theorem, over `HexRealCoefficients.Basic`. No `rcf` handler reaches these modules. They are the development for
using tower samples inside `rcf`, built in CI and not released. -/
