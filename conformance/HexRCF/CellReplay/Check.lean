/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRCF.CellReplay.Schema
public import HexRealCoefficients.CellRead
public import HexRCF.CellReplay.Literals

public section
open Hex Hex.RealClosure Hex.RealClosure.Tower Hex.SignDet
open Hex.RCF.SelectedRootTests Hex.RCF.RealCoefficients
open RootReplayConformance Hex.RCF.RealCoefficients.CellReplayTests.Schema
namespace Hex.RCF.RealCoefficients.CellReplayTests.Check
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768

def packet : Codec.Json := .arr #[CellReplayTests.Literals.sections, CellReplayTests.Literals.sectors]
def restored := CellRead.read Data.base.codec [] wholeResult values formula packet
#root_check restored.toOption.isSome = true => accepted

def evidence := restored.toOption.get accepted
#root_check (match CellRead.read Data.base.codec [0] wholeResult values formula
  Codec.Json.Value.null with | .error .divisor => true | _ => false) = true => zero_before_decode

def falseMatrix : RealFormula.QF 1 := .and formula .ff
def falseEvidence : CellReplay.Evidence wholeResult values falseMatrix :=
  ⟨evidence.sections, evidence.sectors, fun cut =>
    ⟨(evidence.sectorRows cut).root, (evidence.sectorRows cut).bound,
      (evidence.sectorRows cut).signs⟩⟩

def trueMatrix : RealFormula.QF 1 := .or formula .tt
def trueEvidence : CellReplay.Evidence wholeResult values trueMatrix :=
  ⟨evidence.sections, evidence.sectors, fun cut =>
    ⟨(evidence.sectorRows cut).root, (evidence.sectorRows cut).bound,
      (evidence.sectorRows cut).signs⟩⟩

def sectionFields := (Codec.tuple 2 CellReplayTests.Literals.sections).toOption.get (by decide +kernel)
def sectorFields := (Codec.tuple 3 CellReplayTests.Literals.sectors).toOption.get (by decide +kernel)
def swappedSections : Codec.Json := .arr #[.arr #[sectionFields[1], sectionFields[0]], CellReplayTests.Literals.sectors]
def omittedSector : Codec.Json := .arr #[CellReplayTests.Literals.sections, .arr #[sectorFields[0], sectorFields[1]]]

-- One kernel replay decides every check over the restored evidence, so the
-- certificate is decoded once rather than once per check.
#root_check (Decidable.decide (CellReplay.check values formula [] cert wholeResult evidence .existsReal = .ok true) &&
  Decidable.decide (CellReplay.check values formula [] cert wholeResult evidence .forallReal = .ok false) &&
  Decidable.decide (CellReplay.check values formula [0] cert wholeResult evidence .existsReal = .error .divisor) &&
  Decidable.decide (CellReplay.check values falseMatrix [] cert wholeResult falseEvidence .existsReal = .ok false) &&
  Decidable.decide (CellReplay.check values falseMatrix [] cert wholeResult falseEvidence .forallReal = .ok false) &&
  Decidable.decide (CellReplay.check values trueMatrix [] cert wholeResult trueEvidence .forallReal = .ok true) &&
  Decidable.decide ((match CellRead.read Data.base.codec [] wholeResult values formula swappedSections with | .error .evidence => true | _ => false) = true) &&
  Decidable.decide ((match CellRead.read Data.base.codec [] wholeResult values formula omittedSector with | .error .evidence => true | _ => false) = true)) = true => checks

theorem checked :
    CellReplay.check values formula [] cert wholeResult evidence .existsReal = .ok true ∧
    CellReplay.check values formula [] cert wholeResult evidence .forallReal = .ok false ∧
    CellReplay.check values formula [0] cert wholeResult evidence .existsReal = .error .divisor ∧
    CellReplay.check values falseMatrix [] cert wholeResult falseEvidence .existsReal = .ok false ∧
    CellReplay.check values falseMatrix [] cert wholeResult falseEvidence .forallReal = .ok false ∧
    CellReplay.check values trueMatrix [] cert wholeResult trueEvidence .forallReal = .ok true ∧
    (match CellRead.read Data.base.codec [] wholeResult values formula swappedSections with | .error .evidence => true | _ => false) = true ∧
    (match CellRead.read Data.base.codec [] wholeResult values formula omittedSector with | .error .evidence => true | _ => false) = true := by
  have h := checks
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  exact h
theorem exists_checked : CellReplay.check values formula [] cert wholeResult evidence .existsReal = .ok true := checked.1
theorem forall_false : CellReplay.check values formula [] cert wholeResult evidence .forallReal = .ok false := checked.2.1
theorem zero_refused : CellReplay.check values formula [0] cert wholeResult evidence .existsReal = .error .divisor := checked.2.2.1
theorem exists_false : CellReplay.check values falseMatrix [] cert wholeResult falseEvidence .existsReal = .ok false := checked.2.2.2.1
theorem false_all : CellReplay.check values falseMatrix [] cert wholeResult falseEvidence .forallReal = .ok false := checked.2.2.2.2.1
theorem forall_checked : CellReplay.check values trueMatrix [] cert wholeResult trueEvidence .forallReal = .ok true := checked.2.2.2.2.2.1
theorem wrong_sections : (match CellRead.read Data.base.codec [] wholeResult values formula swappedSections with | .error .evidence => true | _ => false) = true := checked.2.2.2.2.2.2.1
theorem missing_sector : (match CellRead.read Data.base.codec [] wholeResult values formula omittedSector with | .error .evidence => true | _ => false) = true := checked.2.2.2.2.2.2.2

theorem guarded_checked : CellReplay.check values formula [-1] cert wholeResult evidence .existsReal = .ok true := by
  have same : CellReplay.check values formula [-1] cert wholeResult evidence .existsReal =
      CellReplay.check values formula [] cert wholeResult evidence .existsReal := by rfl
  exact same.trans exists_checked

theorem extra_checked : CellReplay.check values formula [-1, 2] cert wholeResult evidence .existsReal = .ok true := by
  have same : CellReplay.check values formula [-1, 2] cert wholeResult evidence .existsReal =
      CellReplay.check values formula [] cert wholeResult evidence .existsReal := by rfl
  exact same.trans exists_checked

theorem negative_guard : Data.rational.value (-1 : Data.base.Value) = (-1 : ℝ) := by
  rw [Data.rational.neg, Data.rational.one]

theorem source : ∃ x : ℝ, formula.toProp (RealFormula.append (fun i => Data.rational.value (values i)) x) :=
  CellReplay.check_sound Data.rational values formula [] cert wholeResult evidence .existsReal exists_checked
#print axioms source
end Hex.RCF.RealCoefficients.CellReplayTests.Check
