import ProximityPrize.SubmissionBinaryLower.BetaKernelNodePole
import ProximityPrize.SubmissionBinaryLower.NativePlaceBetaGeometricRows6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNormalized6432
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceBetaNativeBudgets6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceSquareBranch6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceBeta6407
import Mathlib.Data.Nat.Find
import ProximityPrize.SubmissionBinaryLower.BetaLog41
import ProximityPrize.SubmissionBinaryLower.BetaKOne42

-- Source unit BetaKernelJ0NodeTotals.lean
section UnitOfBetaKernelJ0NodeTotals
set_option Elab.async false

-- merged module BetaKernelNativeTypes
section Merged_BetaKernelNativeTypes
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

open B6407NativePlace
open scoped Classical BigOperators

def nodeKind : ℕ → NodePole.Kind
  | 0 => .B
  | 1 => .T
  | _+2 => .H



/-- Finite batches can record counts of palette coordinates without bounding
the geometric places themselves. -/
noncomputable def count {F : Type*} {n : ℕ} (s : Finset F) (tag : F → Fin n) (i : Fin n) : ℕ :=
  (s.filter fun x => tag x=i).card

theorem sum_by_palette {F : Type*} {n : ℕ} (sites : Finset F) (tag : F → Fin n) (w : Fin n → ℤ) :
    (∑ i, w i * (count sites tag i : ℤ)) = ∑ x ∈ sites, w (tag x) := by
  calc
    _ = ∑ i, ∑ x ∈ sites, if tag x=i then w i else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul,mul_comm]
      rfl
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x hx
      simp [eq_comm]

structure ExteriorPole where
  order : ℤ
  sourceOrder : ℤ
  leading : ℤ
  middle : ℤ

/-- Exterior pole columns in the order used by the native j0 type model. -/
def exteriorPalette : Fin 32 → ExteriorPole :=
  ![⟨1,0,3,1⟩, ⟨1,0,4,0⟩, ⟨1,1,3,0⟩, ⟨2,0,6,0⟩, ⟨2,1,6,1⟩, ⟨2,1,7,0⟩,
    ⟨3,0,9,1⟩, ⟨3,0,10,0⟩, ⟨3,1,9,0⟩, ⟨4,0,12,0⟩, ⟨4,1,11,0⟩,
    ⟨5,0,15,1⟩, ⟨5,0,16,0⟩, ⟨5,1,15,0⟩, ⟨6,0,18,0⟩, ⟨6,1,17,0⟩,
    ⟨7,0,20,0⟩, ⟨7,1,20,1⟩, ⟨7,1,21,0⟩, ⟨8,0,24,0⟩, ⟨8,1,23,0⟩,
    ⟨9,0,26,0⟩, ⟨9,1,26,1⟩, ⟨9,1,27,0⟩, ⟨10,0,29,1⟩, ⟨10,0,30,0⟩,
    ⟨10,1,29,0⟩, ⟨11,0,32,0⟩, ⟨11,1,31,0⟩, ⟨12,0,35,1⟩,
    ⟨12,0,36,0⟩, ⟨12,1,35,0⟩]






def tauTwoClass (j : Fin 5) (a H ρ m : ℤ) : Prop :=
  match j.val with
  | 0 => a=2 ∧ H=2 ∧ ρ=0 ∧ m=4
  | 1 => a=1 ∧ H=1 ∧ ρ=1 ∧ m=3
  | 2 => a=0 ∧ H=0 ∧ ρ=2 ∧ m=2
  | 3 => a=4 ∧ H=0 ∧ ρ=0 ∧ m=4
  | _ => 6≤ a+H+2*ρ


section Native

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6407Table4Common
open B6407TerminalResultant

local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "emb" => algebraMap Fld L
local notation "I" => BinaryIRSProfile.Index

structure PlaceInputs (D : KerD45Data) (p q r : Fld[X]) : Prop where
  middle : D.gj 1 ≠ 0
  qNonzero : q ≠ 0
  pSquare : p^2 = (D.gj 2*D.gj 0).derivative
  qSquare : q^2 = (D.gj 2*D.gj 1).derivative
  rSquare : r^2 = (D.gj 1*D.gj 0).derivative

abbrev Outside (x : L) :=
  ∀ i : BinaryIRSProfile.Index, emb (BinaryIRSProfile.domain i) ≠ x

noncomputable def leadingOrder (D : KerD45Data) (x : L) : ℤ :=
  ((D.gj 2).map emb).rootMultiplicity x

noncomputable def middleExteriorOrder (D : KerD45Data) (x : L) : ℤ :=
  ((D.gj 1).map emb).rootMultiplicity x

noncomputable def ROrder {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    (data : NativeFlatBetaData S p q r) (x : L) : ℤ := ord x (extend emb data.R)


structure ExteriorAssignment {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    (data : NativeFlatBetaData S p q r) (sites : Finset L) where
  tag : L → Fin 32
  fits : ∀ x ∈ sites, (exteriorPalette (tag x)).order=-(ROrder data x) ∧
    (exteriorPalette (tag x)).sourceOrder=(data.source.map emb).rootMultiplicity x ∧
    (exteriorPalette (tag x)).leading≤ leadingOrder D x ∧
    (exteriorPalette (tag x)).middle≤ middleExteriorOrder D x


theorem ExteriorAssignment.budgets {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {sites : Finset L} (A : ExteriorAssignment data sites) :
    (∑ i, (exteriorPalette i).leading*(count sites A.tag i : ℤ)) ≤ ∑ x∈sites, leadingOrder D x ∧
    (∑ i, (exteriorPalette i).middle*(count sites A.tag i : ℤ)) ≤ ∑ x∈sites, middleExteriorOrder D x ∧
    (∑ i, (exteriorPalette i).order*(count sites A.tag i : ℤ)) = ∑ x∈sites, -(ROrder data x) := by
  refine ⟨?_,?_,?_⟩
  · rw [sum_by_palette]; exact Finset.sum_le_sum fun x hx => (A.fits x hx).2.2.1
  · rw [sum_by_palette]; exact Finset.sum_le_sum fun x hx => (A.fits x hx).2.2.2
  · rw [sum_by_palette]; exact Finset.sum_congr rfl fun x hx => (A.fits x hx).1


structure TauTwoAssignment {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    (data : NativeFlatBetaData S p q r) (sites : Finset L) where
  tag : L → Fin 5
  pole : L → ℤ
  fits : ∀ x ∈ sites, tauTwoClass (tag x) (leadingOrder D x) (middleExteriorOrder D x)
    (ROrder data x) (pole x)


def tauTwoLeading : Fin 5 → ℤ := ![2,1,0,4,0]
def tauTwoMiddle : Fin 5 → ℤ := ![2,1,0,0,0]
def tauTwoROrd : Fin 5 → ℤ := ![0,1,2,0,0]

theorem TauTwoAssignment.budgets {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {sites : Finset L} (A : TauTwoAssignment data sites) :
    let large := sites.filter fun x => A.tag x=4
    (∑ j, tauTwoLeading j * (count sites A.tag j : ℤ)) + (∑ x∈large,leadingOrder D x) =
        ∑ x∈sites,leadingOrder D x ∧
    (∑ j, tauTwoMiddle j * (count sites A.tag j : ℤ)) + (∑ x∈large,middleExteriorOrder D x) =
        ∑ x∈sites,middleExteriorOrder D x ∧
    (∑ j, tauTwoROrd j * (count sites A.tag j : ℤ)) + (∑ x∈large,ROrder data x) =
        ∑ x∈sites,ROrder data x ∧
    6*(large.card : ℤ) ≤ large.sum (fun x => leadingOrder D x+middleExteriorOrder D x+2*ROrder data x) := by
  dsimp only
  have one (x : L) (hx : x∈sites) :
      tauTwoLeading (A.tag x)+(if A.tag x=4 then leadingOrder D x else 0)=leadingOrder D x ∧
      tauTwoMiddle (A.tag x)+(if A.tag x=4 then middleExteriorOrder D x else 0)=middleExteriorOrder D x ∧
      tauTwoROrd (A.tag x)+(if A.tag x=4 then ROrder data x else 0)=ROrder data x := by
    have w := A.fits x hx
    generalize e : A.tag x = j at w ⊢
    fin_cases j <;> norm_num [tauTwoClass,tauTwoLeading,tauTwoMiddle,tauTwoROrd] at w ⊢
    all_goals rcases w with ⟨a,h,r,_⟩ <;> simp [a,h,r]
  refine ⟨?_,?_,?_,?_⟩
  · rw [sum_by_palette,Finset.sum_filter,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x hx => (one x hx).1
  · rw [sum_by_palette,Finset.sum_filter,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x hx => (one x hx).2.1
  · rw [sum_by_palette,Finset.sum_filter,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x hx => (one x hx).2.2
  · let large := sites.filter fun x => A.tag x=4
    change 6*(large.card : ℤ) ≤ large.sum (fun x => leadingOrder D x+middleExteriorOrder D x+2*ROrder data x)
    have bounded (x : L) (hx : x∈large) :
        (6 : ℤ)≤ leadingOrder D x+middleExteriorOrder D x+2*ROrder data x := by
      obtain ⟨h,e⟩ := Finset.mem_filter.mp hx
      have w := A.fits x h
      simpa [e,tauTwoClass] using w
    simpa [Finset.sum_const,mul_comm] using (Finset.sum_le_sum bounded)

structure NodeColumn where
  kind : NodePole.Kind
  pole : Fin 12
  leading : ℤ
  middle : ℤ

def nodePalette : List NodeColumn :=
  [NodePole.Kind.H, .T, .B].flatMap fun c =>
    (List.finRange 12).flatMap fun o =>
      (NodePole.columns c false o).map fun p => ⟨c,o,p.1,p.2⟩


noncomputable def nodeMiddle (D : KerD45Data) (i : I) : ℤ :=
  ord (BinaryIRSProfile.domain i) (planeMap (D.gj 1)/planeMap Ndom)


structure NodeAssignment {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    (data : NativeFlatBetaData S p q r) (sites : Finset I) where
  tag : I → Fin nodePalette.length
  fits : ∀ i ∈ sites, let col := nodePalette.get (tag i)
    col.kind=nodeKind (D.k i) ∧ NodePole.rho col.pole=ord (BinaryIRSProfile.domain i) data.R ∧
      col.leading≤((D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i) : ℤ) ∧
      col.middle≤ nodeMiddle D i


theorem NodeAssignment.budgets {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {sites : Finset I} (A : NodeAssignment data sites) :
    (∑ i, (nodePalette.get i).leading*(count sites A.tag i : ℤ)) ≤
        ∑ x∈sites, ((D.gj 2).rootMultiplicity (BinaryIRSProfile.domain x) : ℤ) ∧
    (∑ i, (nodePalette.get i).middle*(count sites A.tag i : ℤ)) ≤ ∑ x∈sites, nodeMiddle D x ∧
    (∑ i, NodePole.rho (nodePalette.get i).pole*(count sites A.tag i : ℤ)) =
      ∑ x∈sites, ord (BinaryIRSProfile.domain x) data.R := by
  refine ⟨?_,?_,?_⟩
  · rw [sum_by_palette]; exact Finset.sum_le_sum fun x hx => (A.fits x hx).2.2.1
  · rw [sum_by_palette]; exact Finset.sum_le_sum fun x hx => (A.fits x hx).2.2.2
  · rw [sum_by_palette]; exact Finset.sum_congr rfl fun x hx => (A.fits x hx).2.1


end Native


end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelNativeTypes

-- merged module BetaKernelJ0NodeRoots
section Merged_BetaKernelJ0NodeRoots
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

open Polynomial B6401Params B6407NativePlace B6407Table4Common B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option maxRecDepth 6000
set_option maxHeartbeats 2500000

local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

/-- The original-node ABC alternatives at a positive numerator order.
Index zero is the regular case with the exported plane-pole coordinate zero. -/
def nodeRootClass (j : Fin 7) (c a H ρ τ m : ℤ) : Prop :=
  let A := a+4+4*ρ-8*τ
  let B := 1+H-2*m
  let C := a+4*ρ+3
  match j.val with
  | 0 => m=0 ∧ c≤ A
  | 1 => 2*τ≤ m+ρ ∧ 4*m+c≤ a ∧ c≤ B
  | 2 => 2*τ≤ m+ρ ∧ B=a-4*m
  | 3 => m+ρ+2≤2*τ ∧ c≤ A ∧ c≤ B
  | 4 => m+ρ+2≤2*τ ∧ B=A
  | 5 => m+ρ+1=2*τ ∧ c≤ C ∧ c≤ B
  | _ => m+ρ+1=2*τ ∧ A≤ B ∧ B≤ C


def nodeKindIndex (k : ℕ) : Fin 3 := if 2≤ k then 0 else if 1≤ k then 1 else 2

def nodeShift (k : Fin 3) : ℤ := if k=0 then 0 else 1

def nodeContact (k : Fin 3) : ℤ := ![3,1,0] k

def nodeWronskian (k : Fin 3) : ℤ := ![5,1,0] k

def nodeDetAllowance (k : Fin 3) : ℤ := if k=2 then 1 else 0


noncomputable def nodeROrder {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    (data : NativeFlatBetaData S p q r) (i : I) : ℤ :=
  ord (BinaryIRSProfile.domain i) data.R

noncomputable def nodeLeading (D : KerD45Data) (i : I) : ℤ :=
  (D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i)

noncomputable def nodeTau {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    (data : NativeFlatBetaData S p q r) (i : I) : ℤ :=
  data.d.rootMultiplicity (BinaryIRSProfile.domain i)

structure NodeRootAssignment {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    (data : NativeFlatBetaData S p q r) (sites : Finset I) where
  tag : I → Fin 7
  m : I → ℤ
  fits : ∀ i∈sites,
    let k := nodeKindIndex (D.k i)
    let a := nodeLeading D i
    let H := nodeMiddle D i
    let ρ := nodeROrder data i
    let τ := nodeTau data i
    1≤τ ∧ 0≤ a ∧ 0≤ H+nodeShift k ∧ 0≤ m i ∧ -nodeDetAllowance k≤ a+2*ρ ∧
      nodeRootClass (tag i) (nodeContact k) a H ρ τ (m i) ∧
      (tag i≠0 → m i≤2*(a+2*ρ)+2-nodeContact k ∧
        5*m i+nodeWronskian k≤ a+H-1+8*τ)



end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelJ0NodeRoots

-- merged module BetaKernelJ0NodeTotals
section Merged_BetaKernelJ0NodeTotals
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

open Polynomial B6407NativePlace B6407Table4Common
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option maxRecDepth 6500
set_option maxHeartbeats 3200000

local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

def NodeRootAssignment.group {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {sites : Finset I} (A : NodeRootAssignment data sites)
    (k : Fin 3) (c : Fin 7) : Finset I :=
  sites.filter fun i => nodeKindIndex (D.k i)=k ∧ A.tag i=c

structure NodeRootTotals where
  tau : ℤ
  count : ℤ
  leading : ℤ
  middle : ℤ
  planePole : ℤ
  ROrder : ℤ

noncomputable def NodeRootAssignment.totals {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {sites : Finset I} (A : NodeRootAssignment data sites)
    (k : Fin 3) (c : Fin 7) : NodeRootTotals :=
  let g := A.group k c
  ⟨∑ i∈g,nodeTau data i,g.card,∑ i∈g,nodeLeading D i,
    ∑ i∈g,(nodeMiddle D i+nodeShift k),∑ i∈g,A.m i,∑ i∈g,nodeROrder data i⟩

def NodeRootTotals.geometry (t : NodeRootTotals) (k : Fin 3) (c : Fin 7) : Prop :=
  let n := t.count
  let u := t.tau
  let a := t.leading
  let H := t.middle-nodeShift k*n
  let ρ := t.ROrder
  let m := t.planePole
  let A := a+4*n+4*ρ-8*u
  let B := n+H-2*m
  let C := a+4*ρ+3*n
  let cap := nodeContact k*n
  match c.val with
  | 0 => m=0 ∧ cap≤ A
  | 1 => 2*u≤ m+ρ ∧ 4*m+cap≤ a ∧ cap≤ B
  | 2 => 2*u≤ m+ρ ∧ B=a-4*m
  | 3 => m+ρ+2*n≤2*u ∧ cap≤ A ∧ cap≤ B
  | 4 => m+ρ+2*n≤2*u ∧ B=A
  | 5 => m+ρ+n=2*u ∧ cap≤ C ∧ cap≤ B
  | _ => m+ρ+n=2*u ∧ A≤ B ∧ B≤ C

private theorem sum_shape {J : Type*} (s : Finset J) (a H r u m : J → ℤ)
    (k : Fin 3) (c : Fin 7)
    (h : ∀ i∈s, nodeRootClass c (nodeContact k) (a i) (H i) (r i) (u i) (m i)) :
    (NodeRootTotals.mk (∑ i∈s,u i) s.card (∑ i∈s,a i) (∑ i∈s,(H i+nodeShift k))
      (∑ i∈s,m i) (∑ i∈s,r i)).geometry k c := by
  simp only [NodeRootTotals.geometry,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  rw [show (s.card:ℤ)*nodeShift k=nodeShift k*s.card by ring,add_sub_cancel_right]
  fin_cases c <;> simp only [nodeRootClass] at h <;> dsimp only
  all_goals
    repeat' apply And.intro
    all_goals
      first
      | simpa [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_mul,mul_comm] using
          Finset.sum_le_sum (fun i hi => (h i hi).1)
      | simpa [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_mul,mul_comm] using
          Finset.sum_le_sum (fun i hi => (h i hi).2)
      | simpa [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_mul,mul_comm] using
          Finset.sum_le_sum (fun i hi => (h i hi).2.1)
      | simpa [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_mul,mul_comm] using
          Finset.sum_le_sum (fun i hi => (h i hi).2.2)
      | simpa [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_mul,mul_comm] using
          Finset.sum_congr (rfl : s=s) (fun i hi => (h i hi).1)
      | simpa [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_mul,mul_comm] using
          Finset.sum_congr (rfl : s=s) (fun i hi => (h i hi).2)

theorem NodeRootAssignment.budgets {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {sites : Finset I} (A : NodeRootAssignment data sites)
    (k : Fin 3) (c : Fin 7) :
    let t := A.totals k c
    t.count≤ t.tau ∧ 0≤ t.count ∧ 0≤ t.tau ∧ 0≤ t.leading ∧ 0≤ t.middle ∧ 0≤ t.planePole ∧
    -nodeDetAllowance k*t.count≤ t.leading+2*t.ROrder ∧ t.geometry k c ∧
    (c≠0 → t.planePole≤2*t.leading+4*t.ROrder+(2-nodeContact k)*t.count ∧
      5*t.planePole+(nodeWronskian k+1+nodeShift k)*t.count≤ t.leading+t.middle+8*t.tau) := by
  dsimp only [NodeRootAssignment.totals]
  let g := A.group k c
  have h (i : I) (hi : i∈g) :=
    A.fits i (Finset.mem_filter.mp hi).1
  have equal (i : I) (hi : i∈g) : nodeKindIndex (D.k i)=k ∧ A.tag i=c := (Finset.mem_filter.mp hi).2
  have s (i : I) (hi : i∈g) := h i hi
  have n : (g.card:ℤ)≤∑ i∈g,nodeTau data i := by
    simpa using Finset.sum_le_sum (fun i hi => (s i hi).1)
  refine ⟨n,Int.natCast_nonneg _, (Int.natCast_nonneg _).trans n,
    Finset.sum_nonneg (fun i hi => (s i hi).2.1),
    Finset.sum_nonneg (fun i hi => by simpa only [(equal i hi).1] using (s i hi).2.2.1),
    Finset.sum_nonneg (fun i hi => (s i hi).2.2.2.1),?_,?_,?_⟩
  · have e (i : I) (hi : i∈g) : -nodeDetAllowance k≤ nodeLeading D i+2*nodeROrder data i := by
      simpa only [(equal i hi).1] using (s i hi).2.2.2.2.1
    simpa [Finset.sum_add_distrib,Finset.mul_sum,mul_comm] using Finset.sum_le_sum e
  · apply sum_shape g
    intro i hi
    simpa only [(equal i hi).1,(equal i hi).2] using (s i hi).2.2.2.2.2.1
  · intro cn
    have pick (i : I) (hi : i∈g) :=
      (s i hi).2.2.2.2.2.2 ((equal i hi).2.symm ▸ cn)
    have lhs (i : I) (hi : i∈g) :
        A.m i≤2*nodeLeading D i+4*nodeROrder data i+(2-nodeContact k) := by
      have v := (pick i hi).1
      rw [(equal i hi).1] at v
      linarith only [v]
    have rhs (i : I) (hi : i∈g) :
        5*A.m i+(nodeWronskian k+1+nodeShift k)≤ nodeLeading D i+
          (nodeMiddle D i+nodeShift k)+8*nodeTau data i := by
      have v := (pick i hi).2
      rw [(equal i hi).1] at v
      linarith only [v]
    constructor
    · have hsum := Finset.sum_le_sum lhs
      simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at hsum
      linarith only [hsum, mul_comm (g.card:ℤ) (2-nodeContact k)]
    · have hsum := Finset.sum_le_sum rhs
      simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at hsum ⊢
      linarith only [hsum, mul_comm (g.card:ℤ) (nodeWronskian k+1+nodeShift k)]


end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelJ0NodeTotals
end UnitOfBetaKernelJ0NodeTotals

-- Source unit BetaKernelExteriorRoots.lean
section UnitOfBetaKernelExteriorRoots
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6407Table4Common B6407NativePlace B6407TerminalResultant
open scoped Classical BigOperators

set_option maxRecDepth 6200
set_option maxHeartbeats 2500000

local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "emb" => algebraMap Fld L

def exteriorRootClass (c : Fin 3) (a H rho tau m : ℤ) : Prop :=
  match c.val with
  | 0 => 2*tau≤ m+rho
  | 1 => 8*tau+H≤2*m+4*rho+a
  | _ => 8*tau≤4*rho+a

noncomputable def tauOrder {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    (data : NativeFlatBetaData S p q r) (x : L) : ℤ :=
  (data.d.map emb).rootMultiplicity x

structure ExteriorRootAssignment {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    (data : NativeFlatBetaData S p q r) (sites : Finset L) where
  tag : L → Fin 3
  m : L → ℤ
  positive : ∀ x∈sites, 0< tauOrder data x
  shape : ∀ x∈sites,
    let a := leadingOrder D x
    let H := middleExteriorOrder D x
    let r := ROrder data x
    let t := tauOrder data x
    0≤ a ∧ 0≤ H ∧ 0≤ m x ∧ 0≤ a+2*r ∧ m x≤2*(a+2*r) ∧ 5*m x≤ a+H+8*t ∧
      exteriorRootClass (tag x) a H r t (m x)

noncomputable def exteriorRootAssignment {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    (data : NativeFlatBetaData S p q r) (G : PlaceInputs D p q r) (sites : Finset L)
    (outside : ∀ x∈sites, Outside x) (positive : ∀ x∈sites, 0< tauOrder data x) :
    ExteriorRootAssignment data sites := by
  have choose (x : L) (hx : x∈sites) : ∃ c : Fin 3, ∃ m : ℤ,
      let a := leadingOrder D x
      let H := middleExteriorOrder D x
      let r := ROrder data x
      let t := tauOrder data x
      0≤ a ∧ 0≤ H ∧ 0≤ m ∧ 0≤ a+2*r ∧ m≤2*(a+2*r) ∧ 5*m≤ a+H+8*t ∧
        exteriorRootClass c a H r t m := by
    obtain ⟨liftY,_,order⟩ := native_beta_exterior_orders data G.middle G.qNonzero
      G.pSquare G.qSquare G.rSquare x (outside x hx)
    let m := -ord x (extend emb (planeValue S)+algebraMap L[X] (FractionRing L[X]) liftY)
    have γ := order.determinant_order
    have H := order.wronskian_order
    have y := order.source_unit_at_denominator_root (positive x hx)
    rw [y] at H
    have p := order.plane_pole
    have mc := order.middle_wronskian_contact
    have basic : let a := leadingOrder D x; let h := middleExteriorOrder D x; let ρ := ROrder data x
      0≤ a ∧ 0≤ h ∧ 0≤ m ∧ 0≤ a+2*ρ ∧ m≤2*(a+2*ρ) ∧ 5*m≤ a+h+8*tauOrder data x := by
      dsimp only
      refine ⟨order.leading_nonnegative,order.middle_nonnegative,order.pole_nonnegative,?_,?_,?_⟩
      · simp only [leadingOrder,ROrder]
        rw [← γ]
        exact order.determinant_regular
      · simp only [leadingOrder,ROrder]
        rw [← γ]
        exact p
      · have lin : 2*(((q.map emb).rootMultiplicity x : ℤ)) =
          leadingOrder D x+middleExteriorOrder D x+8*tauOrder data x := by
          simpa [leadingOrder,middleExteriorOrder,tauOrder] using H
        rw [← lin]
        exact mc
    rcases basic with ⟨a,h,p,g,b,c⟩
    have alternatives := order.minimum_alternative
    rw [y] at alternatives
    rcases alternatives with first | second | third
    · refine ⟨0,m,a,h,p,g,b,c,?_⟩
      change 2*tauOrder data x≤ m+ROrder data x
      change 2*tauOrder data x-ROrder data x≤ m at first
      omega
    · refine ⟨1,m,a,h,p,g,b,c,?_⟩
      change 8*tauOrder data x+middleExteriorOrder D x≤2*m+4*ROrder data x+leadingOrder D x
      change 8*tauOrder data x+middleExteriorOrder D x-leadingOrder D x-0-4*ROrder data x≤2*m at second
      omega
    · refine ⟨2,m,a,h,p,g,b,c,?_⟩
      change 8*tauOrder data x≤4*ROrder data x+leadingOrder D x
      change 8*tauOrder data x≤ leadingOrder D x+0+4*ROrder data x at third
      omega
  let assign (x : L) : Fin 3 × ℤ :=
    if hx : x∈sites then
      ⟨Classical.choose (choose x hx),Classical.choose (Classical.choose_spec (choose x hx))⟩
    else (0,0)
  refine ⟨fun x => (assign x).1,fun x => (assign x).2,positive,?_⟩
  intro x hx
  dsimp only [assign]
  rw [dite_eq_left hx]
  exact Classical.choose_spec (Classical.choose_spec (choose x hx))

structure ExteriorRootTotals where
  tau : ℤ
  count : ℤ
  leading : ℤ
  middle : ℤ
  planePole : ℤ
  ROrder : ℤ

def ExteriorRootAssignment.group {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {sites : Finset L}
    (A : ExteriorRootAssignment data sites) (c : Fin 3) : Finset L := sites.filter fun x => A.tag x=c

noncomputable def ExteriorRootAssignment.totals
    {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {sites : Finset L} (A : ExteriorRootAssignment data sites)
    (c : Fin 3) : ExteriorRootTotals :=
  let g := A.group c
  ⟨∑ x∈g,tauOrder data x,g.card,∑ x∈g,leadingOrder D x,∑ x∈g,middleExteriorOrder D x,
    ∑ x∈g,A.m x,∑ x∈g,ROrder data x⟩

/-- The fifteen j0 exterior root inequalities follow by summing actual local
orders in the three unforced exterior classes. -/
theorem ExteriorRootAssignment.satisfies
    {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {sites : Finset L} (A : ExteriorRootAssignment data sites) (c : Fin 3) :
    let t := A.totals c
    t.count≤ t.tau ∧ 0≤ t.leading+2*t.ROrder ∧ t.planePole≤2*t.leading+4*t.ROrder ∧
      5*t.planePole≤ t.leading+t.middle+8*t.tau ∧
      exteriorRootClass c t.leading t.middle t.ROrder t.tau t.planePole := by
  dsimp only [ExteriorRootAssignment.totals]
  have h (x : L) (hx : x∈A.group c) := A.shape x (Finset.mem_filter.mp hx).1
  have n (x : L) (hx : x∈A.group c) : (1:ℤ)≤ tauOrder data x := by
    have g := A.positive x (Finset.mem_filter.mp hx).1
    omega
  have g (x : L) (hx : x∈A.group c) :
      exteriorRootClass c (leadingOrder D x) (middleExteriorOrder D x)
        (ROrder data x) (tauOrder data x) (A.m x) := by
    have e := (Finset.mem_filter.mp hx).2
    simpa only [e] using (h x hx).2.2.2.2.2.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa using Finset.sum_le_sum n
  · have e := Finset.sum_nonneg fun x hx => (h x hx).2.2.2.1
    simpa [Finset.sum_add_distrib,Finset.mul_sum] using e
  · have p (x : L) (hx : x∈A.group c) : A.m x≤2*leadingOrder D x+4*ROrder data x := by
      have e := (h x hx).2.2.2.2.1
      linarith only [e]
    simpa [Finset.sum_add_distrib,Finset.mul_sum] using Finset.sum_le_sum p
  · have e := Finset.sum_le_sum fun x hx => (h x hx).2.2.2.2.2.1
    simpa [Finset.sum_add_distrib,Finset.mul_sum] using e
  · fin_cases c <;> simp only [exteriorRootClass] at g ⊢ <;>
      simpa [Finset.sum_add_distrib,Finset.mul_sum] using Finset.sum_le_sum g


end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
end UnitOfBetaKernelExteriorRoots

-- Source unit NativePlaceBetaLevelZeroBudget6407.lean
section UnitOfNativePlaceBetaLevelZeroBudget6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6407Table4Common B6407Table4Common.KerD45Data
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical

set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 2200000

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)

noncomputable def betaLevelZeroPlaceAllowance (D : KerD45Data) (x : L) : ℤ :=
  if h : ∃ i : I, jK (BinaryIRSProfile.domain i)=x then betaLevelZeroNodeAllowance (D.k (Classical.choose h))
  else 0

/-- Native level-zero derivative budget summed over the actual geometric
roots of the reduced numerator. -/
theorem native_beta_level_zero_gamma_budget {D : KerD45Data} {S : KerD45Syzygy D}
    {p q r : K[X]} (data : NativeFlatBetaData S p q r) (bn : D.gj 1≠0) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative) (q2 : q^2=(D.gj 2*D.gj 1).derivative)
    (r2 : r^2=(D.gj 1*D.gj 0).derivative) (small : ∀ i, D.k i≤4)
    (diff : (data.d*data.e).derivative≠0) :
    let roots := (data.d.map jK).roots.toFinset
    2*(data.d.natDegree : ℤ) - (∑ x∈roots, ord x (extend jK data.rootK)) -
      (∑ x∈roots, betaLevelZeroPlaceAllowance D x) ≤
        8*(data.e.natDegree : ℤ)+((data.source.natDegree-8*data.e.natDegree)/2 : ℕ) := by
  dsimp only
  let d := data.d.map jK
  let e := data.e.map jK
  let roots := d.roots.toFinset
  have nz (P : K[X]) (Pn : P≠0) : P.map jK≠0 := (Polynomial.map_ne_zero_iff (jK).injective).mpr Pn
  have dn : d≠0 := nz _ data.d_ne
  have en : e≠0 := nz _ data.e_ne
  have dp : (d*e).derivative≠0 := by
    unfold d e
    rw [←Polynomial.map_mul,derivative_map]
    exact nz _ diff
  have rootBudget := beta_level_zero_excess_root_budget d e dn en dp
  have deg_d : d.natDegree=data.d.natDegree := natDegree_map_eq_of_injective (jK).injective _
  have deg_de : (d*e).derivative.natDegree=(data.d*data.e).derivative.natDegree := by
    unfold d e
    rw [←Polynomial.map_mul,derivative_map,natDegree_map_eq_of_injective (jK).injective]
  rw [deg_d,deg_de] at rootBudget
  have degree := native_beta_level_zero_derivative_cap data.d data.e data.source data.e_ne data.source_form
  have item (x : L) (hx : x∈roots) :
      2*(d.rootMultiplicity x : ℤ)-ord x (extend jK data.rootK)-betaLevelZeroPlaceAllowance D x≤
        4*((d.rootMultiplicity x : ℤ)-1) := by
    have root := (mem_roots dn).mp (Multiset.mem_toFinset.mp hx)
    have positive := (rootMultiplicity_pos dn).mpr root
    unfold betaLevelZeroPlaceAllowance
    split_ifs with node
    · let i := Classical.choose node
      have hx : jK (BinaryIRSProfile.domain i)=x := Classical.choose_spec node
      have eqOrd : ord x (extend jK data.rootK)=ord (BinaryIRSProfile.domain i) data.rootK := by
        rw [←hx,ord_extend jK _ _ data.rootK_ne]
      have eqTau : d.rootMultiplicity x=data.d.rootMultiplicity (BinaryIRSProfile.domain i) := by
        unfold d
        rw [←hx,←eq_rootMultiplicity_map (jK).injective]
      rw [eqOrd,eqTau]
      rw [eqTau] at positive
      obtain ⟨liftY,flat,jets,non,row⟩ := native_beta_node_orders data i (small i) bn qn p2 q2 r2
      exact row.level_zero_root_charge (by exact_mod_cast positive)
    · have ext (i : I) : jK (BinaryIRSProfile.domain i)≠x := fun h => node ⟨i,h⟩
      obtain ⟨liftY,flat,row⟩ := native_beta_exterior_orders data bn qn p2 q2 r2 x ext
      have e := row.level_zero_root_charge (by exact_mod_cast positive)
      simpa only [sub_zero] using e
  have s := Finset.sum_le_sum item
  have exactDegree := sum_multiplicities_eq_degree d roots Finset.Subset.rfl
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum,←Nat.cast_sum,exactDegree,deg_d,
    Finset.sum_const,nsmul_eq_mul,mul_one] at s
  change data.d.natDegree≤ roots.card+(data.d*data.e).derivative.natDegree at rootBudget
  have lower := data.degree_source
  change 2*(data.d.natDegree : ℤ)-(∑ x∈roots,ord x (extend jK data.rootK))-
    (∑ x∈roots,betaLevelZeroPlaceAllowance D x)≤_
  omega



end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfNativePlaceBetaLevelZeroBudget6407

-- Source unit BetaKernelJ0BigPoles.lean
section UnitOfBetaKernelJ0BigPoles
set_option Elab.async false

-- merged module BetaKernelJ0PlaceSets
section Merged_BetaKernelJ0PlaceSets
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

open Polynomial B6401Params B6407Table4Common B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option maxRecDepth 6200
set_option maxHeartbeats 3200000

local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "j" => algebraMap Fld L

variable {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}

noncomputable def nodeRoots (data : NativeFlatBetaData S p q r) : Finset I :=
  Finset.univ.filter fun i => 0< nodeTau data i

noncomputable def betaRoots (data : NativeFlatBetaData S p q r) : Finset L :=
  (data.d.map j).roots.toFinset

noncomputable def exteriorRoots (data : NativeFlatBetaData S p q r) : Finset L :=
  betaRoots data \ Finset.univ.map nativeDomainEmbedding



noncomputable def offRootZeros (data : NativeFlatBetaData S p q r) : Finset L :=
  (ratModel (extend j data.R)).num.roots.toFinset \ betaRoots data

theorem mem_betaRoots (data : NativeFlatBetaData S p q r) (x : L) :
    x∈betaRoots data ↔ 0< tauOrder data x := by
  have ne := (Polynomial.map_ne_zero_iff (j).injective).mpr data.d_ne
  unfold betaRoots tauOrder
  rw [Multiset.mem_toFinset,mem_roots ne,←rootMultiplicity_pos ne]
  exact_mod_cast (Iff.rfl : (0 < (data.d.map j).rootMultiplicity x) ↔ _)

theorem node_tau_mapped (data : NativeFlatBetaData S p q r) (i : I) :
    tauOrder data (nativeDomainEmbedding i)=nodeTau data i := by
  unfold tauOrder nodeTau
  rw [show nativeDomainEmbedding i=j (BinaryIRSProfile.domain i) from rfl]
  rw [←eq_rootMultiplicity_map (j).injective]

theorem node_rOrder_mapped (data : NativeFlatBetaData S p q r) (i : I) :
    ROrder data (nativeDomainEmbedding i)=nodeROrder data i := by
  exact ord_extend j _ _ data.R_ne

theorem betaRoots_partition (data : NativeFlatBetaData S p q r) :
    betaRoots data=exteriorRoots data ∪ (nodeRoots data).map nativeDomainEmbedding := by
  ext x
  simp only [exteriorRoots,Finset.mem_union,Finset.mem_sdiff,Finset.mem_map]
  constructor
  · intro root
    by_cases orig : ∃ i : I, i∈Finset.univ ∧ nativeDomainEmbedding i=x
    · obtain ⟨i,_,rfl⟩ := orig
      refine Or.inr ⟨i,?_,rfl⟩
      have ht := (mem_betaRoots data _).mp root
      rw [node_tau_mapped] at ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩
    · exact Or.inl ⟨root,orig⟩
  · rintro (h | ⟨i,hi,rfl⟩)
    · exact h.1
    · apply (mem_betaRoots data _).mpr
      rw [node_tau_mapped]
      exact (Finset.mem_filter.mp hi).2

theorem exteriorRoots_outside (data : NativeFlatBetaData S p q r) (x : L)
    (hx : x∈exteriorRoots data) : Outside x := by
  intro i eq
  exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,eq⟩)







end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelJ0PlaceSets

-- merged module BetaKernelJ0BigPoles
section Merged_BetaKernelJ0BigPoles
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

open Polynomial B6407NativePlace B6407Table4Common
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option maxRecDepth 6200
set_option maxHeartbeats 2600000

local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "j" => algebraMap Fld L

variable {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}

structure BigPoleTotals where
  count : ℤ
  leading : ℤ
  middle : ℤ
  pole : ℤ









end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelJ0BigPoles
end UnitOfBetaKernelJ0BigPoles

-- Source unit BetaKernelJ0DivisorBudgets.lean
section UnitOfBetaKernelJ0DivisorBudgets
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

open Polynomial B6401Params B6407Table4Common B6407NativePlace B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option maxRecDepth 6500
set_option maxHeartbeats 3300000

local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "j" => algebraMap Fld L
local notation "J" => algebraMap L[X] (FractionRing L[X])

variable {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}

noncomputable def betaFirstDegree (data : NativeFlatBetaData S p q r) : ℤ :=
  spatialDegree (rationalOdd (nativeBetaCoefficient D)/(planeMap data.e)^4)

noncomputable def middleOrder (D : KerD45Data) (x : L) : ℤ :=
  ord x (J ((D.gj 1).map j)/J (Ndom.map j))

noncomputable def sourceOrder (data : NativeFlatBetaData S p q r) (x : L) : ℤ :=
  (data.source.map j).rootMultiplicity x

theorem tau_exact_degree (data : NativeFlatBetaData S p q r) :
    ∑ x∈betaRoots data,tauOrder data x = (data.d.natDegree:ℤ) := by
  have h := (native_beta_source_root_partition data).2.2.2
  simp only [tauOrder,←Nat.cast_sum,betaRoots,h]

/-- The source and middle contributions at numerator roots are bounded by
the signed degree of the rational first coefficient. -/
theorem beta_level_zero_first_budget (data : NativeFlatBetaData S p q r)
    (G : PlaceInputs D p q r) (cap : ∀ i,D.k i≤4) :
    (∑ x∈betaRoots data,(leadingOrder D x+middleOrder D x-sourceOrder data x))≤2*betaFirstDegree data := by
  have eq (x : L) : 2*(((q.map j).rootMultiplicity x):ℤ)=
      leadingOrder D x+middleOrder D x-sourceOrder data x+8*tauOrder data x := by
    rcases native_beta_geometric_rows data G.middle G.qNonzero G.pSquare G.qSquare G.rSquare cap x with
      ⟨i,hi,m,mnon,row,shape⟩ | ⟨out,m,row,poles⟩
    · exact row.wronskian_order
    · exact row.wronskian_order
  have sum := Finset.sum_congr (rfl : betaRoots data=betaRoots data) (fun x _ => eq x)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,tau_exact_degree] at sum
  have deg := sum_multiplicities_le_degree (q.map j) (betaRoots data)
  rw [natDegree_map_eq_of_injective (j).injective] at deg
  have bound : (∑ x∈betaRoots data, (((q.map j).rootMultiplicity x):ℤ))≤ q.natDegree := by exact_mod_cast deg
  have wr : (q.natDegree:ℤ)=1048576+betaFirstDegree data+4*data.e.natDegree := data.degree_wronskian
  have hd : (data.d.natDegree:ℤ)=262144+data.e.natDegree := by exact_mod_cast data.degree_d
  linarith only [sum,bound,wr,hd]

/-- The derivative bound rephrased as the exact rational row of the j0
certificate, with the count allowance summed only over numerator roots. -/
theorem beta_level_zero_theta_budget (data : NativeFlatBetaData S p q r)
    (G : PlaceInputs D p q r) (cap : ∀ i,D.k i≤4) (diff : (data.d*data.e).derivative≠0) :
    2*(data.d.natDegree:ℚ) ≤
      8*(data.e.natDegree:ℚ)+((data.source.natDegree:ℚ)-8*data.e.natDegree)/2+
        (∑ x∈betaRoots data,(ord x (extend j data.rootK):ℚ))+
        (∑ x∈betaRoots data,(betaLevelZeroPlaceAllowance D x:ℚ)) := by
  let H : ℕ := data.source.natDegree-8*data.e.natDegree
  have lower : 8*data.e.natDegree≤ data.source.natDegree := by have e := data.degree_source; omega
  have hb : 2*(data.d.natDegree:ℤ) - (∑ x∈betaRoots data,ord x (extend j data.rootK)) -
      (∑ x∈betaRoots data,betaLevelZeroPlaceAllowance D x)≤8*(data.e.natDegree:ℤ)+(H/2:ℕ) :=
    native_beta_level_zero_gamma_budget data G.middle G.qNonzero G.pSquare G.qSquare G.rSquare cap diff
  have hq : 2*(data.d.natDegree:ℚ) - (∑ x∈betaRoots data,(ord x (extend j data.rootK):ℚ)) -
      (∑ x∈betaRoots data,(betaLevelZeroPlaceAllowance D x:ℚ))≤8*(data.e.natDegree:ℚ)+(H/2:ℕ) := by
    have e := (Int.cast_le (R := ℚ)).2 hb
    push_cast at e
    exact e
  have frac : (H/2:ℕ) ≤ (H:ℚ)/2 := by
    apply (le_div_iff₀ (by norm_num : (0:ℚ)<2)).2
    exact_mod_cast Nat.div_mul_le_self H 2
  have eq : (H:ℚ)=(data.source.natDegree:ℚ)-8*data.e.natDegree := by
    dsimp only [H]
    push_cast [Nat.cast_sub lower]
    rfl
  linarith only [hq,frac,eq]


end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
end UnitOfBetaKernelJ0DivisorBudgets

-- Source unit BetaKernelJ0RootLedger.lean
section UnitOfBetaKernelJ0RootLedger
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

open Polynomial B6401Params B6407Table4Common B6407NativePlace B6407TerminalResultant
open B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option maxRecDepth 6500
set_option maxHeartbeats 3300000

local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => algebraMap Fld L
local notation "J" => algebraMap L[X] (FractionRing L[X])

theorem sum_palette {T : Type*} {s : Finset T} {n : ℕ}
    (tag : T → Fin n) (f : Fin n → T → ℤ) :
    (∑ k, ∑ x∈s.filter (fun x => tag x=k), f k x) = ∑ x∈s, f (tag x) x := by
  classical
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp [eq_comm]

variable {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}

theorem NodeRootAssignment.sum_groups {data : NativeFlatBetaData S p q r} {s : Finset I}
    (a : NodeRootAssignment data s) (f : Fin 3 → Fin 7 → I → ℤ) :
    (∑ k, ∑ c, ∑ i∈a.group k c, f k c i)=∑ i∈s, f (nodeKindIndex (D.k i)) (a.tag i) i := by
  have inner (k : Fin 3) : (∑ c, ∑ i∈a.group k c, f k c i)=
      ∑ i∈s.filter (fun i => nodeKindIndex (D.k i)=k), f k (a.tag i) i := by
    simp only [NodeRootAssignment.group,Finset.filter_filter]
    simpa only [Finset.filter_filter] using
      (sum_palette (s:=s.filter fun i => nodeKindIndex (D.k i)=k) a.tag (f k))
  simp only [inner]
  exact sum_palette (fun i => nodeKindIndex (D.k i)) (fun k i => f k (a.tag i) i)

theorem ExteriorRootAssignment.sum_groups {data : NativeFlatBetaData S p q r} {s : Finset L}
    (a : ExteriorRootAssignment data s) (f : Fin 3 → L → ℤ) :
    (∑ k, ∑ x∈a.group k, f k x)=∑ x∈s, f (a.tag x) x :=
  sum_palette a.tag f

theorem sum_beta_roots_split (data : NativeFlatBetaData S p q r) (f : L → ℤ) :
    (∑ x∈betaRoots data,f x) =
      (∑ x∈exteriorRoots data,f x)+(∑ i∈nodeRoots data,f (nativeDomainEmbedding i)) := by
  have disj : Disjoint (exteriorRoots data) ((nodeRoots data).map nativeDomainEmbedding) := by
    apply Finset.disjoint_left.mpr
    intro x hx h
    obtain ⟨i,_,ei⟩ := Finset.mem_map.mp h
    exact exteriorRoots_outside data x hx i ei
  rw [betaRoots_partition,Finset.sum_union disj,Finset.sum_map]

theorem node_leading_mapped (D : KerD45Data) (i : I) :
    leadingOrder D (nativeDomainEmbedding i)=nodeLeading D i := by
  unfold leadingOrder nodeLeading
  change (((D.gj 2).map jK).rootMultiplicity (jK (BinaryIRSProfile.domain i)):ℤ)=_
  rw [←eq_rootMultiplicity_map (jK).injective]

theorem node_middle_mapped (D : KerD45Data) (bn : D.gj 1≠0) (i : I) :
    middleOrder D (nativeDomainEmbedding i)=nodeMiddle D i := by
  have Mn : Ndom≠0 := fun z => by have e := locator_degree; rw [z,natDegree_zero] at e; omega
  have mapNe (t : Fld[X]) (tn : t≠0) : planeMap t≠0 := by
    intro z
    exact tn ((IsFractionRing.injective Fld[X] (FractionRing Fld[X])) (by simpa using z))
  have h := div_ne_zero (mapNe _ bn) (mapNe _ Mn)
  unfold middleOrder nodeMiddle
  change ord (jK (BinaryIRSProfile.domain i)) (J ((D.gj 1).map jK)/J (Ndom.map jK))=_
  rw [←extend_algebraMap jK (D.gj 1),←extend_algebraMap jK Ndom,←map_div₀]
  exact ord_extend jK _ _ h

theorem exterior_middle_eq (D : KerD45Data) (bn : D.gj 1≠0) (x : L) (out : Outside x) :
    middleOrder D x=middleExteriorOrder D x := by
  have unit := map_locator_at x out
  have mn : Ndom.map jK≠0 := fun z => unit (by rw [z,eval_zero])
  have bn' := (Polynomial.map_ne_zero_iff (jK).injective).mpr bn
  unfold middleOrder middleExteriorOrder
  rw [ord_fraction _ bn' mn,rootMultiplicity_eq_zero unit,Nat.cast_zero,sub_zero]

theorem original_root_source_order (data : NativeFlatBetaData S p q r)
    (G : PlaceInputs D p q r) (cap : ∀ i,D.k i≤4) (i : I) (hi : i∈nodeRoots data) :
    sourceOrder data (nativeDomainEmbedding i)=1 := by
  obtain ⟨_,_,_,_,row⟩ := native_beta_node_orders data i (cap i) G.middle G.qNonzero
    G.pSquare G.qSquare G.rSquare
  have pos := (Finset.mem_filter.mp hi).2
  unfold sourceOrder
  change ((data.source.map jK).rootMultiplicity (jK (BinaryIRSProfile.domain i)):ℤ)=1
  rw [←eq_rootMultiplicity_map (jK).injective]
  have h := row.source_order
  change 0<(data.d.rootMultiplicity (BinaryIRSProfile.domain i):ℤ) at pos
  rw [if_pos pos] at h
  exact h

theorem exterior_root_source_order (data : NativeFlatBetaData S p q r)
    (G : PlaceInputs D p q r) (x : L) (hx : x∈exteriorRoots data) : sourceOrder data x=0 := by
  obtain ⟨_,_,row⟩ := native_beta_exterior_orders data G.middle G.qNonzero
    G.pSquare G.qSquare G.rSquare x (exteriorRoots_outside data x hx)
  exact row.source_unit_at_denominator_root ((mem_betaRoots data x).mp (Finset.mem_sdiff.mp hx).1)

theorem root_determinant_order (data : NativeFlatBetaData S p q r)
    (G : PlaceInputs D p q r) (cap : ∀ i,D.k i≤4) (x : L) :
    ord x (extend jK data.rootK)=leadingOrder D x+2*ROrder data x := by
  rcases native_beta_geometric_rows data G.middle G.qNonzero G.pSquare G.qSquare G.rSquare cap x with
    ⟨i,hi,m,hm,row,shape⟩ | ⟨out,m,row,poles⟩
  · exact row.determinant_order
  · exact row.determinant_order

theorem level_zero_allowance_outside (D : KerD45Data) (x : L) (out : Outside x) :
    betaLevelZeroPlaceAllowance D x=0 := by
  unfold betaLevelZeroPlaceAllowance
  rw [dif_neg (fun ⟨i,h⟩ => out i h)]

theorem level_zero_allowance_node (D : KerD45Data) (i : I) :
    betaLevelZeroPlaceAllowance D (nativeDomainEmbedding i)=betaLevelZeroNodeAllowance (D.k i) := by
  unfold betaLevelZeroPlaceAllowance
  have e : ∃ k : I,jK (BinaryIRSProfile.domain k)=nativeDomainEmbedding i := ⟨i,rfl⟩
  rw [dif_pos e]
  have ei : Classical.choose e=i := nativeDomainEmbedding.injective (Classical.choose_spec e)
  rw [ei]

theorem node_allowance_kind (k : ℕ) :
    betaLevelZeroNodeAllowance k=(nodeKindIndex k : ℕ)+1 := by
  unfold betaLevelZeroNodeAllowance nodeKindIndex
  split_ifs <;> decide

/-- The complete numerator multiplicity and signed R-order are unchanged
when passing from native places to the exterior and original groups. -/
theorem root_totals_exact (data : NativeFlatBetaData S p q r)
    (ext : ExteriorRootAssignment data (exteriorRoots data))
    (node : NodeRootAssignment data (nodeRoots data)) :
    (∑ j, (ext.totals j).tau)+(∑ k,∑ c,(node.totals k c).tau)=data.d.natDegree ∧
    (∑ j, (ext.totals j).ROrder)+(∑ k,∑ c,(node.totals k c).ROrder)=
      ∑ x∈betaRoots data,ROrder data x := by
  constructor
  · simp only [ExteriorRootAssignment.totals,NodeRootAssignment.totals]
    rw [ext.sum_groups (fun _ => tauOrder data),node.sum_groups (fun _ _ => nodeTau data)]
    rw [←tau_exact_degree data,sum_beta_roots_split]
    simp only [node_tau_mapped]
  · simp only [ExteriorRootAssignment.totals,NodeRootAssignment.totals]
    rw [ext.sum_groups (fun _ => ROrder data),node.sum_groups (fun _ _ => nodeROrder data),
      sum_beta_roots_split]
    simp only [node_rOrder_mapped]

theorem root_phi_sums (data : NativeFlatBetaData S p q r) (G : PlaceInputs D p q r)
    (cap : ∀ i,D.k i≤4)
    (ext : ExteriorRootAssignment data (exteriorRoots data))
    (node : NodeRootAssignment data (nodeRoots data)) :
    (∑ j, ((ext.totals j).leading+(ext.totals j).middle))+
      (∑ k,∑ c,((node.totals k c).leading+(node.totals k c).middle-
        (nodeShift k+1)*(node.totals k c).count)) ≤ 2*betaFirstDegree data := by
  have exactExt (x : L) (hx : x∈exteriorRoots data) :
      leadingOrder D x+middleOrder D x-sourceOrder data x=leadingOrder D x+middleExteriorOrder D x := by
    rw [exterior_middle_eq D G.middle x (exteriorRoots_outside data x hx),
      exterior_root_source_order data G x hx,sub_zero]
  have exactNode (i : I) (hi : i∈nodeRoots data) :
      leadingOrder D (nativeDomainEmbedding i)+middleOrder D (nativeDomainEmbedding i)-
      sourceOrder data (nativeDomainEmbedding i)=nodeLeading D i+nodeMiddle D i-1 := by
    rw [node_leading_mapped,node_middle_mapped D G.middle,
      original_root_source_order data G cap i hi]
  have extTerm (b : Fin 3) : (ext.totals b).leading+(ext.totals b).middle =
      ∑ x∈ext.group b,(leadingOrder D x+middleExteriorOrder D x) := by
    simp only [ExteriorRootAssignment.totals,Finset.sum_add_distrib]
  have nodeTerm (k : Fin 3) (c : Fin 7) : (node.totals k c).leading+(node.totals k c).middle-
      (nodeShift k+1)*(node.totals k c).count =
      ∑ i∈node.group k c,(nodeLeading D i+nodeMiddle D i-1) := by
    simp only [NodeRootAssignment.totals,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      Finset.sum_const,nsmul_eq_mul]
    ring
  simp only [extTerm,nodeTerm]
  rw [ext.sum_groups (fun _ x => leadingOrder D x+middleExteriorOrder D x),
    node.sum_groups (fun _ _ i => nodeLeading D i+nodeMiddle D i-1)]
  have h := beta_level_zero_first_budget data G cap
  rw [sum_beta_roots_split] at h
  rw [Finset.sum_congr rfl exactExt,Finset.sum_congr rfl exactNode] at h
  exact h

theorem root_theta_sums (data : NativeFlatBetaData S p q r) (G : PlaceInputs D p q r)
    (cap : ∀ i,D.k i≤4) (diff : (data.d*data.e).derivative≠0)
    (ext : ExteriorRootAssignment data (exteriorRoots data))
    (node : NodeRootAssignment data (nodeRoots data)) :
    2*(data.d.natDegree:ℚ) ≤ 8*(data.e.natDegree:ℚ)+
      ((data.source.natDegree:ℚ)-8*data.e.natDegree)/2+
      ((∑ j,((ext.totals j).leading+2*(ext.totals j).ROrder)):ℤ)+
      ((∑ k,∑ c,((node.totals k c).leading+2*(node.totals k c).ROrder+
        ((k.val:ℤ)+1)*(node.totals k c).count)):ℤ) := by
  have extTerm (b : Fin 3) : (ext.totals b).leading+2*(ext.totals b).ROrder =
      ∑ x∈ext.group b,(leadingOrder D x+2*ROrder data x) := by
    simp only [ExteriorRootAssignment.totals,Finset.sum_add_distrib,Finset.mul_sum]
  have nodeTerm (k : Fin 3) (c : Fin 7) :
      (node.totals k c).leading+2*(node.totals k c).ROrder+
      ((k.val:ℤ)+1)*(node.totals k c).count =
      ∑ i∈node.group k c,(nodeLeading D i+2*nodeROrder data i+((k.val:ℤ)+1)) := by
    simp only [NodeRootAssignment.totals,Finset.sum_add_distrib,Finset.mul_sum,
      Finset.sum_const,nsmul_eq_mul]
    ring
  have ex : (∑ x∈betaRoots data,
       (ord x (extend jK data.rootK)+betaLevelZeroPlaceAllowance D x)) =
       (∑ b,((ext.totals b).leading+2*(ext.totals b).ROrder))+
       (∑ k,∑ c,((node.totals k c).leading+2*(node.totals k c).ROrder+
         ((k.val:ℤ)+1)*(node.totals k c).count)) := by
    simp only [extTerm,nodeTerm]
    rw [ext.sum_groups (fun _ x => leadingOrder D x+2*ROrder data x),
      node.sum_groups (fun k _ i => nodeLeading D i+2*nodeROrder data i+((k.val:ℤ)+1)),
      sum_beta_roots_split]
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro x hx
      rw [root_determinant_order data G cap,level_zero_allowance_outside D x (exteriorRoots_outside data x hx),add_zero]
    · apply Finset.sum_congr rfl
      intro i _
      rw [root_determinant_order data G cap, node_leading_mapped,node_rOrder_mapped,
        level_zero_allowance_node,node_allowance_kind]
  have h := beta_level_zero_theta_budget data G cap diff
  rw [Finset.sum_add_distrib] at ex
  have eq := congrArg (fun z : ℤ => (z:ℚ)) ex
  push_cast at eq ⊢
  linarith only [h,eq]


end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
end UnitOfBetaKernelJ0RootLedger

-- Source unit NativePlaceBetaTowerDegrees6407.lean
section UnitOfNativePlaceBetaTowerDegrees6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6407Table4Common B6407Table4K B6407Table4Common.KerD45Syzygy
open B6407ZeroP0TowerDegrees B6407ExteriorNative B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxRecDepth 5400
set_option maxHeartbeats 1900000

local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field

/-- Both native Table 4B degree links, allowing a rational determinant
root with poles. The signed degree on the right side is the same degree
used in the beta exterior and node sums. -/
theorem native_beta_table4B_signed_degree_links {D : KerD45Data} {S : KerD45Syzygy D}
    {p q r : K[X]} (data : NativeFlatBetaData S p q r) (p0 : S.P0=0) (m21 : S.M21≠0) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative) (q2 : q^2=(D.gj 2*D.gj 1).derivative)
    (r2 : r^2=(D.gj 1*D.gj 0).derivative) :
    let tbl := mkKerD45KData S p0 m21
    q.natDegree+2*S.D2.natDegree=
      5*((S.p.comp (X^2)).natDegree/2)+tbl.K1.natDegree+tbl.Lam1.natDegree ∧
    spatialDegree data.rootK+2097152=
      ((S.p.comp (X^2)).natDegree/2:ℕ)+tbl.Lam1.natDegree+tbl.M0s.natDegree := by
  let tbl := mkKerD45KData S p0 m21
  refine ⟨natDegree_q tbl q qn q2,?_⟩
  have d := data.degree_rootK_Q2 p2 q2 r2
  have f := congrArg natDegree tbl.hQ2_fac
  rw [natDegree_pow,natDegree_mul tbl.hLam1_ne tbl.hM0s_ne] at f
  have δ := natDegree_comp_X_sq S.p
  change spatialDegree data.rootK+2097152=
    ((S.p.comp (X^2)).natDegree/2:ℕ)+tbl.Lam1.natDegree+tbl.M0s.natDegree
  omega


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfNativePlaceBetaTowerDegrees6407

-- Source unit NativePlaceBetaExactLevel6407.lean
section UnitOfNativePlaceBetaExactLevel6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 5400
set_option maxHeartbeats 1900000

local notation "K" => BinaryIRSProfile.Field

/-- Maximal Frobenius level of the actual reduced beta ratio, together with
its sharper derivative-degree and geometric excess-root budgets. -/
theorem native_beta_exact_level_data {D : KerD45Data} {S : KerD45Syzygy D}
    {p q r : K[X]} (data : NativeFlatBetaData S p q r) :
    let f := algebraMap K (AlgebraicClosure K)
    ∃ j : ℕ, ∃ d₀ e₀ : K[X], j≤18 ∧ d₀≠0 ∧ e₀≠0 ∧ IsCoprime d₀ e₀ ∧
      data.d=d₀^(2^j) ∧ data.e=e₀^(2^j) ∧ (d₀*e₀).derivative≠0 ∧
      (d₀*e₀).derivative.natDegree≤ e₀.natDegree+data.source.natDegree/(2^(j+3)) ∧
      d₀.natDegree≤(data.d.map f).roots.toFinset.card+(d₀*e₀).derivative.natDegree ∧
      ∀ x : AlgebraicClosure K, ((data.d.map f).rootMultiplicity x)=2^j*((d₀.map f).rootMultiplicity x) := by
  dsimp only
  let Level (j : ℕ) : Prop := ∃ d e : K[X], data.d=d^(2^j) ∧ data.e=e^(2^j)
  have hasLevel : Level 0 := ⟨data.d,data.e,by simp⟩
  have bound (j : ℕ) (h : Level j) : j≤18 := by
    obtain ⟨d,e,df,ef⟩ := h
    have eq := data.degree_d
    rw [df,ef,natDegree_pow,natDegree_pow] at eq
    have e₁ : 2^j∣(2^j)*d.natDegree := dvd_mul_right _ _
    have e₂ : 2^j∣(2^j)*e.natDegree := dvd_mul_right _ _
    have out := Nat.dvd_sub e₁ e₂
    rw [show (2:ℕ)^j*d.natDegree-(2:ℕ)^j*e.natDegree=262144 by omega] at out
    have le : (2:ℕ)^j≤2^18 := Nat.le_of_dvd (by decide : 0<262144) out
    by_contra! late
    exact (not_le_of_gt (pow_lt_pow_right₀ (by decide : (1:ℕ)<2) late)) le
  let j := Nat.findGreatest Level 18
  have jh : j≤18 := Nat.findGreatest_le _
  obtain ⟨d₀,e₀,df,ef⟩ : Level j := Nat.findGreatest_spec (by decide : 0≤18) hasLevel
  have pos : 0<(2:ℕ)^j := by positivity
  have dn : d₀≠0 := fun z => data.d_ne (by rw [df,z,zero_pow (Nat.ne_of_gt pos)])
  have en : e₀≠0 := fun z => data.e_ne (by rw [ef,z,zero_pow (Nat.ne_of_gt pos)])
  have dD : d₀∣data.d := by rw [df]; simpa only [pow_one] using (pow_dvd_pow d₀ pos)
  have eD : e₀∣data.e := by rw [ef]; simpa only [pow_one] using (pow_dvd_pow e₀ pos)
  have cop := (data.coprime.of_isCoprime_of_dvd_left dD).of_isCoprime_of_dvd_right eD
  have diff : (d₀*e₀).derivative≠0 := by
    intro z
    obtain ⟨da,ea⟩ := (derivative_mul_zero_iff_coprime cop).mp z
    obtain ⟨d₁,dR⟩ := (derivative_eq_zero_iff_sq _).mp da
    obtain ⟨e₁,eR⟩ := (derivative_eq_zero_iff_sq _).mp ea
    have next : Level (j+1) := by
      refine ⟨d₁,e₁,?_,?_⟩
      · rw [df,dR,←pow_mul,pow_succ,Nat.mul_comm 2]
      · rw [ef,eR,←pow_mul,pow_succ,Nat.mul_comm 2]
    have impossible : j+1≤ j := Nat.le_findGreatest (bound _ next) next
    omega
  have source : data.source=Ndom*e₀^(2^(j+3))+d₀^(2^(j+3)) := by
    rw [data.source_form,df,ef,←pow_mul,←pow_mul,pow_add] <;> rfl
  obtain ⟨low,high,lo,hi,linear,split⟩ := native_locator_power_split (j+3) (by omega)
  have cap := beta_level_derivative_cap (j+3) Ndom low high d₀ e₀ data.source ⟨lo,hi⟩ en linear split source
  let f := algebraMap K (AlgebraicClosure K)
  have nz (p : K[X]) (pn : p≠0) : p.map f≠0 := (Polynomial.map_ne_zero_iff f.injective).mpr pn
  have mapDiff : ((d₀.map f)*(e₀.map f)).derivative=((d₀*e₀).derivative).map f := by
    rw [←Polynomial.map_mul,derivative_map]
  have roots : (d₀.map f).roots.toFinset=(data.d.map f).roots.toFinset := by
    ext x
    rw [Multiset.mem_toFinset,Multiset.mem_toFinset,mem_roots (nz _ dn),mem_roots (nz _ data.d_ne)]
    change (d₀.map f).eval x=0 ↔ (data.d.map f).eval x=0
    rw [df,Polynomial.map_pow,eval_pow]
    constructor
    · intro z
      rw [z,zero_pow (Nat.ne_of_gt pos)]
    · intro z
      by_contra h
      exact pow_ne_zero _ h z
  have budget := beta_level_zero_excess_root_budget (d₀.map f) (e₀.map f) (nz _ dn) (nz _ en)
    (by rw [mapDiff]; exact nz _ diff)
  rw [mapDiff,roots,natDegree_map_eq_of_injective f.injective,natDegree_map_eq_of_injective f.injective] at budget
  refine ⟨j,d₀,e₀,jh,dn,en,cop,df,ef,diff,cap,budget,?_⟩
  intro x
  change ((data.d.map f).rootMultiplicity x)=2^j*((d₀.map f).rootMultiplicity x)
  rw [df,Polynomial.map_pow]
  generalize 2^j=n
  induction n with
  | zero => rw [pow_zero,←map_one (C : AlgebraicClosure K→+*(AlgebraicClosure K)[X]),rootMultiplicity_C,zero_mul]
  | succ i ih =>
    rw [pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero i (nz _ dn)) (nz _ dn)),ih,Nat.succ_mul]


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfNativePlaceBetaExactLevel6407

-- Source unit BetaKernelNativeFrobenius.lean
section UnitOfBetaKernelNativeFrobenius
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

open Polynomial B6407NativePlace B6407Table4Common
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option maxRecDepth 6400
set_option maxHeartbeats 2700000

local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "jK" => algebraMap Fld L

variable {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}

/-- The actual maximal power level and its reduced numerator root budget. -/
structure NativeRootLevel (data : NativeFlatBetaData S p q r) where
  j : ℕ
  d0 : Fld[X]
  e0 : Fld[X]
  level_bound : j≤18
  d_nonzero : d0≠0
  e_nonzero : e0≠0
  reduced : IsCoprime d0 e0
  numerator : data.d=d0^(2^j)
  denominator : data.e=e0^(2^j)
  derivative_nonzero : (d0*e0).derivative≠0
  derivative_cap : (d0*e0).derivative.natDegree≤ e0.natDegree+data.source.natDegree/(2^(j+3))
  root_budget : d0.natDegree≤(betaRoots data).card+(d0*e0).derivative.natDegree
  multiplicity : ∀ x : L, (data.d.map jK).rootMultiplicity x=2^j*((d0.map jK).rootMultiplicity x)

theorem native_root_level_exists (data : NativeFlatBetaData S p q r) : Nonempty (NativeRootLevel data) := by
  obtain ⟨j,d0,e0,bound,dn,en,red,ds,es,df,cap,rc,rm⟩ := native_beta_exact_level_data data
  exact ⟨⟨j,d0,e0,bound,dn,en,red,ds,es,df,cap,rc,rm⟩⟩

namespace NativeRootLevel

variable {data : NativeFlatBetaData S p q r} (F : NativeRootLevel data)

def order : ℕ := 2^F.j

theorem order_pos : 0< F.order := by unfold order; positivity

/-- The last model handles every higher power through divisibility by 16. -/
def modeledOrder : ℕ := 2^min F.j 4

theorem modeled_order_pos : 0< F.modeledOrder := by unfold modeledOrder; positivity

theorem modeled_order_divides : F.modeledOrder ∣ F.order := by
  unfold modeledOrder order
  exact pow_dvd_pow 2 (Nat.min_le_left _ _)

theorem modeled_order_exact (small : F.j≤4) : F.modeledOrder=F.order := by
  unfold modeledOrder order
  rw [min_eq_left small]


theorem positive_of_flat (flat : (data.d*data.e).derivative=0) : 0< F.j := by
  by_contra! low
  have zero : F.j=0 := by omega
  have d := F.numerator
  have e := F.denominator
  rw [zero,pow_zero,pow_one] at d e
  exact F.derivative_nonzero (by rwa [←d,←e])

theorem root_order (x : L) :
    tauOrder data x=(F.order:ℤ)*((F.d0.map jK).rootMultiplicity x:ℤ) := by
  have e := F.multiplicity x
  unfold tauOrder order
  exact_mod_cast e

theorem order_divides (x : L) : (F.order:ℤ) ∣ tauOrder data x :=
  ⟨(F.d0.map jK).rootMultiplicity x,F.root_order x⟩

theorem modeled_root_divides (x : L) : (F.modeledOrder:ℤ) ∣ tauOrder data x := by
  have h : (F.modeledOrder:ℤ) ∣ (F.order:ℤ) := by exact_mod_cast F.modeled_order_divides
  exact h.trans (F.order_divides x)


theorem root_sum_excess :
    (∑ x∈betaRoots data,((tauOrder data x:ℚ)/(F.order:ℚ)-1))=
      (F.d0.natDegree:ℚ)-(betaRoots data).card := by
  have gd : (data.d.natDegree:ℤ)=(F.order:ℤ)*F.d0.natDegree := by
    have df := F.numerator
    rw [df,natDegree_pow]
    simp only [order, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have g := congrArg (fun n : ℤ=>(n:ℚ)) (tau_exact_degree data)
  have gdq := congrArg (fun n : ℤ=>(n:ℚ)) gd
  push_cast at g gdq
  have no : (F.order:ℚ)≠0 := by exact_mod_cast Nat.ne_of_gt F.order_pos
  rw [Finset.sum_sub_distrib,←Finset.sum_div,Finset.sum_const,nsmul_eq_mul,mul_one,g,gdq]
  field_simp

/-- The unforced derivative variable is a genuine excess-root sum. The
right side is valid for every exact power level, including fourth/eighth
root ledgers. -/
theorem derivative_excess_budget :
    (∑ x∈betaRoots data,((tauOrder data x:ℚ)/(F.order:ℚ)-1))≤
      (data.e.natDegree:ℚ)/(F.order:ℚ)+(data.source.natDegree:ℚ)/(8*(F.order:ℚ)) := by
  rw [F.root_sum_excess]
  have cap := F.derivative_cap
  have deg := F.root_budget
  have divQ : ((data.source.natDegree/(2^(F.j+3)):ℕ):ℚ)≤
      (data.source.natDegree:ℚ)/(8*(F.order:ℚ)) := by
    have hp : (0:ℚ)<(F.order:ℚ) := by exact_mod_cast F.order_pos
    have op : (0:ℚ)<8*(F.order:ℚ) := mul_pos (by norm_num) hp
    apply (le_div_iff₀ op).2
    have w := Nat.div_mul_le_self data.source.natDegree (2^(F.j+3))
    have f : (2^(F.j+3):ℕ)=8*F.order := by unfold order; rw [pow_add]; ring
    have fQ : ((2^(F.j+3):ℕ):ℚ)=8*(F.order:ℚ) := by exact_mod_cast f
    have wQ : ((data.source.natDegree/(2^(F.j+3)):ℕ):ℚ)*
        ((2^(F.j+3):ℕ):ℚ)≤ data.source.natDegree := by exact_mod_cast w
    simpa only [fQ] using wQ
  have eNat : data.e.natDegree=F.order*F.e0.natDegree := by
    rw [F.denominator,natDegree_pow,order]
  have eQ : (data.e.natDegree:ℚ)/(F.order:ℚ)=F.e0.natDegree := by
    rw [eNat,Nat.cast_mul]
    field_simp [show (F.order:ℚ)≠0 by exact_mod_cast Nat.ne_of_gt F.order_pos]
  have dQ : (F.d0.natDegree:ℚ)≤(betaRoots data).card+(F.d0*F.e0).derivative.natDegree := by exact_mod_cast deg
  have cQ : ((F.d0*F.e0).derivative.natDegree:ℚ)≤ F.e0.natDegree+
      ((data.source.natDegree/(2^(F.j+3)):ℕ):ℚ) := by exact_mod_cast cap
  linarith only [divQ,eQ,dQ,cQ]

end NativeRootLevel


end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
end UnitOfBetaKernelNativeFrobenius

-- Source unit BetaLogArithmetic41.lean
section UnitOfBetaLogArithmetic41
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430

open Polynomial B6401Params B6407Table4Common B6407Table4Common.KerD45Data B6407Table4K
open B6407NativePlace B6407TerminalResultant B6407ExteriorNative B6407ExteriorHasse
open B6407HighThreeProfile B6407ScaledShearPullback
open BetaKernel.NativeTypes
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 3200000

local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing Fld[X]
local notation "jK" => algebraMap Fld L

def betaNodeIndicator (k : ℕ) : ℤ :=
  if k = 0 then 13 else if k = 1 then 8 else if k = 3 then -10 else 0

def betaD (a ρ τ : ℤ) : ℤ := 8 * a + 20 * ρ - 8 * τ

def betaNodeL (k : ℕ) (a ρ τ : ℤ) : ℤ := betaD a ρ τ + betaNodeIndicator k

/-- Count a logarithmic derivative on positive numerator roots, with a separate
flat alternative that excludes the expensive exterior parity. -/
def jointIndicator41 (k : ℕ) : ℤ :=
  if k = 0 then 1900 else if k = 1 then 1076 else if k = 3 then -1088 else 0

theorem joint_node41 {k : ℕ} {a H ρ τ y θ γ m bonus : ℤ}
    (B : BetaNodeOrders k a H ρ τ y θ γ m) (hk : k ≤ 3) (hd : 8 ∣ τ)
    (hL : 0 ≤ betaNodeL k a ρ τ)
    (h0 : k = 0 → 1 ≤ betaNodeL k a ρ τ)
    (h3 : k = 3 → 6 ≤ betaNodeL k a ρ τ)
    (ho : τ = 0 → a % 2 = 1 → 1 ≤ betaNodeL k a ρ τ)
    (more : bonus=betaD a ρ τ+8*τ ∨ ∃ φ : ℤ, bonus=8*H+3*φ ∧ -((a+y+ρ)%2)≤φ ∧
       (y=1→ a≤5→0≤ρ→2*ρ≤τ→8≤τ→ m≤2*τ-ρ-1→4*τ-2*ρ-a-6≤4*φ)) :
    179*(a%2) ≤ 135*betaD a ρ τ + 135*y + bonus + jointIndicator41 k := by
  have ha := B.leading_nonnegative
  have ht := B.numerator_order
  have hy := B.source_order
  have hh := B.middle_lower
  have hhigh := B.middle_high
  have hp := B.off_numerator_pole
  have hwr := B.wronskian_order
  have hc := B.middle_wronskian_contact
  have hγ := B.determinant_order
  have pole := B.plane_pole
  have hmin : betaContactConstant k ≤ a+3+y+4*ρ-8*τ ∨
      a-4*m ≤ a+3+y+4*ρ-8*τ ∨ 1+H-2*m ≤ a+3+y+4*ρ-8*τ := by
    by_contra! h
    have := (B.unique_minimum_contact _ (Or.inr (Or.inr ⟨rfl,h.2.1,h.2.2⟩))).1
    omega
  clear B
  unfold betaNodeL at hL h0 h3 ho
  unfold betaD at hL h0 h3 ho more ⊢
  have low : 0 ≤ y := by split_ifs at hy <;> omega
  have cost : 8*a+20*ρ-8*τ+8*τ≤ bonus ∨ 8*H-3≤ bonus := by
    rcases more with eq|⟨φ,eq,lo,_⟩ <;> omega
  interval_cases k <;>
    norm_num [betaNodeIndicator, jointIndicator41, betaContactConstant, betaWronskianConstant,
      betaNodePoleAllowance] at hL h0 h3 ho hhigh hp hmin hc pole ⊢
  · clear * - h0 cost ht hh low; omega
  · by_cases hard : 8*a+20*ρ-8*τ = -8
    · by_cases ht0 : τ = 0
      · have : ρ < 0 := by omega
        have cap := hp ht0 this
        omega
      rw [ite_eq_left (by omega : 0<τ)] at hy
      have b : a-1 ≤ H := by rcases hmin with h|h|h <;> omega
      clear * - hard hy ha ht ht0 hd b more hγ pole
      rcases more with eq|⟨φ,eq,lo,extra⟩
      · omega
      by_cases sm : a≤5
      · have hi := extra hy sm (by omega) (by omega) (by omega) (by omega)
        clear * - hi hard b ht ht0 hd ha sm eq hy
        rw [hard,hy,eq]
        interval_cases a <;> norm_num at * <;> omega
      have even : ρ%2=0 := by omega
      clear * - even hard b lo sm eq hy
      by_cases odd : a%2=1
      · have : 0≤φ := by omega
        omega
      omega
    · clear * - hard hL cost ht hh low; omega
  · by_cases hard : 8*a+20*ρ-8*τ = 0
    · rcases more with eq|⟨φ,eq,lo,extra⟩
      · by_cases ht0 : τ=0 <;> omega
      have even : ρ%2=0 := by omega
      by_cases ht0 : τ=0
      · omega
      rw [ite_eq_left (by omega : 0<τ)] at hy
      have b : a+1 ≤ H := by rcases hmin with h|h|h <;> omega
      clear * - hard hy ha ht ht0 hd b hγ pole eq lo extra
      by_cases sm : a≤3
      · have hi := extra hy (by omega) (by omega) (by omega) (by omega) (by omega)
        clear * - hi hard b ht ht0 hd ha sm eq hy
        rw [hard,hy,eq]
        interval_cases a <;> norm_num at * <;> omega
      omega
    · clear * - hard hL cost ht hh low; omega
  · clear * - h3 cost ht hh low; omega

theorem joint_ext41 {a H ρ τ y θ γ m bonus : ℤ}
    (B : BetaExteriorOrders a H ρ τ y θ γ m) (hd : 8 ∣ τ)
    (hD : 0 ≤ betaD a ρ τ)
    (ho : τ = 0 → a % 2 = 1 → 1 ≤ betaD a ρ τ)
    (more : (bonus=betaD a ρ τ+8*τ ∧ (a+y+ρ)%2=0) ∨
      8*H-3*((a+y+ρ)%2)≤ bonus) :
    179*(a%2) ≤ 135*betaD a ρ τ + 135*y + bonus := by
  have ha := B.leading_nonnegative
  have ht := B.numerator_nonnegative
  have hy := B.source_order
  have hh := B.middle_nonnegative
  unfold betaD at hD ho more ⊢
  by_cases hard : 8*a+20*ρ-8*τ=0
  · have even : ρ%2=0 := by omega
    by_cases odd : a%2=1
    · have hpos : 0 < τ := by omega
      have src := B.source_unit_at_denominator_root hpos
      have hwr := B.wronskian_order
      have hc := B.middle_wronskian_contact
      have det := B.determinant_order
      have pole := B.plane_pole
      have hm : 2*τ - ρ ≤ m := by rcases B.minimum_alternative with h|h|h <;> omega
      have ha' : m+1 ≤ a := by
        by_contra! bad
        have par := B.leading_parity (by omega)
        omega
      by_cases h8 : τ = 8 <;> omega
    · omega
  · omega

end ProximityPrize.SubmissionBinaryLower.BetaDirect6430
end UnitOfBetaLogArithmetic41

-- Source unit BetaSmall42.lean
section UnitOfBetaSmall42
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430

open Polynomial B6401Params B6407Table4Common B6407Table4Common.KerD45Data B6407Table4K
open B6407NativePlace B6407TerminalResultant B6407ExteriorNative B6407ExteriorHasse
open B6407HighThreeProfile B6407ScaledShearPullback
open BetaKernel.NativeTypes
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 3200000

local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing Fld[X]
local notation "jK" => algebraMap Fld L

def jointIndicator42 (k : ℕ) : ℤ :=
  if k = 0 then 7662000 else if k = 1 then 3826800 else if k = 3 then -4000000 else 0

def penalty47 (k : ℕ) (a : ℤ) := if k=2 ∧ 1≤ a then (6200:ℤ) else 0

def smallFour47 (h a H ρ τ y : ℤ) := 447100*betaD a ρ τ+471200*H-48000*a+
   359500*y-410700*τ+516500*max 0 (τ-h)
def smallTwo47 (h a H ρ τ y : ℤ) := 434000*betaD a ρ τ+528000*H+
   332000*y-515500*τ+645000*max 0 (τ-h)
def small42 (h a H ρ τ y : ℤ) := if h=4 then smallFour47 h a H ρ τ y else smallTwo47 h a H ρ τ y
def legacy8 (a H ρ τ y : ℤ) := 480650*betaD a ρ τ+154800*H+452550*y-137000*τ+180900*max 0 (τ-8)
def active8 (a H ρ τ y φ : ℤ) := 494000*betaD a ρ τ+48000*H+487000*y-35500*τ+44500*max 0 (τ-8)+43000*φ
def legacy16 (a H ρ τ y : ℤ) := 499550*betaD a ρ τ+3600*H+497750*y+14200*τ
def active16 (a H ρ τ y φ : ℤ) := 498000*betaD a ρ τ+16000*H+497000*y-3500*τ+5000*max 0 (τ-16)+23000*φ
def active32 (a H ρ τ y φ : ℤ) := 498975*betaD a ρ τ+8200*H+498300*y+4300*τ+16000*φ

def constant8 (a H ρ τ y : ℤ) := 481875*betaD a ρ τ+265000*H-120000*a+418000*y-133000*τ+178000*max 0 (τ-8)
def constant16 (a H ρ τ y : ℤ) := 500000*betaD a ρ τ+120000*(H-a)+460000*y+12500*τ

theorem node_polar48 {k : ℕ} {a H ρ τ y θ γ m : ℤ}
    (B : BetaNodeOrders k a H ρ τ y θ γ m) :
    (τ=0 ∧ a≤ betaD a ρ τ+betaNodePoleAllowance k) ∨
    (0<τ ∧ (a≤ betaD a ρ τ ∨ 4*a≤ betaD a ρ τ+4*H+16-4*betaWronskianConstant k)) := by
  have ha := B.leading_nonnegative
  have ht := B.numerator_order
  have hh := B.middle_lower
  unfold betaD
  by_cases z : τ=0
  · have off := B.off_numerator_pole z
    left; refine ⟨z,?_⟩
    unfold betaNodePoleAllowance at *
    split_ifs at * <;> omega
  have hm := B.middle_wronskian_contact
  have hw := B.wronskian_order
  have hy : y=1 := B.source_order.trans (ite_eq_left (by omega))
  have alt := B.third_term_alternative
  unfold betaContactConstant betaWronskianConstant at *
  split_ifs at * <;> omega

theorem ext_polar48 {a H ρ τ y θ γ m : ℤ} (B : BetaExteriorOrders a H ρ τ y θ γ m) :
    a≤ betaD a ρ τ+3*y ∨ 4*a≤ betaD a ρ τ+4*H := by
  have hh := B.middle_nonnegative
  have ha := B.leading_nonnegative
  have ht := B.numerator_nonnegative
  have hy := B.source_order
  have hw := B.wronskian_order
  have hc := B.middle_wronskian_contact
  unfold betaD
  rcases B.minimum_alternative with h|h|h <;> omega

theorem k2_order42 {a H ρ τ y θ γ m : ℤ}
    (B : BetaNodeOrders 2 a H ρ τ y θ γ m)
    (hard : betaD a ρ τ=0) (pos : 0<τ) :
    a+1≤ H ∧ m≤2*τ-ρ-1 := by
  have ha := B.leading_nonnegative
  have hmid := B.middle_high (by decide)
  have hc := B.middle_wronskian_contact
  have hw := B.wronskian_order
  have hd := B.determinant_order
  have hp := B.plane_pole
  have hmin := B.third_term_alternative
  have hy : y=1 := B.source_order.trans (ite_eq_left pos)
  norm_num [betaContactConstant,betaWronskianConstant] at hc hp hmin
  unfold betaD at hard
  rcases hmin with h|h|h <;> omega

theorem k1_limit42 {a H ρ τ y θ γ m : ℤ}
    (B : BetaNodeOrders 1 a H ρ τ y θ γ m) (hard : betaD a ρ τ = -8) :
    0<τ ∧ m≤2*τ-ρ-1 := by
  have ha := B.leading_nonnegative
  have ht := B.numerator_order
  have hγ := B.determinant_order
  have hp := B.plane_pole
  have ho := B.off_numerator_pole
  norm_num [betaContactConstant,betaNodePoleAllowance] at hp ho
  unfold betaD at hard
  by_cases z : τ=0
  · have := ho z (by omega)
    omega
  omega

theorem ext_order42 {a H ρ τ y θ γ m : ℤ}
    (B : BetaExteriorOrders a H ρ τ y θ γ m) (hard : betaD a ρ τ=0)
    (pos : 0<τ) : a≤ H ∧ (8∣τ→ a%2=1→23≤ a) := by
  have ha := B.leading_nonnegative
  have hmid := B.middle_nonnegative
  have hc := B.middle_wronskian_contact
  have hw := B.wronskian_order
  have hd := B.determinant_order
  have hp := B.plane_pole
  have hy := B.source_unit_at_denominator_root pos
  unfold betaD at hard
  have hm : 2*τ-ρ≤ m := by rcases B.minimum_alternative with h|h|h <;> omega
  have par := B.leading_parity
  by_cases h : a< m
  · have := par h
    omega
  omega

private theorem excess42 {a ρ τ h : ℤ} (ha : 0≤ a) (ht : 0≤τ)
    (level : h=1 ∨ h=2 ∨ h=4) (hd : h ∣ τ)
    (hard : betaD a ρ τ=0 ∨ betaD a ρ τ= -8) :
    2*ρ≤ max 0 (τ-h) := by
  unfold betaD at hard
  rcases level with h|h|h <;> subst h <;> omega

theorem zero_two47 {a H ρ τ y θ γ m : ℤ} (B : BetaNodeOrders 2 a H ρ τ y θ γ m)
    (hard : betaD a ρ τ = 0) (nt : ¬ 0<τ) : a=0 := by
  have ha := B.leading_nonnegative
  have ht := B.numerator_order
  have hp := B.off_numerator_pole
  norm_num [betaNodePoleAllowance] at hp
  unfold betaD at hard
  by_contra n
  have h := hp (by omega) (by omega)
  omega

private theorem k2_mid47 {a H ρ τ y θ γ m : ℤ} (B : BetaNodeOrders 2 a H ρ τ y θ γ m)
    (hD : betaD a ρ τ=4) (ht : τ=4) (odd : a%2=1) : 1≤ H := by
  have ha := B.leading_nonnegative
  have hw := B.wronskian_order
  have hc := B.middle_wronskian_contact
  have hy : y=1 := B.source_order.trans (ite_eq_left (by omega))
  have hm := B.third_term_alternative
  norm_num [betaContactConstant,betaWronskianConstant] at hc hm
  unfold betaD at hD
  have hi := B.middle_high (by decide)
  have neg : ρ≤-1 := by
    by_contra! h
    have low : 0≤ρ := by omega
    have hi : ρ≤1 := by omega
    interval_cases ρ <;> omega
  rcases hm with h|h|h <;> omega

theorem small_node_four47 {k : ℕ} {a H ρ τ y θ γ m h : ℤ}
    (B : BetaNodeOrders k a H ρ τ y θ γ m) (hk : k≤3)
    (level : h=1 ∨ h=2 ∨ h=4) (hd : h ∣ τ) (spec : h=4)
    (hL : 0 ≤ betaNodeL k a ρ τ)
    (h0 : k = 0 → 1 ≤ betaNodeL k a ρ τ)
    (h3 : k = 3 → 6 ≤ betaNodeL k a ρ τ)
    (ho : τ = 0 → a % 2 = 1 → 1 ≤ betaNodeL k a ρ τ)
    (one : k=1 → betaD a ρ τ= -8 → a+1≤ H) :
    700400*(a%2)+penalty47 k a≤ smallFour47 h a H ρ τ y+jointIndicator42 k := by
  have ha := B.leading_nonnegative
  have ht := B.numerator_order
  have hy := B.source_order
  have hh := B.middle_lower
  have hh4 : h≤4 := by omega
  have lo : 0≤ y := by split_ifs at hy <;> omega
  have ba : a%2=1 → 0<τ → 0≤ H := by
    intro odd pos
    rw [ite_eq_left pos] at hy
    have wr := B.wronskian_order
    omega
  have lg : τ=0 ∨ (0<τ ∧ τ≤4) ∨ (5≤τ ∧ (h≤2 ∨ 8≤τ)) := by
    rcases level with h|h|h <;> subst h <;> omega
  have pol := node_polar48 B
  unfold smallFour47 betaNodeL at *
  interval_cases k <;> norm_num [jointIndicator42,betaNodeIndicator,penalty47,betaWronskianConstant,betaNodePoleAllowance] at hL h0 h3 ho pol ⊢
  · clear * - pol h0 hh hh4 hy ht hd level ba lg; unfold betaD at *
    by_cases odd : a%2=1
    · by_cases pos : 0<τ
      · have bl := ba odd pos
        rw [ite_eq_left pos] at hy
        omega
      omega
    split_ifs at hy <;> omega
  · by_cases hard : betaD a ρ τ= -8
    · obtain ⟨pos,_⟩ := k1_limit42 B hard
      have ex := excess42 ha ht level hd (Or.inr hard)
      have := one rfl hard
      rw [ite_eq_left pos] at hy
      unfold betaD at *
      by_cases sm : a≤8
      · interval_cases a <;> rcases level with h|h|h <;> subst h <;> omega
      omega
    · clear * - pol hard hL hh hh4 hy ht hd level ba lg; unfold betaD at *
      by_cases odd : a%2=1
      · by_cases pos : 0<τ
        · have bl := ba odd pos
          rw [ite_eq_left pos] at hy
          omega
        omega
      split_ifs at hy <;> omega
  · have hi := B.middle_high (by decide)
    by_cases hard : betaD a ρ τ=0
    · by_cases pos : 0<τ
      · have ex := excess42 ha ht level hd (Or.inl hard)
        have hmid := (k2_order42 B hard pos).1
        rw [ite_eq_left pos] at hy
        unfold betaD at *
        by_cases rr : 0<ρ
        · rcases level with h|h|h <;> subst h <;> omega
        omega
      have az := zero_two47 B hard pos
      omega
    · by_cases mid : τ=4 ∧ betaD a ρ τ=4 ∧ a%2=1
      · have bump := k2_mid47 B mid.2.1 mid.1 mid.2.2
        rw [ite_eq_left (by omega)] at hy
        unfold betaD at *
        split_ifs <;> omega
      clear * - pol hard hL hi hh4 hy mid ht hd level; unfold betaD at *
      rcases level with h|h|h <;> subst h <;> split_ifs at hy ⊢ <;> omega
  · have high := B.middle_high (by decide)
    clear * - pol h3 high hh4 hy; unfold betaD at *; split_ifs at hy <;> omega

theorem small_ext_four47 {a H ρ τ y θ γ m h : ℤ}
    (B : BetaExteriorOrders a H ρ τ y θ γ m) (level : h=1 ∨ h=2 ∨ h=4) (hd : h ∣ τ)
    (hD : 0 ≤ betaD a ρ τ) (ho : τ = 0 → a % 2 = 1 → 1 ≤ betaD a ρ τ)
    (he : 0<τ→ betaD a ρ τ=0→ a%2=1→ρ≤-2) :
    700400*(a%2)≤ smallFour47 h a H ρ τ y := by
  have ha := B.leading_nonnegative
  have ht := B.numerator_nonnegative
  have hy := B.source_order
  have hh := B.middle_nonnegative
  have bo : a%2=1→0<τ→1≤ H := by
    intro odd pos
    have hw := B.wronskian_order
    have sy := B.source_unit_at_denominator_root pos
    omega
  have pol := ext_polar48 B
  unfold smallFour47
  by_cases hard : betaD a ρ τ=0
  · by_cases pos : 0<τ
    · have hmid := (ext_order42 B hard pos).1
      have ex := excess42 ha ht level hd (Or.inl hard)
      have heq := he pos hard
      unfold betaD at *
      omega
    omega
  unfold betaD at *
  by_cases mid : τ=4 ∧ 8*a+20*ρ-8*τ=4 ∧ a%2=1
  · have sy := B.source_unit_at_denominator_root (by omega)
    have hw := B.wronskian_order
    have hc := B.middle_wronskian_contact
    rcases B.minimum_alternative with h|h|h <;> omega
  by_cases odd : a%2=1
  · by_cases pos : 0<τ
    · have low := bo odd pos
      rcases level with h|h|h <;> subst h <;> omega
    omega
  by_cases near : τ=4 ∧ 8*a+20*ρ-8*τ=4
  · have sy := B.source_unit_at_denominator_root (by omega)
    by_cases small : a≤4
    · interval_cases a <;> omega
    omega
  rcases level with h|h|h <;> subst h <;> omega

theorem small_node_two47 {k : ℕ} {a H ρ τ y θ γ m h : ℤ}
    (B : BetaNodeOrders k a H ρ τ y θ γ m) (hk : k≤3)
    (level : h=1 ∨ h=2 ∨ h=4) (hd : h ∣ τ) (spec : h≠4)
    (hL : 0 ≤ betaNodeL k a ρ τ)
    (h0 : k = 0 → 1 ≤ betaNodeL k a ρ τ)
    (h3 : k = 3 → 6 ≤ betaNodeL k a ρ τ)
    (ho : τ = 0 → a % 2 = 1 → 1 ≤ betaNodeL k a ρ τ)
    (one : k=1 → betaD a ρ τ= -8 → a+1≤ H) :
    700400*(a%2)+penalty47 k a≤ smallTwo47 h a H ρ τ y+jointIndicator42 k := by
  have ha := B.leading_nonnegative
  have ht := B.numerator_order
  have hy := B.source_order
  have hh := B.middle_lower
  have hh4 : h≤2 := by omega
  have lo : 0≤ y := by split_ifs at hy <;> omega
  have ba : a%2=1 → 0<τ → 0≤ H := by
    intro odd pos
    rw [ite_eq_left pos] at hy
    have wr := B.wronskian_order
    omega
  have lg : τ=0 ∨ (0<τ ∧ τ≤4) ∨ (5≤τ ∧ (h≤2 ∨ 8≤τ)) := by
    rcases level with h|h|h <;> subst h <;> omega
  unfold smallTwo47 betaNodeL at *
  interval_cases k <;> norm_num [jointIndicator42,betaNodeIndicator,penalty47] at hL h0 h3 ho ⊢
  · clear * - h0 hh hh4 hy ht hd level ba lg; unfold betaD at *
    by_cases odd : a%2=1
    · by_cases pos : 0<τ
      · have bl := ba odd pos
        rw [ite_eq_left pos] at hy
        omega
      omega
    split_ifs at hy <;> omega
  · by_cases hard : betaD a ρ τ= -8
    · obtain ⟨pos,_⟩ := k1_limit42 B hard
      have ex := excess42 ha ht level hd (Or.inr hard)
      have := one rfl hard
      rw [ite_eq_left pos] at hy
      unfold betaD at *
      by_cases sm : a≤8
      · interval_cases a <;> rcases level with h|h|h <;> subst h <;> omega
      omega
    · clear * - hard hL hh hh4 hy ht hd level ba lg; unfold betaD at *
      by_cases odd : a%2=1
      · by_cases pos : 0<τ
        · have bl := ba odd pos
          rw [ite_eq_left pos] at hy
          omega
        omega
      split_ifs at hy <;> omega
  · have hi := B.middle_high (by decide)
    by_cases hard : betaD a ρ τ=0
    · by_cases pos : 0<τ
      · have ex := excess42 ha ht level hd (Or.inl hard)
        have hmid := (k2_order42 B hard pos).1
        rw [ite_eq_left pos] at hy
        unfold betaD at *
        by_cases rr : 0<ρ
        · rcases level with h|h|h <;> subst h <;> omega
        omega
      have az := zero_two47 B hard pos
      omega
    · by_cases mid : τ=4 ∧ betaD a ρ τ=4 ∧ a%2=1
      · have bump := k2_mid47 B mid.2.1 mid.1 mid.2.2
        rw [ite_eq_left (by omega)] at hy
        unfold betaD at *
        split_ifs <;> omega
      clear * - hard hL hi hh4 hy mid ht hd level; unfold betaD at *
      rcases level with h|h|h <;> subst h <;> split_ifs at hy ⊢ <;> omega
  · clear * - h3 hh hh4 lo; unfold betaD at *; omega

theorem small_ext_two47 {a H ρ τ y θ γ m h : ℤ}
    (B : BetaExteriorOrders a H ρ τ y θ γ m) (level : h=1 ∨ h=2 ∨ h=4) (hd : h ∣ τ) (spec : h≠4)
    (hD : 0 ≤ betaD a ρ τ) (ho : τ = 0 → a % 2 = 1 → 1 ≤ betaD a ρ τ)
    (he : 0<τ→ betaD a ρ τ=0→ a%2=1→ρ≤-2) :
    700400*(a%2)≤ smallTwo47 h a H ρ τ y := by
  have ha := B.leading_nonnegative
  have ht := B.numerator_nonnegative
  have hy := B.source_order
  have hh := B.middle_nonnegative
  have bo : a%2=1→0<τ→1≤ H := by
    intro odd pos
    have hw := B.wronskian_order
    have sy := B.source_unit_at_denominator_root pos
    omega
  unfold smallTwo47
  by_cases hard : betaD a ρ τ=0
  · by_cases pos : 0<τ
    · have hmid := (ext_order42 B hard pos).1
      have ex := excess42 ha ht level hd (Or.inl hard)
      have heq := he pos hard
      unfold betaD at *
      omega
    omega
  unfold betaD at *
  by_cases mid : τ=4 ∧ 8*a+20*ρ-8*τ=4 ∧ a%2=1
  · have sy := B.source_unit_at_denominator_root (by omega)
    have hw := B.wronskian_order
    have hc := B.middle_wronskian_contact
    rcases B.minimum_alternative with h|h|h <;> omega
  by_cases odd : a%2=1
  · by_cases pos : 0<τ
    · have low := bo odd pos
      rcases level with h|h|h <;> subst h <;> omega
    omega
  rcases level with h|h|h <;> subst h <;> omega


theorem small_node42 {k : ℕ} {a H ρ τ y θ γ m h : ℤ}
    (B : BetaNodeOrders k a H ρ τ y θ γ m) (hk : k≤3)
    (level : h=1 ∨ h=2 ∨ h=4) (hd : h ∣ τ)
    (hL : 0 ≤ betaNodeL k a ρ τ)
    (h0 : k = 0 → 1 ≤ betaNodeL k a ρ τ)
    (h3 : k = 3 → 6 ≤ betaNodeL k a ρ τ)
    (ho : τ = 0 → a % 2 = 1 → 1 ≤ betaNodeL k a ρ τ)
    (one : k=1 → betaD a ρ τ= -8 → a+1≤ H) :
    700400*(a%2)+penalty47 k a≤ small42 h a H ρ τ y+jointIndicator42 k := by
  unfold small42
  split
  · exact small_node_four47 B hk level hd (by assumption) hL h0 h3 ho one
  · exact small_node_two47 B hk level hd (by assumption) hL h0 h3 ho one

theorem small_ext42 {a H ρ τ y θ γ m h : ℤ}
    (B : BetaExteriorOrders a H ρ τ y θ γ m) (level : h=1 ∨ h=2 ∨ h=4) (hd : h ∣ τ)
    (hD : 0 ≤ betaD a ρ τ) (ho : τ = 0 → a % 2 = 1 → 1 ≤ betaD a ρ τ)
    (he : 0<τ→ betaD a ρ τ=0→ a%2=1→ρ≤-2) :
    700400*(a%2)≤ small42 h a H ρ τ y := by
  unfold small42
  split
  · exact small_ext_four47 B level hd hD ho he
  · exact small_ext_two47 B level hd (by assumption) hD ho he

theorem ext_odd45 {a H ρ τ y θ γ m : ℤ}
    (B : BetaExteriorOrders a H ρ τ y θ γ m) (hard : betaD a ρ τ=0)
    (pos : 0<τ) (odd : a%2=1) : 8*τ≤3*a ∧ a≤ H := by
  have ha := B.leading_nonnegative
  have hmid := B.middle_nonnegative
  have hc := B.middle_wronskian_contact
  have hw := B.wronskian_order
  have hd := B.determinant_order
  have hp := B.plane_pole
  have hy := B.source_unit_at_denominator_root pos
  unfold betaD at hard
  have hm : 2*τ-ρ≤ m := by rcases B.minimum_alternative with h|h|h <;> omega
  by_cases h : a< m
  · have := B.leading_parity h
    omega
  omega
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430
end UnitOfBetaSmall42
