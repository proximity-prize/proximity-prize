import ProximityPrize.SubmissionBinaryLower.BetaKernelNodePole
import ProximityPrize.SubmissionBinaryLower.NativePlaceBetaGeometricRows6407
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

private theorem minimum_or_tie (a b c : ℤ) : NodePole.tieMin a b c ∨
    betaUniqueMinimum (min a (min b c)) a b c := by
  unfold NodePole.tieMin betaUniqueMinimum
  omega

set_option maxHeartbeats 1600000 in
/-- The unforced finite table receives the actual small-pole order row,
including the signed and zero-contact branches. -/
theorem nodePole_of_native {k : ℕ} {a H ρ y θ γ m : ℤ} (p : Fin 12)
    (rho : ρ = NodePole.rho p) (B : BetaNodeOrders k a H ρ 0 y θ γ m)
    (zeroContact : k=0 → 0≤m) :
    NodePole.admissible (nodeKind k) false p a H m 0 := by
  have y0 := B.source_order
  norm_num at y0
  have th := B.wronskian_order
  rw [y0] at th
  norm_num at th
  have te : (a+H)/2 = θ := by omega
  have parity : (a+H)%2=0 := by omega
  have ge := B.determinant_order
  have ga : -1≤a+2*ρ := by have := B.determinant_low; omega
  have gh (h : 1≤k) : 0≤a+2*ρ := by have := B.determinant_regular_high h; omega
  have ac := B.leading_nonnegative
  have H0 := B.middle_lower
  have Hh := B.middle_high
  have ce : betaContactConstant k ≤ 3 := by
    unfold betaContactConstant
    split_ifs <;> omega
  have plane : m≤2*(a+2*ρ)+2-betaContactConstant k := by
    by_cases mp : 0≤m
    · have h := B.plane_pole mp
      omega
    · have k1 : 1≤k := by
        by_contra! h
        exact mp (zeroContact (by omega))
      have := gh k1
      omega
  have signed : 0≤m ∨ m+betaContactConstant k≤2+2*(a+2*ρ) ∨ θ-m≤1+a+2*ρ := by
    have e := B.signed_plane_contact
    omega
  have middle := B.middle_wronskian_contact
  have hp : (a-m)%2=0 ∨ 0≤a-m-1 := by
    by_contra! bad
    exact bad.1 (B.leading_parity (by omega))
  have Hpar : (1+H-m)%2=0 ∨ 0≤H-m := by
    by_contra! bad
    exact bad.1 (B.middle_parity (by omega))
  have Hhigh (hi : 2≤k) : (1+H-m)%2=0 ∨ 2≤H-m := by
    by_cases e : (1+H-m)%2=0
    · exact Or.inl e
    · exact Or.inr (B.middle_high_odd_contact hi (by omega))
  let A₁ := a-4*m
  let A₂ := 1+H-2*m
  let A₃ := a+3+4*ρ
  let v := min A₁ (min A₂ A₃)
  have mn : NodePole.tieMin A₁ A₂ A₃ ∨
      (betaContactConstant k≤v ∧ ((v-m)%2=0 ∨ (betaDerivativeConstant k : ℤ)≤v-m-1)) := by
    rcases minimum_or_tie A₁ A₂ A₃ with tie | uni
    · exact Or.inl tie
    · right
      have r := B.unique_minimum_contact v (by simpa [A₁,A₂,A₃,y0] using uni)
      exact ⟨r.1, by
        by_cases e : (v-m)%2=0
        · exact Or.inl e
        · exact Or.inr (r.2 (by omega))⟩
  have third (k0 : k=0) (m0 : m=0) : 0≤A₃ := by
    have h := B.third_term_alternative
    rw [k0,m0,y0] at h
    norm_num [betaContactConstant] at h
    dsimp [A₃]
    omega
  unfold NodePole.admissible
  dsimp only
  rw [← rho]
  cases k with
  | zero =>
    refine ⟨ac,H0,parity,ga,trivial,?_⟩
    by_cases m0 : m=0
    · exact Or.inr ⟨third rfl m0,trivial⟩
    · left
      have hm := zeroContact rfl
      refine ⟨by omega,?_,trivial⟩
      simp only [NodePole.pole, nodeKind, NodePole.orders, NodePole.secondOrderFloor]
      rw [te]
      norm_num [betaContactConstant,betaDerivativeConstant,betaWronskianConstant] at plane signed middle mn hp Hpar ⊢
      exact ⟨by omega,by omega,by omega,hp,Hpar,by simpa [A₁,A₂,A₃,v] using mn⟩
  | succ k =>
    cases k with
    | zero =>
      refine ⟨ac,H0,parity,gh (by omega),trivial,?_,trivial⟩
      simp only [NodePole.pole, nodeKind, NodePole.orders, NodePole.secondOrderFloor]
      rw [te]
      norm_num [betaContactConstant,betaDerivativeConstant,betaWronskianConstant] at plane signed middle mn hp Hpar ⊢
      exact ⟨by omega,by omega,by omega,hp,Hpar,by simpa [A₁,A₂,A₃,v] using mn⟩
    | succ k =>
      refine ⟨ac,Hh (by omega),parity,gh (by omega),trivial,?_,trivial⟩
      simp only [NodePole.pole, nodeKind, NodePole.orders, NodePole.secondOrderFloor]
      have h : 2 ≤ k+1+1 := by omega
      have hi := Hhigh h
      rw [te]
      norm_num [betaContactConstant,betaDerivativeConstant,betaWronskianConstant,h] at plane signed middle mn hp hi ⊢
      exact ⟨by omega,by omega,by omega,hp,hi,by simpa [A₁,A₂,A₃,v] using mn⟩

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

def leastLeading (P y H : ℤ) : ℤ :=
  let lower := max (2*P) (min (3*P) ((20*P+3*H-3*y+6)/7))
  lower + (lower+H-y)%2

private theorem leastLeading_le (P y H a : ℤ) (h0 : 2*P≤a) (parity : (a+H-y)%2=0)
    (bound : 3*P≤a ∨ 20*P+3*H-3*y≤7*a) : leastLeading P y H ≤ a := by
  unfold leastLeading
  dsimp only
  omega

private def bit : Bool → ℤ
  | false => 0
  | true => 1

private theorem exterior_palette_certificate :
    ∀ (p : Fin 12) (y h : Bool), ∃ i : Fin 32,
      (exteriorPalette i).order=(p.val : ℤ)+1 ∧
      (exteriorPalette i).sourceOrder=bit y ∧
      (exteriorPalette i).leading≤leastLeading ((p.val : ℤ)+1) (bit y) (bit h) ∧
      (exteriorPalette i).middle≤bit h := by decide +kernel

/-- Every admissible small exterior pole is dominated by a listed column,
for unrestricted leading and middle orders. -/
theorem exterior_column (P y a H : ℤ)
    (small : 1≤P ∧ P≤12) (binary : 0≤y ∧ y≤1) (ha : 2*P≤a) (hH : 0≤H)
    (parity : (a+H-y)%2=0) (bound : 3*P≤a ∨ 20*P+3*H-3*y≤7*a) :
    ∃ i : Fin 32, (exteriorPalette i).order=P ∧ (exteriorPalette i).sourceOrder=y ∧
      (exteriorPalette i).leading≤a ∧ (exteriorPalette i).middle≤H := by
  let p : Fin 12 := ⟨(P-1).toNat,by omega⟩
  let byn : Bool := if y=0 then false else true
  let bh : Bool := if H%2=0 then false else true
  have ep : (p.val : ℤ)+1=P := by dsimp [p]; omega
  have ey : bit byn=y := by unfold byn; split <;> simp [bit] <;> omega
  have eh : bit bh=H%2 := by unfold bh; split <;> simp [bit] <;> omega
  have hsmall : H%2≤H := by omega
  have newBound : 3*P≤a ∨ 20*P+3*(H%2)-3*y≤7*a := by omega
  have newParity : (a+H%2-y)%2=0 := by omega
  obtain ⟨i,hp,hy,hs,hh⟩ := exterior_palette_certificate p byn bh
  rw [ep] at hp hs
  rw [ey] at hy hs
  rw [eh] at hs hh
  exact ⟨i,hp,hy,hs.trans (leastLeading_le _ _ _ _ ha newParity newBound),hh.trans hsmall⟩

def tauTwoClass (j : Fin 5) (a H ρ m : ℤ) : Prop :=
  match j.val with
  | 0 => a=2 ∧ H=2 ∧ ρ=0 ∧ m=4
  | 1 => a=1 ∧ H=1 ∧ ρ=1 ∧ m=3
  | 2 => a=0 ∧ H=0 ∧ ρ=2 ∧ m=2
  | 3 => a=4 ∧ H=0 ∧ ρ=0 ∧ m=4
  | _ => 6≤a+H+2*ρ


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

theorem native_exterior_column {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    (data : NativeFlatBetaData S p q r) (G : PlaceInputs D p q r) (x : L)
    (outside : Outside x) (off : (data.d.map emb).rootMultiplicity x=0)
    (small : -12≤ROrder data x ∧ ROrder data x<0) :
    ∃ col : Fin 32, (exteriorPalette col).order=-(ROrder data x) ∧
      (exteriorPalette col).sourceOrder=(data.source.map emb).rootMultiplicity x ∧
      (exteriorPalette col).leading≤leadingOrder D x ∧
      (exteriorPalette col).middle≤middleExteriorOrder D x := by
  obtain ⟨_,_,rows⟩ := native_beta_exterior_orders data G.middle G.qNonzero
    G.pSquare G.qSquare G.rSquare x outside
  have pol := native_beta_exterior_off_numerator_pole_bound data G.middle G.qNonzero
    G.pSquare G.qSquare G.rSquare x outside off small.2
  have γ := rows.determinant_order
  have regular := rows.determinant_regular
  have w := rows.wronskian_order
  rw [off] at w
  norm_num at w
  refine exterior_column _ _ _ _ (by omega) rows.source_order ?_ rows.middle_nonnegative ?_ pol
  · unfold leadingOrder ROrder
    omega
  · unfold leadingOrder middleExteriorOrder
    omega

structure ExteriorAssignment {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    (data : NativeFlatBetaData S p q r) (sites : Finset L) where
  tag : L → Fin 32
  fits : ∀ x ∈ sites, (exteriorPalette (tag x)).order=-(ROrder data x) ∧
    (exteriorPalette (tag x)).sourceOrder=(data.source.map emb).rootMultiplicity x ∧
    (exteriorPalette (tag x)).leading≤leadingOrder D x ∧
    (exteriorPalette (tag x)).middle≤middleExteriorOrder D x

noncomputable def exteriorAssignment {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    (data : NativeFlatBetaData S p q r) (G : PlaceInputs D p q r) (sites : Finset L)
    (outside : ∀ x∈sites, Outside x) (off : ∀ x∈sites, (data.d.map emb).rootMultiplicity x=0)
    (small : ∀ x∈sites, -12≤ROrder data x ∧ ROrder data x<0) : ExteriorAssignment data sites := by
  let fitsColumn (x : L) (hx : x∈sites) := native_exterior_column data G x (outside x hx) (off x hx) (small x hx)
  let f (x : L) : Fin 32 := if hx : x∈sites then Classical.choose (fitsColumn x hx) else 0
  refine ⟨f,?_⟩
  intro x hx
  have h : f x = Classical.choose (fitsColumn x hx) := by simp [f,hx]
  rw [h]
  exact Classical.choose_spec (fitsColumn x hx)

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
        (6 : ℤ)≤leadingOrder D x+middleExteriorOrder D x+2*ROrder data x := by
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

theorem nodePalette_length : nodePalette.length=66 := by decide +kernel

noncomputable def nodeMiddle (D : KerD45Data) (i : I) : ℤ :=
  ord (BinaryIRSProfile.domain i) (planeMap (D.gj 1)/planeMap Ndom)

theorem native_node_column {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    (data : NativeFlatBetaData S p q r) (G : PlaceInputs D p q r) (i : I) (cap : D.k i≤4)
    (off : data.d.rootMultiplicity (BinaryIRSProfile.domain i)=0)
    (small : -12≤ord (BinaryIRSProfile.domain i) data.R ∧ ord (BinaryIRSProfile.domain i) data.R<0) :
    ∃ index : Fin nodePalette.length, let col := nodePalette.get index
      col.kind=nodeKind (D.k i) ∧ NodePole.rho col.pole=ord (BinaryIRSProfile.domain i) data.R ∧
      col.leading≤((D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i) : ℤ) ∧
      col.middle≤nodeMiddle D i := by
  let x := BinaryIRSProfile.domain i
  let ρ := ord x data.R
  let o : Fin 12 := ⟨(-ρ-1).toNat,by
    change -12≤ρ ∧ ρ<0 at small
    omega⟩
  have rh : ρ=NodePole.rho o := by
    change -12≤ρ ∧ ρ<0 at small
    unfold NodePole.rho
    dsimp only [o]
    omega
  obtain ⟨liftY,_,_,_,rows,_⟩ := native_beta_node_orders_and_root_shape data i cap
    G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
  let m := -ord x (planeValue S+planeMap liftY)
  have s : ∃ cost : ℤ, (D.k i=0 → 0≤cost) ∧
      BetaNodeOrders (D.k i) ((D.gj 2).rootMultiplicity x) (nodeMiddle D i) ρ 0
        (data.source.rootMultiplicity x) (q.rootMultiplicity x) (ord x data.rootK) cost := by
    change data.d.rootMultiplicity x=0 at off
    rw [off] at rows
    simp only [Nat.cast_zero] at rows
    by_cases zero : D.k i=0
    · have r : BetaNodeOrders 0 ((D.gj 2).rootMultiplicity x) (nodeMiddle D i) ρ 0
        (data.source.rootMultiplicity x) (q.rootMultiplicity x) (ord x data.rootK) m := by
        simpa only [zero,nodeMiddle,x,ρ,m] using rows
      exact ⟨max 0 m,fun _ => le_max_left _ _,by simpa only [zero] using r.zero_contact_truncate⟩
    · exact ⟨m,fun h => (zero h).elim,rows⟩
  obtain ⟨m,m0,rows⟩ := s
  obtain ⟨p,hp,hl,hh⟩ := NodePole.column_exists _ false o _ _ m 0
    (nodePole_of_native o rh rows m0)
  let e : NodeColumn := ⟨nodeKind (D.k i),o,p.1,p.2⟩
  have me : e∈nodePalette := by
    unfold nodePalette
    refine List.mem_flatMap.mpr ⟨nodeKind (D.k i),?_,?_⟩
    · cases nodeKind (D.k i) <;> simp
    · exact List.mem_flatMap.mpr ⟨o,by simp,List.mem_map.mpr ⟨p,hp,rfl⟩⟩
  obtain ⟨i,e'⟩ := List.get_of_mem me
  exact ⟨i, by rw [e']; exact ⟨rfl,rh.symm,hl,hh⟩⟩

structure NodeAssignment {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    (data : NativeFlatBetaData S p q r) (sites : Finset I) where
  tag : I → Fin nodePalette.length
  fits : ∀ i ∈ sites, let col := nodePalette.get (tag i)
    col.kind=nodeKind (D.k i) ∧ NodePole.rho col.pole=ord (BinaryIRSProfile.domain i) data.R ∧
      col.leading≤((D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i) : ℤ) ∧
      col.middle≤nodeMiddle D i

noncomputable def nodeAssignment {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    (data : NativeFlatBetaData S p q r) (G : PlaceInputs D p q r) (sites : Finset I)
    (cap : ∀ i∈sites, D.k i≤4)
    (off : ∀ i∈sites, data.d.rootMultiplicity (BinaryIRSProfile.domain i)=0)
    (small : ∀ i∈sites, -12≤ord (BinaryIRSProfile.domain i) data.R ∧ ord (BinaryIRSProfile.domain i) data.R<0) :
    NodeAssignment data sites := by
  let w (i : I) (hi : i∈sites) := native_node_column data G i (cap i hi) (off i hi) (small i hi)
  let f (i : I) : Fin nodePalette.length :=
    if hi : i∈sites then Classical.choose (w i hi) else ⟨0,by decide +kernel⟩
  refine ⟨f,?_⟩
  intro i hi
  have e : f i=Classical.choose (w i hi) := by simp [f,hi]
  rw [e]
  exact Classical.choose_spec (w i hi)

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
  | 0 => m=0 ∧ c≤A
  | 1 => 2*τ≤m+ρ ∧ 4*m+c≤a ∧ c≤B
  | 2 => 2*τ≤m+ρ ∧ B=a-4*m
  | 3 => m+ρ+2≤2*τ ∧ c≤A ∧ c≤B
  | 4 => m+ρ+2≤2*τ ∧ B=A
  | 5 => m+ρ+1=2*τ ∧ c≤C ∧ c≤B
  | _ => m+ρ+1=2*τ ∧ A≤B ∧ B≤C

theorem nodeRootClass_exists {k : ℕ} {a H ρ τ y θ γ m : ℤ}
    (rows : BetaNodeOrders k a H ρ τ y θ γ m) (ht : 0<τ)
    (shape : BetaNodeRootOrder a H ρ τ m (betaContactConstant k)) :
    ∃ j : Fin 7, let m' := max 0 m
      0≤m' ∧ nodeRootClass j (betaContactConstant k) a H ρ τ m' ∧
      (j≠0 → m'≤2*(a+2*ρ)+2-betaContactConstant k ∧
        5*m'+betaWronskianConstant k≤a+H-1+8*τ) := by
  obtain ⟨f,hf,hg⟩ := shape
  have aa := rows.leading_nonnegative
  have HH := rows.middle_lower
  have ext : 2≤k → 0≤H := rows.middle_high
  by_cases mn : m<0
  · refine ⟨0,by omega,?_,by simp⟩
    have c : betaContactConstant k≤a+4+4*ρ-8*τ := by
      have cap : betaContactConstant k≤3 := by
        unfold betaContactConstant
        split_ifs <;> omega
      have mid : betaContactConstant k≤1+H-2*m := by
        unfold betaContactConstant
        split_ifs with h _ <;> first | omega | have g := ext h; omega
      rcases hf with ⟨ha,hf⟩ | ⟨hb,hf⟩ | ⟨hc,hlo,hhi⟩
      · omega
      · rcases hg with ⟨fg,bg⟩ | fg <;> omega
      · omega
    change max 0 m=0 ∧ _
    exact ⟨max_eq_left (by omega),c⟩
  have mm : 0≤m := by omega
  have det := rows.determinant_order
  have plane := rows.plane_pole mm
  have wr := rows.wronskian_order
  have mw := rows.middle_wronskian_contact
  rw [rows.source_order, if_pos ht] at wr
  have last : m≤2*(a+2*ρ)+2-betaContactConstant k ∧
      5*m+betaWronskianConstant k≤a+H-1+8*τ := by omega
  simp only [max_eq_right mm]
  rcases hf with ⟨ha,hf⟩ | ⟨hb,hf⟩ | ⟨hc,hlo,hhi⟩
  · rcases hg with ⟨fg,bg⟩ | fg
    · exact ⟨1,mm,by change _ ∧ _ ∧ _; omega,fun _ => last⟩
    · exact ⟨2,mm,by change _ ∧ _; omega,fun _ => last⟩
  · rcases hg with ⟨fg,bg⟩ | fg
    · exact ⟨3,mm,by change _ ∧ _ ∧ _; omega,fun _ => last⟩
    · exact ⟨4,mm,by change _ ∧ _; omega,fun _ => last⟩
  · rcases hg with ⟨fg,bg⟩ | fg
    · exact ⟨5,mm,by change _ ∧ _ ∧ _; omega,fun _ => last⟩
    · exact ⟨6,mm,by change _ ∧ _ ∧ _; omega,fun _ => last⟩

def nodeKindIndex (k : ℕ) : Fin 3 := if 2≤k then 0 else if 1≤k then 1 else 2

def nodeShift (k : Fin 3) : ℤ := if k=0 then 0 else 1

def nodeContact (k : Fin 3) : ℤ := ![3,1,0] k

def nodeWronskian (k : Fin 3) : ℤ := ![5,1,0] k

def nodeDetAllowance (k : Fin 3) : ℤ := if k=2 then 1 else 0

private theorem node_parameters (k : ℕ) :
    nodeContact (nodeKindIndex k)=betaContactConstant k ∧
    nodeWronskian (nodeKindIndex k)=betaWronskianConstant k ∧
    (1≤k → nodeDetAllowance (nodeKindIndex k)=0) ∧
    (k=0 → nodeDetAllowance (nodeKindIndex k)=1) := by
  unfold nodeKindIndex betaContactConstant betaWronskianConstant
  split_ifs <;> norm_num [nodeContact,nodeWronskian,nodeDetAllowance] <;> omega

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
    1≤τ ∧ 0≤a ∧ 0≤H+nodeShift k ∧ 0≤m i ∧ -nodeDetAllowance k≤a+2*ρ ∧
      nodeRootClass (tag i) (nodeContact k) a H ρ τ (m i) ∧
      (tag i≠0 → m i≤2*(a+2*ρ)+2-nodeContact k ∧
        5*m i+nodeWronskian k≤a+H-1+8*τ)

noncomputable def nodeRootAssignment {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    (data : NativeFlatBetaData S p q r) (G : PlaceInputs D p q r)
    (sites : Finset I) (cap : ∀ i,D.k i≤4) (positive : ∀ i∈sites,0<nodeTau data i) :
    NodeRootAssignment data sites := by
  have item (i : I) (hi : i∈sites) : ∃ j : Fin 7, ∃ m : ℤ,
    let k := nodeKindIndex (D.k i)
    let a := nodeLeading D i
    let H := nodeMiddle D i
    let ρ := nodeROrder data i
    let τ := nodeTau data i
    1≤τ ∧ 0≤a ∧ 0≤H+nodeShift k ∧ 0≤m ∧ -nodeDetAllowance k≤a+2*ρ ∧
      nodeRootClass j (nodeContact k) a H ρ τ m ∧
      (j≠0 → m≤2*(a+2*ρ)+2-nodeContact k ∧
        5*m+nodeWronskian k≤a+H-1+8*τ) := by
    obtain ⟨liftY,_,_,_,row,shape⟩ := native_beta_node_orders_and_root_shape data i (cap i)
      G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
    have pos := positive i hi
    have ht : 0<data.d.rootMultiplicity (BinaryIRSProfile.domain i) := by
      change (0:ℤ)<(data.d.rootMultiplicity (BinaryIRSProfile.domain i):ℤ) at pos
      exact_mod_cast pos
    obtain ⟨j,hm,hj,extra⟩ := nodeRootClass_exists row pos (shape ht)
    have pars := node_parameters (D.k i)
    have middle : 0≤nodeMiddle D i+nodeShift (nodeKindIndex (D.k i)) := by
      have h : -1≤nodeMiddle D i := row.middle_lower
      by_cases large : 2≤D.k i
      · have v : 0≤nodeMiddle D i := row.middle_high large
        have ix : nodeKindIndex (D.k i)=0 := by unfold nodeKindIndex; rw [if_pos large]
        rw [ix,show nodeShift (0 : Fin 3)=0 by decide,add_zero]
        exact v
      · have shift : nodeShift (nodeKindIndex (D.k i))=1 := by
          unfold nodeKindIndex nodeShift
          rw [if_neg large]
          by_cases one : 1≤D.k i
          · rw [if_pos one]; decide
          · rw [if_neg one]; decide
        rw [shift]
        omega
    have det : -nodeDetAllowance (nodeKindIndex (D.k i))≤
        nodeLeading D i+2*nodeROrder data i := by
      simp only [nodeLeading,nodeROrder,←row.determinant_order]
      by_cases high : 1≤D.k i
      · simpa only [pars.2.2.1 high,neg_zero] using row.determinant_regular_high high
      · simpa only [pars.2.2.2 (by omega)] using row.determinant_low
    exact ⟨j,_,by omega,row.leading_nonnegative,middle,hm,det,
      by rw [pars.1]; exact hj,
      by rw [pars.1,pars.2.1]; exact extra⟩
  let select (i : I) : Fin 7 × ℤ :=
    if hi : i∈sites then
      ⟨Classical.choose (item i hi),Classical.choose (Classical.choose_spec (item i hi))⟩
    else ⟨0,0⟩
  refine ⟨fun i => (select i).1,fun i => (select i).2,?_⟩
  intro i hi
  dsimp only [select]
  rw [dite_eq_left hi]
  exact Classical.choose_spec (Classical.choose_spec (item i hi))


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
  | 0 => m=0 ∧ cap≤A
  | 1 => 2*u≤m+ρ ∧ 4*m+cap≤a ∧ cap≤B
  | 2 => 2*u≤m+ρ ∧ B=a-4*m
  | 3 => m+ρ+2*n≤2*u ∧ cap≤A ∧ cap≤B
  | 4 => m+ρ+2*n≤2*u ∧ B=A
  | 5 => m+ρ+n=2*u ∧ cap≤C ∧ cap≤B
  | _ => m+ρ+n=2*u ∧ A≤B ∧ B≤C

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
    t.count≤t.tau ∧ 0≤t.count ∧ 0≤t.tau ∧ 0≤t.leading ∧ 0≤t.middle ∧ 0≤t.planePole ∧
    -nodeDetAllowance k*t.count≤t.leading+2*t.ROrder ∧ t.geometry k c ∧
    (c≠0 → t.planePole≤2*t.leading+4*t.ROrder+(2-nodeContact k)*t.count ∧
      5*t.planePole+(nodeWronskian k+1+nodeShift k)*t.count≤t.leading+t.middle+8*t.tau) := by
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
  · have e (i : I) (hi : i∈g) : -nodeDetAllowance k≤nodeLeading D i+2*nodeROrder data i := by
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
        5*A.m i+(nodeWronskian k+1+nodeShift k)≤nodeLeading D i+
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
