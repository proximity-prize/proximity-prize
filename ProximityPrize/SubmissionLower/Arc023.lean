-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Arc022
set_option linter.all false

set_option Elab.async false
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false

/- AsterBannerPull71 -/
section
/-! After a label derivative of order i, the common pole still counts with exponent a minus i. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

namespace Axis
variable {A : Axis k} {z : k} {g₀ : Polynomial k}

def residue (A : Axis k) (D : Polynomial k) (z : k) (g₀ : Polynomial k) :=
  D ∣ (Polynomial.C A.anchor-Polynomial.C z)*A.unit-g₀*A.factorAt z

variable {T : Type} [CommRing T] {φ : Form k →+* T}

theorem gap_trace (hr : A.residue D z g₀)
    (ht : φ (cc D) ∣ φ (xx 0)-φ (cc g₀)) :
    φ (cc D) ∣ (labelRead z φ A.gapLine).coeff 0 := by
  have hx := map_dvd φ (map_dvd cc hr)
  rw [map_sub,map_sub,map_mul cc g₀,map_mul φ (cc g₀)] at hx
  have hy := dvd_mul_of_dvd_left ht (φ (cc (A.factorAt z)))
  rw [sub_mul] at hy
  rw [read_at,A.label_gap,map_sub,map_mul φ (xx 0)]
  have hh := dvd_sub hx hy
  rwa [sub_sub_sub_cancel_right] at hh

theorem pull (hr : A.residue D z g₀)
    (ht : φ (cc D) ∣ φ (xx 0)-φ (cc g₀))
    (hp : P ∈ rack k l a w) (hq : Q.natDegree≤l)
    (hc : A.swap l P-LC H*Q ∈ atPole D a) (i : ℕ) :
    ∃ G,φ (cc D)^(a-i) ∣ φ (cc (A.determinant^l)*atLabel z i P-H*G) := by
  have he := A.lift (read_const z φ (cc D)) hp hq hc (gap_trace hr ht) i
  rw [read_at,map_sub (atLabel z i),←map_pow LC,label_mul,label_mul,←map_pow cc] at he
  exact ⟨_,he⟩

end Axis
end Aster71.Banner
end
end

/- AsterBannerLight71 -/
section
/-! Translation by the zeroth jet preserves the scalar residue space. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

def Light (h : ℕ) (F : Form k) := ∀ x,(F.coeff x).natDegree<h

theorem Light.zero (hh : 0<h) : Light h (0 : Form k) := by
  intro x
  simp [hh]

theorem Light.add (hF : Light h F) (hG : Light h G) : Light h (F+G) := by
  intro x
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
  exact lt_of_le_of_lt (Polynomial.natDegree_add_le ..) (max_lt (hF _) (hG _))

theorem Light.sum {ι : Type} (hh : 0<h) (T : Finset ι) (f : ι → Form k)
    (hf : ∀ i ∈ T,Light h (f i)) : Light h (∑ i ∈ T,f i) := by
  induction T using Finset.induction_on with
  | empty => rw [sum_empty];exact zero hh
  | @insert a T ha ih =>
    rw [sum_insert ha]
    exact (hf a (mem_insert_self ..)).add (ih (fun i hi => hf i (mem_insert_of_mem hi)))

theorem Light.nat_mul (hh : 0<h) (hF : Light h F) (n : ℕ) : Light h ((n:Form k)*F) := by
  induction n with
  | zero => rw [Nat.cast_zero,zero_mul];exact zero hh
  | succ n ih => rw [Nat.cast_succ,add_mul,one_mul];exact ih.add hF

theorem Light.mul_var (hh : 0<h) (hF : Light h F) (i : Coord) : Light h (F*xx i) := by
  intro x
  rw [MvPolynomial.coeff_mul_X']
  split
  · exact hF _
  rw [Polynomial.natDegree_zero]
  exact hh

theorem Light.mul_pow (hh : 0<h) (hF : Light h F) (n : ℕ) : Light h (F*xx 0^n) := by
  induction n with
  | zero => rw [pow_zero,mul_one];exact hF
  | succ n ih => rw [pow_succ,←mul_assoc];exact ih.mul_var hh _

theorem slab_light (hh : 0<h) (hP : P ∈ slab k l a w h) (i : ℕ) : Light h (P.coeff i) :=
  ((thin_column hh).mp ((in_slab.mp hP).2 i)).2

theorem taylor_light (hh : 0<h) (hP : P ∈ slab k l a w h) (i : ℕ) :
    Light h ((Polynomial.taylor (xx 0) P).coeff i) := by
  rw [Polynomial.taylor_coeff,Polynomial.eval_eq_sum,Polynomial.sum_def]
  apply Light.sum hh
  intro j _
  rw [Polynomial.hasseDeriv_coeff]
  exact ((slab_light hh hP _).nat_mul hh _).mul_pow hh _

end Aster71.Banner
end
end

/- AsterBannerResidue71 -/
section
/-! In one residue layer, a contact is precisely divisibility by the translated label. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

theorem Light.cancel (hF : Light D.natDegree F) (h : cc D ∣ F) : F=0 := by
  obtain ⟨G,rfl⟩ := h
  by_contra he
  obtain ⟨x,hx⟩ := MvPolynomial.support_nonempty.mpr he
  have hm : (cc D*G).coeff x ≠ 0 := MvPolynomial.mem_support_iff.mp hx
  have hd := hF x
  rw [MvPolynomial.coeff_C_mul] at hm hd
  exact (Polynomial.natDegree_le_of_dvd (dvd_mul_right _ _) hm).not_gt hd

theorem residue_dvd (hD : 0<D.natDegree) (hP : P ∈ slab k l a w D.natDegree)
    (he : P-LC (cc D)*Q ∈ atPole D b) : tangent k ^ b ∣ P := by
  have hz : LV^b ∣ Polynomial.taylor (xx 0) P := by
    refine Polynomial.X_pow_dvd_iff.mpr fun i hi => ?_
    have hh := (dvd_pow_self (cc D) (show b-i ≠ 0 by omega)).trans (he i hi)
    rw [map_sub,Polynomial.coeff_sub,Polynomial.taylor_mul,Polynomial.taylor_C,
      Polynomial.coeff_C_mul] at hh
    exact (taylor_light hD hP i).cancel ((dvd_sub_left (dvd_mul_right _ _)).mp hh)
  obtain ⟨S,hs⟩ := hz
  refine ⟨Polynomial.taylor (-(xx 0)) S,?_⟩
  apply Polynomial.taylor_injective (xx 0)
  rw [tangent,Polynomial.taylor_mul,Polynomial.taylor_pow,Polynomial.taylor_X_sub_C,
    Polynomial.taylor_taylor,add_neg_cancel,Polynomial.taylor_zero,hs]

theorem residue_pole (hD : 0<D.natDegree) (hP : P ∈ slab k l a w D.natDegree) :
    P ∈ atPole D b ↔ tangent k ^ b ∣ P := by
  constructor
  · intro h
    apply residue_dvd (Q:=(0:Labels k)) hD hP
    have hh : P-LC (cc D)*(0:Labels k)=P := by simp
    rw [hh]
    exact h
  rintro ⟨Q,rfl⟩
  exact tangent_mem D b Q

theorem pole_separate (hD : 0<D.natDegree) (hP : P ∈ slab k l a w D.natDegree)
    (he : P-LC (cc D)*Q ∈ atPole D b) : P ∈ atPole D b :=
  (residue_pole hD hP).mpr (residue_dvd hD hP he)

end Aster71.Banner
end
end

/- AsterBannerColumn71 -/
section
/-! The zeroth jet raises exactly the total cap and preserves the other two bounds. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

theorem box_zero_var : xx 0 ∈ box k 1 0 0 := by
  refine mem_box.mpr fun x hx => ?_
  rw [MvPolynomial.support_X,mem_singleton] at hx
  subst x
  rw [entry,ord_eq,deg_eq]
  simp [Finsupp.single_apply]

theorem raise_column (hh : 0<h) (hF : F ∈ physical k a w w 0 h) :
    xx 0 * F ∈ physical k (a+1) w w 0 h := by
  obtain ⟨hb,hf⟩ := (thin_column hh).mp hF
  refine (thin_column hh).mpr ⟨?_,?_⟩
  · simpa only [zero_add,add_comm 1] using mul_box box_zero_var hb
  rw [mul_comm]
  exact Light.mul_var hh hf _

theorem drop_column (hh : 0<h) (hF : xx 0 * F ∈ physical k a w w 0 h) :
    F ∈ physical k (a-1) w w 0 h ∧ (a=0 → F=0) := by
  by_cases he : F=0
  · exact ⟨by rw [he];exact Submodule.zero_mem _,fun _ => he⟩
  obtain ⟨hb,hf⟩ := (thin_column hh).mp hF
  have hx : xx 0 ≠ 0 := MvPolynomial.X_ne_zero _
  rw [full_box,MvPolynomial.totalDegree_mul_of_isDomain hx he,MvPolynomial.totalDegree_X,
    Raw.index_mul hx he] at hb
  refine ⟨(thin_column hh).mpr ⟨full_box.mpr ⟨by omega,by omega⟩,fun x => ?_⟩,by omega⟩
  rw [←MvPolynomial.coeff_X_mul x 0 F]
  exact hf _

theorem column_mono (ha : a≤b) : physical k a w w 0 h ≤ physical k b w w 0 h := by
  intro F hF
  refine phys_mem.mpr fun x hx => ⟨?_,(phys_mem.mp hF x hx).2⟩
  exact mem_box.mp (box_mono ha le_rfl le_rfl (phys_le hF)) x hx

end Aster71.Banner
end
end

/- AsterBannerTangent71 -/
section
/-! Multiplication by the translated label consumes one unit of each ordinary degree. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

theorem tangent_ne (k : Type) [Field k] : tangent k ≠ 0 := Polynomial.X_sub_C_ne_zero _

theorem tangent_degree (k : Type) [Field k] : (tangent k).natDegree=1 :=
  Polynomial.natDegree_X_sub_C _

theorem tangent_coeff (Q : Labels k) (i : ℕ) :
    (tangent k*Q).coeff i=(LV*Q).coeff i - xx 0 * Q.coeff i := by
  have he : tangent k * Q = LV*Q-LC (xx 0)*Q := _root_.sub_mul LV (LC (xx 0)) Q
  rw [he,Polynomial.coeff_sub,Polynomial.coeff_C_mul]

theorem raise_tangent (hh : 0<h) (hP : P ∈ slab k l a w h) :
    tangent k*P ∈ slab k (l+1) (a+1) w h := by
  obtain ⟨hd,hc⟩ := in_slab.mp hP
  refine in_slab.mpr ⟨Polynomial.natDegree_mul_le.trans ?_,fun i => ?_⟩
  · rw [tangent_degree]
    omega
  rw [tangent_coeff]
  refine Submodule.sub_mem _ ?_ (raise_column hh (hc i))
  cases i with
  | zero => rw [Polynomial.coeff_X_mul_zero];exact Submodule.zero_mem _
  | succ i => rw [Polynomial.coeff_X_mul];exact column_mono (by omega) (hc i)

theorem drop_rows (hh : 0<h) (hP : tangent k*P ∈ slab k l a w h) (i : ℕ) :
    P.coeff i ∈ physical k (a-1) w w 0 h ∧ (a=0 → P.coeff i=0) := by
  induction i with
  | zero =>
    apply drop_column hh
    have he := (in_slab.mp hP).2 0
    rw [tangent_coeff,Polynomial.coeff_X_mul_zero,zero_sub] at he
    exact (Submodule.neg_mem_iff _).mp he
  | succ i ih =>
    apply drop_column hh
    have he := (in_slab.mp hP).2 (i+1)
    rw [tangent_coeff,Polynomial.coeff_X_mul] at he
    exact (Submodule.sub_mem_iff_right _ (column_mono (Nat.sub_le _ _) ih.1)).mp he

theorem drop_tangent (hh : 0<h) (hP : tangent k*P ∈ slab k l a w h) :
    P ∈ slab k (l-1) (a-1) w h ∧ (a=0 → P=0) := by
  refine ⟨in_slab.mpr ⟨?_,fun i => (drop_rows hh hP i).1⟩,fun ha => ?_⟩
  · by_cases he : P=0
    · rw [he,Polynomial.natDegree_zero];omega
    have hd := (in_slab.mp hP).1
    rw [Polynomial.natDegree_mul (tangent_ne _) he,tangent_degree] at hd
    omega
  apply Polynomial.ext
  intro i
  rw [Polynomial.coeff_zero]
  exact (drop_rows hh hP i).2 ha

end Aster71.Banner
end
end

/- AsterBannerKernel71 -/
section
/-! An exact description of the kernel in one residue layer. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

theorem raise_iterate (hh : 0<h) (hP : P ∈ slab k l a w h) (b : ℕ) :
    tangent k ^ b * P ∈ slab k (l+b) (a+b) w h := by
  induction b with
  | zero => simpa only [pow_zero,one_mul,add_zero] using hP
  | succ b ih =>
    rw [pow_succ',mul_assoc]
    exact raise_tangent hh ih

theorem drop_iterate (hh : 0<h) (hP : tangent k ^ b * P ∈ slab k l a w h) :
    P ∈ slab k (l-b) (a-b) w h ∧ (a < b → P=0) := by
  induction b generalizing l a with
  | zero =>
    rw [pow_zero,one_mul] at hP
    exact ⟨hP,by omega⟩
  | succ b ih =>
    rw [pow_succ',mul_assoc] at hP
    obtain ⟨hq,he⟩ := drop_tangent hh hP
    obtain ⟨hs,hz⟩ := ih hq
    rw [Nat.sub_sub,Nat.sub_sub,add_comm 1] at hs
    refine ⟨hs,fun ha => ?_⟩
    by_cases h₀ : a=0
    · exact (mul_eq_zero.mp (he h₀)).resolve_left (pow_ne_zero _ (tangent_ne k))
    exact hz (by omega)

def remainderBox (k : Type) [Field k] (l a w h b : ℕ) :=
  if b≤a then slab k (l-b) (a-b) w h else ⊥

theorem residue_kernel (hD : 0<D.natDegree) (hl : b≤l) (a w : ℕ) :
    slab k l a w D.natDegree ⊓ atPole D b =
      (remainderBox k l a w D.natDegree b).map (LinearMap.mulLeft k (tangent k ^ b)) := by
  apply le_antisymm
  · intro P hP
    obtain ⟨hp,he⟩ := Submodule.mem_inf.mp hP
    obtain ⟨Q,rfl⟩ := (residue_pole hD hp).mp he
    refine ⟨Q,?_,rfl⟩
    obtain ⟨hq,hz⟩ := drop_iterate hD hp
    rw [remainderBox]
    split
    · exact hq
    change Q=0
    exact hz (by omega)
  rintro _ ⟨P,hP,rfl⟩
  change tangent k ^ b * P ∈ _
  refine Submodule.mem_inf.mpr ⟨?_,tangent_mem D b P⟩
  rw [remainderBox] at hP
  split at hP
  · rename_i ha
    have hh := raise_iterate hD hP b
    rwa [Nat.sub_add_cancel hl,Nat.sub_add_cancel ha] at hh
  change P=0 at hP
  rw [hP,mul_zero]
  exact Submodule.zero_mem _

end Aster71.Banner
end
end

/- AsterBannerLinear71 -/
section
/-! Linear identities for one low residue and the shifted quotient. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}

variable {M N L : Type} [AddCommGroup M] [Module k M]
  [AddCommGroup N] [Module k N] [AddCommGroup L] [Module k L]

theorem same_finite (V : Submodule k M) (f : M →ₗ[k] N) (g : M →ₗ[k] L)
    (h : ∀ x,f x = 0 ↔ g x = 0) [Module.Finite k (V.map g)] :
    Module.Finite k (V.map f) := by
  have he : LinearMap.ker f = LinearMap.ker g := by
    ext x
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    exact h x
  have hg : Module.Finite k (LinearMap.range (g.domRestrict V)) := by
    rw [LinearMap.range_domRestrict]
    infer_instance
  rw [←LinearMap.range_domRestrict]
  have hh := Module.Finite.equiv (g.domRestrict V).quotKerEquivRange.symm
  have hg' : Module.Finite k (V ⧸ LinearMap.ker (f.domRestrict V)) := by
    rw [LinearMap.ker_domRestrict,he,←LinearMap.ker_domRestrict]
    exact hh
  exact Module.Finite.equiv (f.domRestrict V).quotKerEquivRange

theorem image_kernel (V W : Submodule k M) [Module.Finite k V] :
    finrank k (V.map W.mkQ)+finrank k (V ⊓ W : Submodule k M)=finrank k V := by
  have hg := (W.mkQ.domRestrict V).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,Submodule.ker_mkQ,
    ←Submodule.finrank_map_subtype_eq,Submodule.map_comap_eq,Submodule.range_subtype] at hg
  exact hg

theorem inj_map_dim (V : Submodule k M) {f : M →ₗ[k] N} (hf : Function.Injective f) :
    finrank k (V.map f) = finrank k V := by
  rw [←LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj]
  exact fun _ _ he => Subtype.ext (hf he)

theorem add_dim (V W : Submodule k M) [Module.Finite k V] [Module.Finite k W]
    (h : Disjoint V W) :
    finrank k (V ⊔ W : Submodule k M)=finrank k V+finrank k W := by
  have he := Submodule.finrank_sup_add_finrank_inf_eq V W
  rw [disjoint_iff.mp h,finrank_bot,add_zero] at he
  exact he

end Aster71.Banner
end
end

/- AsterBannerImage71 -/
section
/-! Direct sum of the leading residue image and the image of all later layers. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

def testPole (D : Polynomial k) (b : ℕ) :=
  Submodule.mkQ (R:=k) (M:=Labels k) (atPole D b)

def poleImage (D : Polynomial k) (l a w b : ℕ) :=
  (rack k l a w).map (testPole D b)

def poleHead (D : Polynomial k) (l a w b : ℕ) :=
  (slab k l a w D.natDegree).map (testPole D b)

def liftPole (D : Polynomial k) (b : ℕ) :=
  (testPole D b).comp (LinearMap.mulLeft k (LC (cc D)))

def poleTail (D : Polynomial k) (l a w b : ℕ) :=
  (rack k l a w).map (liftPole D b)

theorem pole_eq_zero : (testPole D b) P=0 ↔ P ∈ atPole D b := by
  unfold testPole
  rw [←LinearMap.mem_ker,Submodule.ker_mkQ (R:=k) (M:=Labels k) (atPole D b)]

theorem lift_apply (D : Polynomial k) (b : ℕ) (P : Labels k) :
    liftPole D b P=(testPole D b) (LC (cc D)*P) := rfl

theorem lift_zero (hD : D≠0) (b : ℕ) (P : Labels k) :
    liftPole D (b+1) P=0 ↔ (testPole D b) P=0 := by
  rw [lift_apply,pole_eq_zero,pole_eq_zero,pole_shift hD]

theorem pole_sum (hD : 0 < D.natDegree) (l a w b : ℕ) :
    poleImage D l a w b=poleHead D l a w b ⊔ poleTail D l a w b := by
  apply le_antisymm
  · rintro _ ⟨P,hP,rfl⟩
    obtain ⟨Q,hQ,S,hS,rfl⟩ := divide_labels hD hP
    rw [map_add]
    exact Submodule.add_mem_sup ⟨Q,hQ,rfl⟩ ⟨S,hS,rfl⟩
  refine sup_le (Submodule.map_mono slab_le) ?_
  rintro _ ⟨P,hP,rfl⟩
  exact ⟨_,rack_const D hP,rfl⟩

theorem pole_split (hD : 0 < D.natDegree) (l a w b : ℕ) :
    Disjoint (poleHead D l a w b) (poleTail D l a w b) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨P,hP,rfl⟩ ⟨Q,_,he⟩
  rw [lift_apply] at he
  rw [pole_eq_zero]
  apply pole_separate (Q:=Q) hD hP
  rw [←pole_eq_zero,map_sub,he,sub_self]

instance head_finite : Module.Finite k (poleHead D l a w b) := by
  unfold poleHead
  infer_instance

end Aster71.Banner
end
end

/- AsterBannerShift71 -/
section
/-! Transfer a finite rank to another kernel presentation before specializing the polynomial module. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}

variable {M : Type} [AddCommGroup M] [Module k M]

theorem shift_finite (V U W : Submodule k M) (f : M →ₗ[k] M)
    (h : ∀ x,f x ∈ U ↔ x ∈ W) (hg : Module.Finite k (V.map W.mkQ)) :
    Module.Finite k (V.map (U.mkQ.comp f)) := by
  refine same_finite V _ W.mkQ fun x => ?_
  rw [LinearMap.comp_apply,←LinearMap.mem_ker,←LinearMap.mem_ker,
    Submodule.ker_mkQ,Submodule.ker_mkQ]
  exact h x

theorem shift_rank (V U W : Submodule k M) (f : M →ₗ[k] M)
    (h : ∀ x,f x ∈ U ↔ x ∈ W) :
    finrank k (V.map (U.mkQ.comp f))=finrank k (V.map W.mkQ) := by
  apply Contact.same_rank
  intro x
  rw [LinearMap.comp_apply,←LinearMap.mem_ker,←LinearMap.mem_ker,
    Submodule.ker_mkQ,Submodule.ker_mkQ]
  exact h x

theorem finite_sup (V W : Submodule k M) (hV : Module.Finite k V) (hW : Module.Finite k W) :
    Module.Finite k (V ⊔ W : Submodule k M) := by infer_instance

end Aster71.Banner
end
end

/- AsterBannerContract71 -/
section
/-! Pull a quotient constraint back through a linear substitution with a fixed subspace of multiples. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}

variable {M : Type} [AddCommGroup M] [Module k M]

def contraction (U W : Submodule k M) (g : M →ₗ[k] M) := (U ⊔ W.map g).mkQ

theorem contract_zero (U W : Submodule k M) (g : M →ₗ[k] M) (x : M) :
    contraction U W g x=0 ↔ ∃ y ∈ W,x-g y ∈ U := by
  rw [contraction,←LinearMap.mem_ker,Submodule.ker_mkQ,Submodule.mem_sup]
  constructor
  · rintro ⟨u,hu,_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨y,hy,by rw [add_sub_cancel_right];exact hu⟩
  rintro ⟨y,hy,h⟩
  exact ⟨_,h,_,⟨y,hy,rfl⟩,sub_add_cancel _ _⟩

theorem contract_rank (V U W S : Submodule k M) (g f : M →ₗ[k] M)
    (hv : Module.Finite k (V.map U.mkQ))
    (hS : ∀ x ∈ S,f x ∈ V) (hw : ∀ x ∈ W,g x ∈ V) (hg : ∀ x,g x ∈ U ↔ x ∈ U) :
    finrank k (S.map ((contraction U W g).comp f))+finrank k (W.map U.mkQ)
      ≤ finrank k (V.map U.mkQ) := by
  let T := W.map (U.mkQ.comp g)
  let z := T.mkQ.comp U.mkQ
  have ht : T ≤ V.map U.mkQ := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,hw x hx,rfl⟩
  have he : ∀ x,contraction U W g x=0 ↔ z x=0 := by
    intro x
    change _ ↔ T.mkQ (U.mkQ x)=0
    rw [contract_zero,←LinearMap.mem_ker,Submodule.ker_mkQ]
    constructor
    · rintro ⟨y,hy,hh⟩
      rw [←Submodule.ker_mkQ U,LinearMap.mem_ker,map_sub,sub_eq_zero] at hh
      exact ⟨y,hy,hh.symm⟩
    rintro ⟨y,hy,hh⟩
    refine ⟨y,hy,?_⟩
    rw [←Submodule.ker_mkQ U,LinearMap.mem_ker,map_sub,sub_eq_zero]
    exact hh.symm
  have hf : Module.Finite k (V.map z) := by
    unfold z
    rw [Submodule.map_comp]
    infer_instance
  have hs : S.map f ≤ V := by
    rintro _ ⟨x,hx,rfl⟩
    exact hS x hx
  rw [Contact.same_rank _ _ (z.comp f) (fun x => he (f x)),Submodule.map_comp,
    ←shift_rank W U U g hg]
  exact (Nat.add_le_add_right (Submodule.finrank_mono (Submodule.map_mono hs)) _).trans
    (Contact.cut_domain V _ T ht).le

end Aster71.Banner
end
end

/- AsterBannerCancel71 -/
section
/-! Removing a primitive jet equation does not change translated contact. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

theorem pole_factor (hH : Raw.Atom R H) (hD : D≠0) (n : ℕ) :
    ¬ H ∣ cc D ^ n := by
  intro hd
  have hg := Raw.degree_factor (pow_ne_zero n (MvPolynomial.C_ne_zero.mpr hD)) hd
  rw [←map_pow,MvPolynomial.totalDegree_C] at hg
  exact hH.degree_pos.not_ge hg

theorem pole_cancel (hH : Raw.Atom R H) (hD : D≠0) :
    LC H*P ∈ atPole D b ↔ P ∈ atPole D b := by
  refine ⟨fun hh i hi => ?_,fun h => pole_mul h _⟩
  have h₁ := hh i hi
  rw [Polynomial.taylor_mul,Polynomial.taylor_C,Polynomial.coeff_C_mul] at h₁
  obtain ⟨F,hF⟩ := h₁
  have hg : H ∣ cc D ^ (b-i)*F := hF ▸ dvd_mul_right _ _
  obtain ⟨G,rfl⟩ := (hH.prime.dvd_or_dvd hg).resolve_left (pole_factor hH hD _)
  refine ⟨G,mul_left_cancel₀ hH.prime.ne_zero ?_⟩
  rw [hF,mul_left_comm]

theorem stretch (hh : H ∈ box k c u u) (hc : c≤a) (hu : u≤w)
    (hP : P ∈ rack k l (a-c) (w-u)) : LC H*P ∈ rack k l a w := by
  obtain ⟨hd,hp⟩ := in_rack.mp hP
  refine in_rack.mpr ⟨Polynomial.natDegree_C_mul_le _ _ |>.trans hd,fun i => ?_⟩
  rw [Polynomial.coeff_C_mul]
  have he := mul_box hh (hp i)
  rwa [Nat.add_sub_of_le hc,Nat.add_sub_of_le hu] at he

end Aster71.Banner
end
end

/- AsterBannerLoss71 -/
section
/-! A closed sum for the dimensions removed by the translated-label powers. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}

open Biv

def lost (l a w b : ℕ) :=
  if b≤a then (l-b+1)*sizeBox (a-b) w else 0

theorem lost_eq (hj : j < l) (a w : ℕ) :
    lost l a w (j+1) =
      ∑ x ∈ sheets w,(l-j)*(a-prefixDegree x-j) := by
  unfold lost
  split
  · rename_i ha
    rw [size_sheet,mul_sum]
    refine sum_congr rfl fun x _ => congrArg₂ Nat.mul (by omega) (by omega)
  symm
  refine sum_eq_zero fun x _ => ?_
  rw [show a-prefixDegree x-j=0 by omega,mul_zero]

theorem sum_choose2 (n : ℕ) : ∑ i ∈ range (n+1),i=(n+1).choose 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.choose_succ_succ' (n+1) 1,Nat.choose_one_right,add_comm]

theorem row_weight (hn : n≤l) (hb : n≤b) :
    (∑ j ∈ range b,(l-j)*(n-j))+(n+2).choose 3 =
      (l+1)*∑ i ∈ range (n+1),i := by
  induction n generalizing b l with
  | zero => simp
  | succ n ih =>
    cases b with
    | zero => omega
    | succ b =>
      cases l with
      | zero => omega
      | succ l =>
        have hh := ih (l:=l) (b:=b) (by omega) (by omega)
        rw [sum_range_succ',Nat.sub_zero,Nat.sub_zero]
        simp only [Nat.succ_sub_succ_eq_sub]
        rw [show n+1+2=n+2+1 by omega,Nat.choose_succ_succ',
          show (n+2).choose 2 = ∑ i ∈ range (n+2),i from (sum_choose2 _).symm,
          sum_range_succ (n:=n+1)]
        calc
          _ = ((∑ j ∈ range b,(l-j)*(n-j))+(n+2).choose 3)+
            ((l+1)*(n+1)+(∑ i ∈ range (n+1),i)+(n+1)) := by ring
          _ = _ := by rw [hh];ring

end Aster71.Banner
end
end

/- AsterBannerTail71 -/
section
/-! The full pole map is finite rank, with an exact recurrence over the contact depth. -/
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 1190
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

theorem tail_finite (hn : D≠0) (ih : Module.Finite k (poleImage D l a w b)) :
    Module.Finite k (poleTail D l a w (b+1)) := by
  have hs := @shift_finite k _ (Labels k) _ _ (rack k l a w) (atPole D (b+1)) (atPole D b)
  have hh := hs (LinearMap.mulLeft k (LC (cc D)))
  have hp := hh (fun x => pole_shift (b:=b) (P:=x) hn)
  have ht := hp ih
  exact ht

theorem tail_rank (hn : D≠0) (l a w b : ℕ) :
    finrank k (poleTail D l a w (b+1))=finrank k (poleImage D l a w b) := by
  have hs := @shift_rank k _ (Labels k) _ _ (rack k l a w) (atPole D (b+1)) (atPole D b)
  have hh := hs (LinearMap.mulLeft k (LC (cc D)))
  have hp := hh (fun x => pole_shift (b:=b) (P:=x) hn)
  exact hp

end Aster71.Banner
end
end

/- AsterBannerRank71 -/
section
/-! The full pole map is finite rank, with an exact recurrence over the contact depth. -/
set_option maxHeartbeats 120000
set_option synthInstance.maxHeartbeats 1190
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

theorem pole_initial (D : Polynomial k) (l a w : ℕ) : poleImage D l a w 0=⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨P,hP,rfl⟩
  rw [Submodule.mem_bot,pole_eq_zero,pole_zero]
  exact Submodule.mem_top

theorem pole_finite (hD : 0<D.natDegree) (l a w b : ℕ) :
    Module.Finite k (poleImage D l a w b) := by
  induction b with
  | zero => rw [pole_initial];infer_instance
  | succ b ih =>
    have hn : D≠0 := Polynomial.ne_zero_of_natDegree_gt hD
    have ht : Module.Finite k (poleTail D l a w (b+1)) :=
      tail_finite hn ih
    rw [pole_sum hD]
    exact finite_sup (poleHead D l a w (b+1)) (poleTail D l a w (b+1)) head_finite ht

theorem step_rank (hD : 0<D.natDegree) (l a w b : ℕ) :
    finrank k (poleImage D l a w (b+1))=
      finrank k (poleHead D l a w (b+1))+finrank k (poleImage D l a w b) := by
  have hn := Polynomial.ne_zero_of_natDegree_gt hD
  have hi := pole_finite hD l a w b
  have ht : Module.Finite k (poleTail D l a w (b+1)) :=
    tail_finite hn hi
  rw [pole_sum hD]
  have he := @add_dim k _ _ _ _ (poleHead D l a w (b+1)) (poleTail D l a w (b+1))
    head_finite ht (pole_split hD l a w (b+1))
  rw [he]
  exact congrArg (finrank k (poleHead D l a w (b+1)) + ·) (tail_rank hn l a w b)

theorem head_rank (hD : 0<D.natDegree) (hl : b≤l) (a w : ℕ) :
    finrank k (poleHead D l a w b)+D.natDegree*lost l a w b =
      D.natDegree*((l+1)*sizeBox a w) := by
  have hr := image_kernel (M:=Labels k) (slab k l a w D.natDegree) (atPole D b)
  have hh : Function.Injective (LinearMap.mulLeft k (tangent k ^ b)) :=
    fun _ _ h => mul_left_cancel₀ (pow_ne_zero _ (tangent_ne k)) h
  rw [residue_kernel hD hl,inj_map_dim (k:=k) (M:=Labels k) (N:=Labels k) (remainderBox k l a w D.natDegree b) (f:=LinearMap.mulLeft k (tangent k^b)) hh,slab_dim] at hr
  change finrank k (poleHead D l a w b)+finrank k (remainderBox k l a w D.natDegree b)=_ at hr
  rw [mul_left_comm D.natDegree,←hr]
  apply congrArg (Nat.add _)
  rw [lost,remainderBox]
  by_cases hh : b≤a
  · rw [ite_eq_left hh,ite_eq_left hh,slab_dim];ring
  rw [ite_eq_right hh,ite_eq_right hh,mul_zero,finrank_bot]

end Aster71.Banner
end
end

/- AsterBannerSeries71 -/
section
/-! The local deficit sums to a linear term in the two jet weights and a fixed correction. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}

open Biv

theorem loss_total (hw : w≤a) (ha : a≤b) (hb : b≤l) :
    (∑ j ∈ range b,lost l a w (j+1))+poleBox a w+(l+1)*derBox a w =
      (l+1)*degBox a w := by
  have hq : ∑ j ∈ range b,lost l a w (j+1) =
      ∑ x ∈ sheets w,∑ j ∈ range b,(l-j)*(a-prefixDegree x-j) := by
    rw [sum_comm (s:=sheets w)]
    exact sum_congr rfl fun j hj => lost_eq ((mem_range.mp hj).trans_le hb) a w
  rw [hq,poleBox,der_sheet,deg_sheet,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  have hp := (prefix_le hx).trans hw
  have hn : a-prefixDegree x≤b := by omega
  rw [row_weight (hn.trans hb) hn,show a+1-prefixDegree x=a-prefixDegree x+1 by omega,
    sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_add]

end Aster71.Banner
end
end

/- AsterBannerTally71 -/
section
/-! Exact pole rank with the cubic deficit separated. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

theorem depth_rank (hD : 0<D.natDegree) (hb : b≤l) (a w : ℕ) :
    finrank k (poleImage D l a w b)+D.natDegree*(∑ j ∈ range b,lost l a w (j+1))=
      D.natDegree*(b*((l+1)*sizeBox a w)) := by
  induction b with
  | zero => rw [pole_initial,finrank_bot,sum_range_zero,zero_mul,mul_zero,zero_add]
  | succ b ih =>
    rw [step_rank hD,sum_range_succ,mul_add,add_comm (D.natDegree * _),add_add_add_comm,
      head_rank hD hb,ih (by omega)]
    ring

theorem full_rank (hD : 0<D.natDegree) (hw : w≤a) (ha : a≤b) (hb : b≤l) :
    finrank k (poleImage D l a w b)+D.natDegree*((l+1)*degBox a w)=
      D.natDegree*((l+1)*(b*sizeBox a w+derBox a w)+poleBox a w) := by
  rw [←loss_total hw ha hb,mul_add,mul_add,←add_assoc,←add_assoc,depth_rank hD hb]
  ring

end Aster71.Banner
end
end

/- AsterContactDerivative71 -/
section
/-! Contact loss under differentiation in the top jet is at most one, even at singular points. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

theorem partial_tube_var (α β : k) (i : Coord) :
    6*lineX α*tube α β (pderiv 3 (xx i)) =
      lineX α*pderiv 2 (tube α β (xx i)) - pderiv 3 (tube α β (xx i)) := by
  have h₂ (j : Coord) : pderiv j (2:Form k)=0 := by rw [←map_ofNat cc,pderiv_C]
  have h₆ (j : Coord) : pderiv j (6:Form k)=0 := by rw [←map_ofNat cc,pderiv_C]
  fin_cases i <;> simp [tube_X,lead,lineX,pderiv_X,h₂,h₆] <;> ring

theorem partial_tube (α β : k) (F : Form k) :
    6*lineX α*tube α β (pderiv 3 F) =
      lineX α*pderiv 2 (tube α β F) - pderiv 3 (tube α β F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add F G hf hg =>
    simp only [map_add]
    linear_combination hf + hg
  | mul_X F i hf =>
    simp only [map_mul,pderiv_mul,map_add]
    linear_combination tube α β (xx i)*hf + tube α β F*partial_tube_var α β i

theorem partial_local (i : Coord) (hh : lineX α^m ∣ F) :
    lineX α^m ∣ pderiv i F := by
  obtain ⟨G,rfl⟩ := hh
  rw [lineX,←map_pow,pderiv_C_mul]
  exact dvd_mul_right ..

theorem partial_drop [CharP k 2130706433] (hh : lineX α^m ∣ tube α β F) :
    lineX α^(m-1) ∣ tube α β (pderiv 3 F) := by
  have h : lineX α^m ∣ 6*lineX α*tube α β (pderiv 3 F) := by
    rw [partial_tube]
    exact dvd_sub (dvd_mul_of_dvd_right (partial_local 2 hh) _) (partial_local 3 hh)
  have h₆ := six_unit (cc)
  rw [mul_assoc] at h
  apply cancel_line
  rw [pow_one]
  obtain ⟨q,hq⟩ := h₆.exists_left_inv
  have ht := dvd_mul_of_dvd_right h q
  rwa [←mul_assoc,hq,one_mul] at ht

end Aster71.Contact
end
end

/- AsterOrbitLine71 -/
section
/-! A four-parameter perturbation using the chosen hit locator and its first three derivatives. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {M : Type} [CommRing M] {T : M} {v₁ : Coord → M}

def arc (v₁ x : Coord → M) : Coord → M :=
  (fun i => x 0*v₁ i)+(fun i => x 1*tick v₁ i)+
    (fun i => x 2*tick (tick v₁) i)+(fun i => x 3*tick (tick (tick v₁)) i)

theorem moves.arc (h : moves T 0 v₁) (x : Coord → M) : moves T 0 (arc v₁ x) := by
  simpa only [mul_zero,zero_add,Contact.arc] using (((h.scale (x 0)).add (h.shift.scale (x 1))).add
    (h.shift.shift.scale (x 2))).add (h.shift.shift.shift.scale (x 3))

theorem arc_eq (v₁ x : Coord → M) : arc v₁ x =
    ![x 0*v₁ 0,x 0*v₁ 1+x 1*v₁ 0,x 0*v₁ 2+2*x 1*v₁ 1+2*x 2*v₁ 0,
      x 0*v₁ 3+3*x 1*v₁ 2+6*x 2*v₁ 1+6*x 3*v₁ 0] := by
  ext i : 1
  fin_cases i <;> simp [arc,tick] <;> ring

def perturb (P Z₀ : Polynomial k) : Coord → Form k :=
  (fun i => cc (state P i)) + arc (fun i => cc (state Z₀ i)) xx

theorem perturb_moves {P Z₀ : Polynomial k} (hp : P.eval α = β) (hz : Z₀.eval α = 0) :
    moves (lineX α) (cc (Polynomial.C β)) (perturb P Z₀) := by
  have hh := (state_moves α P).map cc
  have he := (state_moves α Z₀).map cc
  rw [hp] at hh
  rw [hz,map_zero,map_zero] at he
  simpa only [add_zero,lineX,perturb] using hh.add (he.arc xx)

theorem perturb_pass [CharP k 2130706433] {P Z₀ : Polynomial k}
    (hp : P.eval α = β) (hz : Z₀.eval α = 0)
    (he : lineX α^m ∣ tube α β F) :
    lineX α^m ∣ aeval (perturb P Z₀) F :=
  (perturb_moves hp hz).passes cc he

end Aster71.Contact
end
end

/- AsterUndoArc71 -/
section
/-! The triangular parametrization covers every tuple in an ideal once the zeroth locator component is a unit. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {M : Type} [CommRing M] {v₀ v₁ : Coord → M} {J : Ideal M}

theorem solve_step {u b r : M} (hu : IsUnit u) (hb : b ∈ J) (hr : r ∈ J) :
    ∃ x ∈ J,b+u*x=r := by
  obtain ⟨t,he⟩ := hu.exists_right_inv
  refine ⟨t*(r-b),Ideal.mul_mem_left _ _ (Ideal.sub_mem J hr hb),?_⟩
  rw [←mul_assoc,he,one_mul]
  ring

theorem undo_arc (h₀ : IsUnit (v₀ 0)) (h₂ : IsUnit (2:M)) (h₆ : IsUnit (6:M))
    (hv : ∀ i,v₁ i ∈ J) : ∃ x : Coord → M,(∀ i,x i ∈ J) ∧ arc v₀ x = v₁ := by
  obtain ⟨x,hx,ex⟩ := solve_step h₀ (J.zero_mem) (hv 0)
  have hxi (i) := Ideal.mul_mem_right (v₀ i) J hx
  obtain ⟨y,hy,ey⟩ := solve_step h₀ (hxi 1) (hv 1)
  have hyi (n : M) (i) := Ideal.mul_mem_right (v₀ i) J (Ideal.mul_mem_left J n hy)
  obtain ⟨z,hz,ez⟩ := solve_step (h₂.mul h₀) (J.add_mem (hxi 2) (hyi 2 1)) (hv 2)
  have hzi := Ideal.mul_mem_right (v₀ 1) J (Ideal.mul_mem_left J 6 hz)
  obtain ⟨w,hw,ew⟩ := solve_step (h₆.mul h₀)
    (J.add_mem (J.add_mem (hxi 3) (hyi 3 2)) hzi) (hv 3)
  refine ⟨![x,y,z,w],?_,?_⟩
  · intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
    exact hw
  rw [arc_eq]
  ext i : 1
  fin_cases i <;> simp
  · linear_combination ex
  · linear_combination ey
  · linear_combination ez
  linear_combination ew

end Aster71.Contact
end
end

/- AsterAroundArc71 -/
section
/-! Recover ordinary Taylor coefficients over the rational function field by a linear reparametrization. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

def point (E : Type) [Field E] [Algebra (Polynomial k) E] (P : Polynomial k) : Coord → E :=
  fun i => algebraMap (Polynomial k) E (state P i)

theorem arc_map {U V : Type} [CommRing U] [CommRing V]
    (φ : U →+* V) (f g : Coord → U) (i : Coord) :
    φ (arc f g i) = arc (φ ∘ f) (φ ∘ g) i := by
  rw [arc_eq,arc_eq]
  fin_cases i <;> simp [map_ofNat]

theorem arrange {P Z₀ : Polynomial k} (y : Coord → MvPolynomial Coord E)
    (hy : arc (fun i => CE (point E Z₀ i)) y = XE) (F : Form k) :
    aeval y (toE (aeval (perturb P Z₀) F)) = around (point E P) (toE F) := by
  induction F using MvPolynomial.induction_on with
  | C p => simp [around]
  | add P Q hp hq => simp only [map_add,hp,hq]
  | mul_X Q i hq =>
    simp only [map_mul,hq,map_X,aeval_X]
    congr 1
    rw [perturb,Pi.add_apply,map_add,map_add,map_C,aeval_C,algebraMap_eq,
      arc_map,←AlgHom.coe_toRingHom,arc_map]
    have hC : ((aeval y : MvPolynomial Coord E →ₐ[E] MvPolynomial Coord E) : MvPolynomial Coord E →+* MvPolynomial Coord E) ∘ (toE ∘ fun i => cc (state Z₀ i)) =
        (fun i => CE (point E Z₀ i)) := by
      ext i : 1
      simp [point]
    have hX : ((aeval y : MvPolynomial Coord E →ₐ[E] MvPolynomial Coord E) : MvPolynomial Coord E →+* MvPolynomial Coord E) ∘ (toE ∘ xx) = y := by
      ext i : 1
      simp
    rw [hC,hX,hy,around,aeval_X]
    rfl

theorem inverse [CharP k 2130706433] {Z₀ : Polynomial k} (hz : Z₀ ≠ 0) :
    ∃ y : Coord → MvPolynomial Coord E, (∀ i,y i ∈ idealOfVars Coord E) ∧
      arc (fun i => CE (point E Z₀ i)) y = XE := by
  refine undo_arc ?_ ?_ (six_unit ((CE).comp ν)) ?_
  · exact (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff ν (IsFractionRing.injective ..)).mpr hz)).map CE
  · have hh : (2:k) ≠ 0 := by
      simpa using (CharP.cast_eq_zero_iff k 2130706433 2).not.mpr (by decide)
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr hh).map (((CE).comp ν).comp Polynomial.C)
  exact fun i => Ideal.subset_span ⟨i,rfl⟩

end Aster71.Contact
end
end

/- AsterTiltBound71 -/
section
/-! Signed coefficient heights after introducing the four locator parameters. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def TiltBound (g h : ℕ) (F : Form k) :=
  ∀ x : Shape, (F.coeff x).natDegree ≤ h + g*x.degree

variable {g : ℕ}

theorem TiltBound.mono (hf : TiltBound g h F) (hh : h ≤ m) :
    TiltBound g m F := fun x => (hf x).trans (Nat.add_le_add_right hh _)

theorem TiltBound.add (hf : TiltBound g h F) (ht : TiltBound g h G) :
    TiltBound g h (F+G) := by
  intro x
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
  exact Polynomial.natDegree_add_le_of_degree_le (hf x) (ht x)

theorem TiltBound.mul (hf : TiltBound g h F) (ht : TiltBound g m G) :
    TiltBound g (h+m) (F*G) := by
  intro x
  rw [MvPolynomial.coeff_mul]
  apply Polynomial.natDegree_sum_le_of_forall_le
  rintro ⟨i,j⟩ hij
  have he : i+j=x := mem_antidiagonal.mp hij
  subst x
  rw [map_add,mul_add]
  exact Polynomial.natDegree_mul_le.trans ((Nat.add_le_add (hf i) (ht j)).trans (by omega))

theorem TiltBound.const {P : Polynomial k} (hp : P.natDegree ≤ h) (g : ℕ) :
    TiltBound g h (cc P) := by
  intro x
  rw [MvPolynomial.coeff_C]
  split
  · exact hp.trans (Nat.le_add_right ..)
  simp

theorem TiltBound.num (g r : ℕ) : TiltBound g 0 (r : Form k) := by
  simpa only [map_natCast] using TiltBound.const
    (P:=Polynomial.C (r:k)) (show (Polynomial.C (r:k)).natDegree ≤ 0 by simp) g

theorem TiltBound.pow (hf : TiltBound g h F) (n : ℕ) :
    TiltBound g (h*n) (F^n) := by
  induction n with
  | zero => simpa only [pow_zero,mul_zero,Nat.cast_one] using TiltBound.num (k:=k) g 1
  | succ n ih =>
    rw [pow_succ,mul_add,mul_one]
    exact ih.mul hf

theorem TiltBound.sum {ι : Type} {s : Finset ι} {f : ι → Form k}
    (hf : ∀ i ∈ s, TiltBound g h (f i)) :
    TiltBound g h (∑ i ∈ s,f i) := by
  intro x
  rw [MvPolynomial.coeff_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  exact fun i hi => hf i hi x

theorem TiltBound.coord {P : Polynomial k} (hp : P.natDegree ≤ h+g) (i : Coord) :
    TiltBound g h (xx i*cc P) := by
  intro x
  rw [mul_comm,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_X]
  split
  · rename_i he
    rw [←he,mul_one,Finsupp.degree_single,mul_one]
    exact hp
  simp

end Aster71.Contact
end
end

/- AsterArcHeight71 -/
section
/-! Control the extra height from the locator independently on each homogeneous part. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {g : ℕ} {P Z₀ : Polynomial k}

theorem state_deg (hp : P.natDegree ≤ d) (i : Coord) : (state P i).natDegree ≤ d := by
  have ht {Q : Polynomial k} (hq : Q.natDegree ≤ d) :
      (Polynomial.derivative Q).natDegree ≤ d :=
    (Polynomial.natDegree_derivative_le _).trans ((Nat.sub_le ..).trans hq)
  fin_cases i
  · exact hp
  · exact ht hp
  · exact ht (ht hp)
  · exact ht (ht (ht hp))

theorem TiltBound.scale (hf : TiltBound g h F) (m : ℕ) :
    TiltBound g h ((m:Form k)*F) := by
  simpa only [zero_add] using (TiltBound.num g m).mul hf

theorem perturb_height (hp : P.natDegree ≤ d) (hz : Z₀.natDegree ≤ d+g) (i : Coord) :
    TiltBound g d (perturb P Z₀ i) := by
  have hl (i j : Coord) := TiltBound.coord (state_deg hz j) i
  rw [perturb,Pi.add_apply,arc_eq]
  apply (TiltBound.const (state_deg hp i) _).add
  fin_cases i
  · exact hl 0 0
  · exact (hl 0 1).add (hl 1 0)
  · simp only [mul_assoc]
    exact_mod_cast
      ((hl 0 2).add ((hl 1 1).scale 2)).add ((hl 2 0).scale 2)
  · simp only [mul_assoc]
    exact_mod_cast
      (((hl 0 3).add ((hl 1 2).scale 3)).add ((hl 2 1).scale 6)).add ((hl 3 0).scale 6)

theorem perturb_total (hp : P.natDegree ≤ d) (hz : Z₀.natDegree ≤ d+g)
    (hf : altitude d F ≤ h) : TiltBound g h (aeval (perturb P Z₀) F) := by
  have ht := perturb_height hp hz
  rw [F.as_sum,map_sum]
  refine TiltBound.sum fun x hx => ?_
  have he := altitude_iff.mp hf x hx
  rw [deg_eq,mul_add,mul_add,mul_add,←add_assoc,←add_assoc,←add_assoc] at he
  rw [mono_eq]
  simp only [map_mul,map_pow,aeval_C,aeval_X,algebraMap_eq]
  exact (((((TiltBound.const (P:=F.coeff x) le_rfl g).mul ((ht 0).pow _)).mul
    ((ht 1).pow _)).mul ((ht 2).pow _)).mul ((ht 3).pow _)).mono he

end Aster71.Contact
end
end

/- AsterArcZero71 -/
section
/-! Divisibility at distinct pins forces the low homogeneous coefficients to vanish. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {ι : Type} {pin msg : ι → k}

variable {g : ℕ} {P : Polynomial k} {J : Finset ι}

theorem packet_dvd (hi : Function.Injective pin)
    (hF : ∀ i ∈ J, lineX (pin i)^m ∣ F) (x : Shape) :
    (locator pin J)^m ∣ F.coeff x := by
  rw [locator,←Finset.prod_pow]
  apply Finset.prod_dvd_of_coprime
  · intro i _ j _ hij
    exact (Polynomial.pairwise_coprime_X_sub_C hi hij).pow_left.pow_right
  intro i hi
  have he := hF i hi
  rw [lineX,←map_pow,C_dvd_iff_dvd_coeff] at he
  exact he x

theorem packet_zero (hi : Function.Injective pin)
    (hF : ∀ i ∈ J, lineX (pin i)^m ∣ F) (ht : TiltBound g h F)
    (hx : h+g*x.degree < J.card*m) : F.coeff x = 0 := by
  by_contra he
  have hh := Polynomial.natDegree_le_of_dvd (packet_dvd hi hF x) he
  rw [Polynomial.natDegree_pow,locator_degree,mul_comm] at hh
  exact hx.not_ge (hh.trans (ht x))

theorem perturb_zero [CharP k 2130706433] (hi : Function.Injective pin)
    (hp : P.natDegree ≤ d) (hz : J.card = d+g) (hits : ∀ i ∈ J,P.eval (pin i) = msg i)
    (hf : altitude d F ≤ h) (ha : accepts pin msg m F)
    (hx : h+g*x.degree < J.card*m) :
    (aeval (perturb P (locator pin J)) F).coeff x = 0 := by
  refine packet_zero hi (fun i hj => perturb_pass (hits i hj)
    ((locator_eval pin J hi i).mpr hj) (ha i)) ?_ hx
  exact perturb_total hp (by rw [locator_degree,hz]) hf

end Aster71.Contact
end
end

/- AsterContactOrder71 -/
section
/-! A polynomial with sufficient physical contact vanishes to the required order at every designated state. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

variable {ι : Type} {pin msg : ι → k}

variable [CharP k 2130706433] {g : ℕ} {P Z₀ : Polynomial k} {J : Finset ι}

theorem order_of_perturb (hz : Z₀ ≠ 0)
    (hf : ∀ x : Shape,x.degree < n → (aeval (perturb P Z₀) F).coeff x = 0) :
    toE F ∈ thick (point E P) n := by
  obtain ⟨y,hy,he⟩ := inverse (E:=E) hz
  change around (point E P) (toE F) ∈ idealOfVars Coord E ^ n
  rw [←arrange y he]
  refine map_origin (F:=aeval y) (fun i => by rw [aeval_X];exact hy i) ?_
  rw [mem_pow_idealOfVars_iff']
  intro x hx
  rw [coeff_map,hf x hx,map_zero]

theorem order_at (hi : Function.Injective pin)
    (hp : P.natDegree ≤ d) (hz : J.card = d+g) (hits : ∀ i ∈ J,P.eval (pin i) = msg i)
    (hf : altitude d F + g*j < m*J.card) (ha : accepts pin msg m F) :
    toE F ∈ thick (point E P) (j+1) := by
  refine order_of_perturb (locator_ne pin J) fun x hx =>
    perturb_zero hi hp hz hits le_rfl ha ?_
  rw [mul_comm J.card]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left g (Nat.le_of_lt_succ hx)) _).trans_lt hf

end Aster71.Contact
end
end

end
