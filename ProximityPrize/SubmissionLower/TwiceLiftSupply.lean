-- Adapted from the Koala 71.01 wide supply proof.
import ProximityPrize.SubmissionLower.LiftOrder
import ProximityPrize.SubmissionLower.TwiceLiftChoose
import ProximityPrize.SubmissionLower.TwiceSky103
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Atlas71.Physical.Free
open _root_.Atlas71.Physical
open _root_.Atlas71.Lift _root_.Twice.Atlas71.Lift
open Koala6971.Order2 (Source2)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData CRTLift nodeL)
open K1_13 (OrderAt)
open Koala7054.Contact (specialize mixed)
open Module Finset
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {r : I → K} {g F : Decoders} {t : Finset K} {B V : Polynomial K}
variable {a h τ C : ℕ} {w : K} {U : Submodule L Source2}
variable {A₀ B₀ : ℕ}

structure LiftDonor (A₀ B₀ : ℕ) (g : Decoders) (w : K) (t : Finset K) (h τ C : ℕ)
    (U : Submodule L Source2) : Prop where
  lo : 6 ≤ C
  cap : C ≤ τ
  hi : h ≤ 5433
  rank : fund A₀ B₀ h ≤ (finrank L (layer A₀ B₀ U h 0) : ℤ)
  contact : ∀ i < horizon h, ∀ P ∈ layer A₀ B₀ U h i, ∀ z ∈ t,
    ∀ a b m : ℕ, τ*m + C*(a+b) ≤ i →
      OrderAt (specialize (mixed a b P) (z-w)) (liftPoly (g z)) (m+1)

theorem obtain_lift (A₀ B₀ : ℕ) (c : Chord r g t B V F a w)
    (agree : ∀ z ∈ t, 178363 ≤ (marks r (g z)).card)
    (he : a+h = B.natDegree) (hlift : HasLift g w t h τ C)
    (lo : 400 ≤ h) (hi : h ≤ 5433) :
    ∃ U, LiftDonor A₀ B₀ g w t h τ C U := by
  obtain ⟨hlo,hcap,Dpole,⟨Crt⟩,hnode,hres,q,hsize,hsplit⟩ := hlift
  obtain ⟨m₀⟩ := (hsplit 0).motion
  obtain ⟨m₁⟩ := (hsplit 1).motion
  let word : I → L := fun i => algebraMap K L (r i)
  refine ⟨allowed Crt word,hlo,hcap,hi,?_,?_⟩
  · have hbound := Atlas71.Crop.Diag.physical_rank_up (by omega : 0 < h)
      (by change h < 2130706433; omega) Dpole Crt word 64489 178363 (131071+h)
      88021 28892 0 0 A₀ B₀ 4747
      (by decide) (by decide) (by decide) (by omega) (by omega)
    have hr := crop_value h hi
    rw [hr] at hbound
    change fund A₀ B₀ h ≤ (finrank L (layer A₀ B₀ (allowed Crt word) h 0) : ℤ)
    unfold fund layer allowed horizon
    rw [Nat.sub_zero]
    linarith only [hbound,show 0 ≤ ((A₀:ℤ)+1)*(B₀+1) by positivity]
  intro i ih P hP z hz u v m hm
  have hdeg : (liftPoly (g z)).natDegree ≤ 131071+h := by
    rw [liftPoly,Polynomial.natDegree_map]
    have hh := c.degree z hz
    omega
  have hit : ∀ j ∈ marks r (g z), (liftPoly (g z)).eval (nodeL j) = word j := by
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    dsimp only [liftPoly,nodeL,word]
    rw [Polynomial.eval_map_apply,hj']
  obtain ⟨ha,⟨hp,h₀⟩,h₁⟩ := hP
  exact order_motion m₀ m₁ ha (by omega) (by omega) hp hdeg (marks r (g z)) (agree z hz)
    hit (hres z hz) hnode h₀ h₁ hsize hlo hcap (ih.trans (small_height hi))
    (Nat.sub_add_cancel ih.le).le hm

open Atlas71.Multi Koala73.Geometry MvPolynomial
open Koala7000.IsolatedJet22J (BaseField p7000)
open Iris71.Geo (physicalPoint slots Ω)
open scoped Classical
variable {i m b : ℕ} {P : Source2} {z : K} {d : Fin 5 →₀ ℕ}

theorem LiftDonor.tag_support (s : LiftDonor A₀ B₀ g w t h τ C U) (hi : i < horizon h)
    (hp : P ∈ layer A₀ B₀ U h i) (hz : z ∈ t) (ht : tailSize d = m)
    (hm : τ*headSize d + C*(m+a+b) ≤ i)
    (hd : d ∈ (around (physicalPoint g w z) (entry (mixed a b P))).support) : False := by
  have hx : i < 6*p7000 := hi.trans (small_height s.hi)
  have hh : 6 ≤ C := s.lo
  induction m generalizing a b d with
  | zero =>
    have hm' : headSize d < p7000 := by
      have h₀ := Nat.mul_le_mul_right (headSize d) (hh.trans s.cap)
      omega
    exact jet_support ht rfl hm' (s.contact i hi P hp z hz a b _ (by simpa using hm)) hd
  | succ m ih =>
    have hc : m+1 < p7000 := by
      have h₀ := Nat.mul_le_mul_left C (by omega : m+1 ≤ m+1+a+b)
      have h₁ := Nat.mul_le_mul_right (m+1) hh
      omega
    unfold tailSize at ht
    by_cases hz₃ : 0 < d 3
    · have hd' := remove_support hd hz₃ (by omega)
      rw [z_mixed] at hd'
      refine ih ?_ ?_ hd'
      · simp [tailSize]; omega
      · simp [headSize] at hm ⊢
        rw [show m+(a+1)=m+1+a by omega];exact hm
    · have hd' := remove_support hd (by omega : 0 < d 4) (by omega)
      rw [v_mixed] at hd'
      refine ih ?_ ?_ hd'
      · simp [tailSize]; omega
      · simp [headSize] at hm ⊢
        rw [show m+a+(b+1)=m+1+a+b by omega];exact hm

theorem LiftDonor.level_order (s : LiftDonor A₀ B₀ g w t h τ C U) (hi : i < horizon h)
    (hp : P ∈ layer A₀ B₀ U h i) (hz : z ∈ t) :
    WOrd (loadWeights τ C) (physicalPoint g w z) (entry P) (i+1) := by
  intro d hd
  rw [weight_formula]
  by_contra! hc
  exact s.tag_support (a:=0) (b:=0) hi hp hz rfl (by simpa using Nat.le_of_lt_succ hc) hd
end Atlas71.Physical.Free

namespace Atlas71.Physical.Free
open _root_.Atlas71.Physical
open _root_.Atlas71.Lift _root_.Twice.Atlas71.Lift Atlas71.Multi Iris71.Geo
open Koala7054.Columns Koala7000.Plucker
open Koala6971.Order2 (Source2)
open K1_14 (L)
open Koala73.Slices Koala73.Slices.Orbit
open K1 (K)
open Module Finset
open scoped Classical
variable {A B h i τ C : ℕ} {U : Submodule L Source2}
variable {g : Decoders} {w : K} {t : Finset K}

theorem LiftDonor.grade (s : LiftDonor (A-1) (B-1) g w t h τ C U) (hi : i < horizon h) :
    drop (A-1) (B-1) U h i ≤ finrank Ω (liftLayers g w t h A B i τ C) := by
  obtain ⟨p,hp,li⟩ := choose_layer (A₀:=A-1) (B₀:=B-1) (U:=U) hi
  refine sections_rank slots ![A-1,B-1] (marks5 g w t) MonomialOrder.lex _ (entry ∘ p)
    (entry_independent li) (fun j => entry_box (hp j)) ?_
  rintro j _ ⟨z,hz,rfl⟩
  exact ⟨physicalPoint g w z,rfl,s.level_order hi (hp j) hz⟩
end Atlas71.Physical.Free

namespace Atlas71.Lift
open _root_.Atlas71.Lift
open _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Atlas71.Physical.Free Iris71.Geo
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Finset

theorem lift_supply {g : Decoders} {w : K} {t : Finset K} {h A B τ C : ℕ}
    (pk : Packet g w t h) (hlift : HasLift g w t h τ C) (lo : 400 ≤ h) (hi : h ≤ 5433)
    (ha : 0 < A) (_ha' : A < p7000) (hb : 0 < B) (_hb' : B < p7000) :
    ((57711357/100000000:ℚ) - 162749920/(1000000*h) -
      (12814346/100000000)*(88021/A+88021/B)) * (h*88021) * (A*B*15356474362984) ≤
      ∑ i ∈ Finset.range (horizon h), (Module.finrank Ω (liftLayers g w t h A B i τ C) : ℚ) := by
  obtain ⟨r,B₁,V,F,a,c,hc,he,_⟩ := pk
  obtain ⟨U,s⟩ := obtain_lift (A-1) (B-1) c hc he hlift lo hi
  have hx := earned h (A-1) (B-1)
  rw [Nat.sub_add_cancel ha,Nat.sub_add_cancel hb] at hx
  have he' := hx.trans s.rank
  rw [← Atlas71.Physical.Free.full_sum] at he'
  refine (estimate_rat (by omega : 0 < h) ha hb).trans ?_
  have he'' := Int.cast_le (R:=ℚ) |>.mpr he'
  rw [Int.cast_natCast,Nat.cast_sum] at he''
  exact he''.trans (sum_le_sum (fun i hi => Nat.cast_le.mpr (s.grade (mem_range.mp hi))))

end Atlas71.Lift
end
end Twice
