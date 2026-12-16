import ProximityPrize.SubmissionBinaryLower.GroupOfFourthMoveRes47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthAbFibre47
import ProximityPrize.SubmissionBinaryLower.FourthRoofDet48
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthMoveGlobal47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthMoveLoss47
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}


attribute [local irreducible] Ndom
open Family47 B6430Wall1R
namespace AbForce48
noncomputable section
set_option maxHeartbeats 2600000
variable {s : KerD45Syzygy D} {t:K[X]}
private theorem order46 (a b c δ R M κ : K[X]) (x y : K)
    (hκ : hasseDeriv 2 M = κ*M.derivative) (flat : δ.derivative=0)
    (dom : M.eval x=0) (lead : (X-C x)∣a) (mid : (X-C x)^2∣b)
    (root : (X-C x)^4 ∣ a*(C y)^4 + b*(C y)^2+c) :
    (X-C x)^3 ∣ op a κ (M*(b*R^2+c*δ^2)) ∧
    (R.eval x=δ.eval x*y → (X-C x)^7 ∣ op a κ (M*(b*R^2+c*δ^2))) := by
  let ℓ := X-C x
  have ln : ℓ ≠ 0 := X_sub_C_ne_zero _
  have mid1 : ℓ∣b := (dvd_pow_self _ (by decide : (2:ℕ)≠0)).trans mid
  have low : ℓ∣c := by
    have d := dvd_sub ((dvd_pow_self ℓ (by decide : (4:ℕ)≠0)).trans root)
      (dvd_add (dvd_mul_of_dvd_left lead ((C y)^4)) (dvd_mul_of_dvd_left mid1 ((C y)^2)))
    rwa [add_sub_cancel_left] at d
  obtain ⟨A,ha⟩ : ∃ A, a=ℓ*A := lead
  obtain ⟨B,hb⟩ : ∃ B, b=ℓ*B := mid1
  obtain ⟨G,hc⟩ : ∃ G, c=ℓ*G := low
  have mb : ℓ∣B := by
    rw [hb,pow_two] at mid
    exact (mul_dvd_mul_iff_left ln).mp mid
  have rc : ℓ^3∣A*(C y)^4+B*(C y)^2+G := by
    apply (mul_dvd_mul_iff_left ln).mp
    rw [mul_add,mul_add,← mul_assoc,← mul_assoc ℓ B,← ha,← hb,← hc,← pow_succ']
    exact root
  rw [ha,hb,hc,show M*(ℓ*B*R^2+ℓ*G*δ^2)=ℓ*(M*(B*R^2+G*δ^2)) by ring,
    B6407ZeroMiddle.op_common_factor]
  refine ⟨dvd_mul_right _ _,fun on => ?_⟩
  rw [show (7:ℕ)=3+4 by decide,pow_add]
  exact mul_dvd_mul dvd_rfl (op_local_dvd A B G δ R M κ hκ flat x y dom on
    (dvd_iff_isRoot.mp mb) rc)


def peaks (D:KerD45Data) := Finset.univ.filter fun i : I=>3≤ D.k i

theorem peaks_E (f:Twin s) : loc (peaks D)^3 ∣ f.E := by
  let S:=s
  let κ:=f.κ
  have hκ:=f.mh
  let a := D.gj 2
  let b := D.gj 1
  let c := D.gj 0
  let δ := S.p.comp (X^2)
  let G := highPlaneSites S
  let H := Ndom*(b*S.R^2+c*δ^2)
  let P := op a κ H
  let w (i : I) := (if i∈G then 4 else 0)+(if 3≤ D.k i then 3 else 0)
  have dv (i : I) (_ : i∈(Finset.univ : Finset I)) :
      (X-C (BinaryIRSProfile.domain i))^(w i) ∣ P := by
    have rb := recv47 D i
    have md := B6407HighThreeProfile.native_middle_contact (D:=D) i
    by_cases three : 3≤ D.k i
    · have ad : (X-C (BinaryIRSProfile.domain i)) ∣ a := by
        simpa only [pow_one] using (pow_dvd_pow _ (by omega : 1≤2*D.k i-5)).trans (D.pow_dvd_g2_of_k i)
      have dd := order46 a b c δ S.R Ndom κ (BinaryIRSProfile.domain i) (D.y i) hκ
        (derivative_comp_square _) (locator_root i) ad
        ((pow_dvd_pow _ (by omega : 2 ≤ 2*D.k i-3)).trans md)
        ((pow_dvd_pow _ (by omega : 4 ≤ 2*D.k i-1)).trans rb)
      by_cases good : i∈G
      · simp only [w,if_pos good,if_pos three]
        exact dd.2 (in_plane_value S (Finset.mem_filter.mp good).1)
      · simp only [w,if_neg good,if_pos three]
        exact dd.1
    by_cases good : i∈G
    · obtain ⟨on,high⟩ := Finset.mem_filter.mp good
      have bd : (X-C (BinaryIRSProfile.domain i)) ∣ b := by
        simpa only [pow_one] using (pow_dvd_pow _ (by omega : 1≤2*D.k i-3)).trans md
      simp only [w,if_pos good,if_neg three]
      exact op_local_dvd a b c δ S.R Ndom κ hκ (derivative_comp_square _)
        (BinaryIRSProfile.domain i) (D.y i) (locator_root i) (in_plane_value S on)
        (dvd_iff_isRoot.mp bd) ((pow_dvd_pow _ (by omega : 3 ≤ 2*D.k i-1)).trans rb)
    · simp [w,good,three]

  have he : (∏ i : I, (X-C (BinaryIRSProfile.domain i))^w i) =
      (loc G)^4*(loc (peaks D))^3 := by
    have gfil : Finset.univ.filter (fun i => i∈G) = G := by ext; simp
    simp only [w,pow_add,Finset.prod_mul_distrib]
    have pi (x : K[X]) (h : Prop) [Decidable h] (k : ℕ) :
        x ^ (if h then k else 0) = (if h then x^k else 1) := by split <;> simp
    simp only [pi]
    rw [← Finset.prod_filter, ← Finset.prod_filter, gfil, Finset.prod_pow, Finset.prod_pow]
    rfl
  apply (mul_dvd_mul_iff_left (pow_ne_zero 4 (loc_nonzero G))).mp
  change _ ∣ loc (highPlaneSites s)^4*f.E
  rw [←f.oe,←he]
  apply Finset.prod_dvd_of_coprime
  · intro i _ j _ hij
    apply IsCoprime.pow
    let x := BinaryIRSProfile.domain i
    let y := BinaryIRSProfile.domain j
    have hn : y-x≠0 := sub_ne_zero.mpr (fun h => hij (BinaryIRSProfile.domain.injective h.symm))
    refine ⟨C (y-x)⁻¹, -C (y-x)⁻¹, ?_⟩
    change C (y-x)⁻¹*(X-C x)+ -C (y-x)⁻¹*(X-C y)=1
    calc
      _ = C (y-x)⁻¹*C (y-x) := by rw [map_sub]; ring
      _ = 1 := by rw [← map_mul,inv_mul_cancel₀ hn,map_one]
  exact dv
theorem peaks_Q (S : KerD45Syzygy D) :
    (loc (off S) * loc (highPlaneSites S))^4 * (loc (off S))^4 *loc (peaks D)^8 ∣ S.Q2.comp (X^2) := by
  let G := highPlaneSites S
  let O := off S
  let w (i : I) := (if i∈O then 8 else 0)+(if i∈G then 4 else 0)+(if 3≤ D.k i then 8 else 0)
  have he : (∏ i : I, (X-C (BinaryIRSProfile.domain i))^w i) =
      (loc O*loc G)^4*(loc O)^4*loc (peaks D)^8 := by
    have ofil : Finset.univ.filter (fun i => i∈O) = O := by ext; simp
    have gfil : Finset.univ.filter (fun i => i∈G) = G := by ext; simp
    simp only [w,pow_add,Finset.prod_mul_distrib]
    have pi (x : K[X]) (h : Prop) [Decidable h] (k : ℕ) :
        x ^ (if h then k else 0) = (if h then x^k else 1) := by split <;> simp
    simp only [pi]
    rw [← Finset.prod_filter, ← Finset.prod_filter, ← Finset.prod_filter, ofil, gfil, Finset.prod_pow, Finset.prod_pow, Finset.prod_pow]
    unfold loc peaks;ring
  rw [←he]
  apply Finset.prod_dvd_of_coprime
  · intro i _ j _ hij
    apply IsCoprime.pow
    let x := BinaryIRSProfile.domain i
    let y := BinaryIRSProfile.domain j
    have hn : y-x≠0 := sub_ne_zero.mpr (fun h => hij (BinaryIRSProfile.domain.injective h.symm))
    refine ⟨C (y-x)⁻¹, -C (y-x)⁻¹, ?_⟩
    change C (y-x)⁻¹*(X-C x)+ -C (y-x)⁻¹*(X-C y)=1
    calc
      _ = C (y-x)⁻¹*C (y-x) := by rw [map_sub]; ring
      _ = 1 := by rw [← map_mul,inv_mul_cancel₀ hn,map_one]
  intro i _
  by_cases out : i∈O
  · obtain ⟨hi,hn⟩ := (Finset.mem_filter.mp out).2
    have ng : i∉G := fun h => hn (Finset.mem_filter.mp h).1
    have no : ¬S.isU0 i := fun h => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    have d := (pow_dvd_comp_X_sq_iff _ _ _).mpr (S.pow_dvd_Q2_U1 i no)
    apply (pow_dvd_pow _ _).trans d
    simp [w,out,ng]
    split_ifs <;> omega
  by_cases inn : i∈G
  · have hi := (Finset.mem_filter.mp inn).2
    have d := (pow_dvd_comp_X_sq_iff _ _ _).mpr (S.pow_dvd_Q2_U0 i)
    apply (pow_dvd_pow _ _).trans d
    simp [w,out,inn]
    split_ifs <;> omega
  have low:D.k i<2:=by
    by_contra! h
    exact out (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h, fun hi=>inn (Finset.mem_filter.mpr ⟨hi,h⟩)⟩)
  simp [w,out,inn,show ¬3≤ D.k i by omega]


theorem peaks_C (f:Twin s) : loc (peaks D)^8 ∣ f.C0^2 := by
  obtain ⟨ab,ac,bc⟩ := native_Wronskians s
  have hh : (f.p^2+f.q*f.r)^2=(delta s)^2*s.Q2.comp (X^2) := by
    rw [add_pow_char _ _ 2,mul_pow,f.p2,f.q2,f.r2,ab,ac,bc]
    unfold delta KerD45Syzygy.Q2
    rw [add_comp,mul_comp,pow_comp]
    ring
  obtain ⟨R,e⟩:=peaks_Q s
  rw [f.ck,e] at hh
  refine ⟨R,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero
    (mul_ne_zero (delta_nonzero s) (pow_ne_zero 2 (loc_nonzero (highPlaneSites s))))
    (pow_ne_zero 4 (loc_nonzero (off s)))))
  rw [←mul_pow,hh]
  ring

theorem peaks_both (f:Twin s) : loc (peaks D)^11 ∣ f.E*f.C0^2 :=
  by rw [show (11:ℕ)=3+8 by decide,pow_add]; exact mul_dvd_mul (peaks_E f) (peaks_C f)

end
end AbForce48
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
