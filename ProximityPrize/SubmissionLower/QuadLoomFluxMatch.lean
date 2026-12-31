import ProximityPrize.SubmissionLower.QuadTensorPlait
import ProximityPrize.SubmissionLower.QuadTensorRamp
import ProximityPrize.SubmissionLower.QuadTensorTin
import ProximityPrize.SubmissionLower.QuadTensorPair
import ProximityPrize.SubmissionLower.QuadChannelPure
import Mathlib
import ProximityPrize.SubmissionLower.QuadFreezeBudget
import Mathlib.Algebra.Polynomial.Derivative
import ProximityPrize.SubmissionLower.QuadPivotLead
import ProximityPrize.SubmissionLower.QuadArrowDPair
import ProximityPrize.SubmissionLower.QuadReliefGrade
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.Tactic
import ProximityPrize.SubmissionLower.QuadFreezeKernel
import ProximityPrize.SubmissionLower.QuadFreezeExact
import ProximityPrize.SubmissionLower.QuadAngleCertDegree
import Mathlib.RingTheory.Polynomial.ContentIdeal
import ProximityPrize.SubmissionLower.QuadTensorRock
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Aster71.Plane.Cramer.Tensor
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Polynomial Finset Koala29.Contact.Syl
open scoped Classical
variable {K : Type} [Field K] {P Q L «Z» : K[X][X]} {a b : K}
  {d u r q w z v H N t s : ℕ} {F G E : K[X]}
variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}
set_option maxHeartbeats 1900000
set_option maxRecDepth 24000
def bayBill (I : Finset ι) (μ : ι→ℕ) (H N : ℕ) :=
  (∑i∈I,bay (μ i)) + 84*(7*N) ≤ 162*N + 84*H

theorem bay_budget (hQ : Q.natDegree=6)
    (he : ((6:ℕ):K)≠0) (hF : F*G≠0)
    (hfree : IsRelPrime Q Q.derivative) (hrel : IsRelPrime Q L)
    (hH : 7*N≤H)
    (hB : weighted (C (F*G)*Q) N (H-N))
    (hD : weighted (Q*L) N (H+G.natDegree))
    (hL : Q*L≠0) (hl : (Q*L).natDegree≤7)
    (hi : Set.InjOn site ↑I) (hg : ∀i∈I,G.eval (site i)≠0)
    (hμ : ∀i∈I,μ i≤8)
    (hc : gates I site value μ P (C (F*G)*Q))
    (hm : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*L)) (μ i)) :
    bayBill I μ H N := by
  obtain ⟨hprim,hdisc,_⟩ := simple_axis (by decide : 2≤6) hQ he hfree
  have hq₀ := left_ne_zero_of_mul hL
  have hl₀ := right_ne_zero_of_mul hL
  rw [natDegree_mul hq₀ hl₀,hQ] at hl
  have hl' : L.natDegree≤1 := by omega
  have hr := Koala29.Contact.resultant_ne_of_isRelPrime (by omega : 0<Q.natDegree) hl' hrel
  rw [hQ] at hr
  have hn : bayTest Q L F≠0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hdisc) (pow_ne_zero _ hr))
      (pow_ne_zero _ (left_ne_zero_of_mul hF))
  have hfee : (∑i∈I,bay (μ i)) ≤ (bayTest Q L F).natDegree :=
    charge_length hn hi (fun i h => bay_order hQ hl' hprim he hF
      (hg i h) (hμ i h) (hc i h).2.1 (hm i h) (vertical_contact (hc i h).2.2))
  rw [bayTest,natDegree_mul (mul_ne_zero (pow_ne_zero _ hdisc) (pow_ne_zero _ hr))
    (pow_ne_zero _ (left_ne_zero_of_mul hF)),natDegree_mul (pow_ne_zero _ hdisc) (pow_ne_zero _ hr),
    natDegree_pow,natDegree_pow,natDegree_pow] at hfee
  have h₁ := crest_weighted_iff.mpr hB
  have h₂ := crest_weighted_iff.mpr hD
  rw [crest_mul (C_ne_zero.mpr hF) hq₀] at h₁
  rw [crest_mul hq₀ hl₀] at h₂
  have h₃ := crest_scalar N hF
  rw [natDegree_mul (left_ne_zero_of_mul hF) (right_ne_zero_of_mul hF)] at h₃
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hq₀)
  rw [hQ] at hx
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hH
  have hw := crest_weighted_iff.mp hx.le
  have hlw : weighted L N (1*N+(z+G.natDegree-x)) := crest_weighted_iff.mp (by omega)
  have h₅ := degree_resultant hw hlw
  have h₆ := polarDisc_height (e:=5) hw
  rw [show 5+1=6 by decide] at h₆
  unfold bayBill
  omega

end Aster71.Plane.Cramer.Tensor
end
noncomputable section
namespace Aster71.Plane.Cramer.Sieve
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open MvPolynomial Finset Module
open scoped Classical
variable {k ι κ : Type} [Field k]
variable {Γ : Finset ι} {g : ι → Polynomial k} {S T : ι → k}
  {I : Finset κ} {site value : κ → k} {F : Aster71.Plane.Cramer.Poly k} {μ : κ → ℕ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
section
private theorem wave_fee71 (u:ℕ) (hu:u≤8) :
    toll 548 222 10266 (820-u) + toll 222 222 10266 (168-u) ≤
      (toll 222 222 10266 (494-u) + toll 548 222 10266 (494-u)) + toll 548 222 10266 (168-u) + 31342289929*Tensor.bay (u) + 2219770670810179 := by
  interval_cases u <;> decide +kernel

theorem Data.no_bay (h : Data Γ g S T I site value F 7 1 132162 μ)
    (hc : Cuts Γ g S T F 555 223 10267)
    (hit : ∀ z∈Γ,178305≤(I.filter fun i => (g z).eval (site i)=value i).card)
    (hsize : I.card≤262144) (hμ : ∀ i∈I, μ i≤8)
    (hh : 925134≤altitude 132162 F)
    (hf : (∑ i∈I, Tensor.bay (μ i))+77711256 ≤ 21410244+84*altitude 132162 F) : False := by
  have w : Room 7 1 229 223 10267 := ⟨by decide,by decide,by decide,by decide,by decide⟩
  have ht := h.trim (p:=326) w hc hit 168 326 (Trim.zero_bonus h w hc _ _)
  have hq := Finset.sum_le_sum (s:=I) (fun i hi => wave_fee71 (μ i) (hμ i hi))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    ←Finset.mul_sum] at hq
  change altitude 132162 F*2632752354064 + 51496572859435342464 +
    (326*I.card+29955240)*165829982192 + I.card*5159097974155776 +
    (∑ i∈I, (toll 222 222 10266 (494-μ i) + toll 548 222 10266 (494-μ i))) + 0 + I.card*152128527736016 + (∑ i∈I, toll 548 222 10266 (168-μ i)) ≤
    56444397139996766208 + I.card*955414754542080 + 326*I.card*201693610246 +
    I.card*1941324504426096 + (∑ i∈I, toll 548 222 10266 (820-μ i)) + I.card*189826836157280 + (∑ i∈I, toll 222 222 10266 (168-μ i)) at ht
  omega

end
section
private theorem hall_fee71 (u:ℕ) (hu:u≤8) :
    toll 796 246 10212 (1296-u) + toll 250 246 10212 (204-u) ≤
      (toll 250 246 10212 (750-u) + toll 796 246 10212 (750-u)) + toll 796 246 10212 (204-u) + 329771854630*Tensor.scar (u) + 7273365582764450 := by
  interval_cases u <;> decide +kernel

theorem Data.no_scar (h : Data Γ g S T I site value F 7 1 132162 μ)
    (hc : Cuts Γ g S T F 803 247 10213)
    (hit : ∀ z∈Γ,178305≤(I.filter fun i => (g z).eval (site i)=value i).card)
    (hsize : I.card≤262144) (hμ : ∀ i∈I, μ i≤8)
    (hh : 925134≤altitude 132162 F)
    (hf : (∑ i∈I, Tensor.scar (μ i))+9251340 ≤ 3436212+10*altitude 132162 F) : False := by
  have w : Room 7 1 257 247 10213 := ⟨by decide,by decide,by decide,by decide,by decide⟩
  have ht := h.trim (p:=546) w hc hit 204 546 (Trim.zero_bonus h w hc _ _)
  have hq := Finset.sum_le_sum (s:=I) (fun i hi => hall_fee71 (μ i) (hμ i hi))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    ←Finset.mul_sum] at hq
  change altitude 132162 F*3297718546304 + 72627496599685170780 +
    (546*I.card+36374220)*182172705072 + I.card*14728064051706592 +
    (∑ i∈I, (toll 250 246 10212 (750-μ i) + toll 796 246 10212 (750-μ i))) + 0 + I.card*245301870089576 + (∑ i∈I, toll 796 246 10212 (204-μ i)) ≤
    78735119390757146496 + I.card*2014171405415392 + 546*I.card*241889415762 +
    I.card*5353215633711468 + (∑ i∈I, toll 796 246 10212 (1296-μ i)) + I.card*309267875671628 + (∑ i∈I, toll 250 246 10212 (204-μ i)) at ht
  omega

end
end Aster71.Plane.Cramer.Sieve
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Polynomial Finset Freeze Cramer Cramer.Sieve
open MvPolynomial (degreeOf)
open scoped Classical
open Tensor (fixedPlane angular)
variable {k : Type} [Field k] [CharP k 2130706433] [Infinite k]
variable {κ : Type} {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    {I : Finset κ} {site value : κ → k} {A B : Form k} {d e : ℕ}
    {P₀ : k[X][X]} {U : (Frozen k)[X]} {L : (Frozen k)[X][X]}
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
section
def fiveAngle {L : Type} [Field L] (P D : L[X][X]) : Prop := (gcd P D).natDegree = 5

theorem Firm.no_angle_five (h : Firm Γ g S T I site value A B)
    (hd : 7=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hp : (fixedPlane k P₀).natDegree=6) (hf : (fixedPlane k P₀).IsPrimitive)
    (hB : polar k B=C U*fixedPlane k P₀)
    (hn : fiveAngle (fixedPlane k P₀) (angular k A B 6)) : False := by
  have hU := (map_ne_zero_iff _ (polar_injective k)).mpr h.live
  rw [hB] at hU
  have hb : (polar k B).natDegree+1=7 := by
    rw [hB,natDegree_mul (left_ne_zero_of_mul hU) (right_ne_zero_of_mul hU),
      natDegree_C,zero_add,hp]
  have hv : (fixedPlane k P₀ : (Frozen k)[X][X]) ∣ (polar k B : (Frozen k)[X][X]) := by rw [hB];exact dvd_mul_left (fixedPlane k P₀) (C U)
  have hk := h.simple_all hd Dp Dp hb hv hf
  obtain ⟨Q,R,hP,hq,hQ,hn'⟩ := Tensor.split_quantity hk hn
  have hp' := right_ne_zero_of_mul hU
  rw [hP] at hp'
  have hr : R.natDegree=1 := by
    have h₂ := hp
    rw [hP,natDegree_mul (left_ne_zero_of_mul hp') (right_ne_zero_of_mul hp'),hq] at h₂
    omega
  have hks : IsRelPrime Q Q.derivative := by
    rw [hP,mul_comm Q R] at hk
    exact Tensor.relay_simple hk
  have he : ((5:ℕ):Frozen k)≠0 := Tensor.small_degree Dp Dp
  obtain ⟨hfq,hdisc,_⟩ := Tensor.simple_axis (by decide : 2≤5) hq he hks
  have hfr : R.IsPrimitive := fun f h => hf _ (h.trans
    (show R∣fixedPlane k P₀ by rw [hP];exact dvd_mul_left R Q))
  have hu' := C_ne_zero.mp (left_ne_zero_of_mul hU)
  obtain ⟨F,G,rfl,hg⟩ := Tensor.extract_constants U hu'
  obtain ⟨μ,hμ⟩ := tube_powers site value (law_ne (A:=A) h.live)
  have hs := (contact_budget (value:=value) (μ:=μ) h.reduced h.live hd h.sites
    (fun i _ => (hμ i).1)).2
  have hh := (resultant_altitude h.live hd 132162).2
  have ha : (polar k A).natDegree≤7 := by rw [polar_natDegree];omega
  obtain ⟨h₃,h₄⟩ := polar_weights A B 132162
  have hi : Set.InjOn (fun i => Aster71.Plane.Cramer.incl k (site i)) ↑I :=
    fun _ ha _ hb hxy => h.sites ha hb ((Aster71.Plane.Cramer.incl k).injective hxy)
  obtain ⟨«Z»,V,hz,hZ,hW,hM⟩ := Tensor.angle_normal (value:=value) (μ:=μ) (I:=I)
    (site:=site) ha hB 6 132162 (fun i _ => (hμ i).1)
  obtain ⟨E,rfl,hE,hrel⟩ := Tensor.extract_angle hfq (by omega : 0<R.natDegree) hz hQ hn'
  have hc : Tensor.gates I (fun i => Aster71.Plane.Cramer.incl k (site i)) (fun i => Aster71.Plane.Cramer.incl k (value i)) μ
      (polar k A) (polar k B) := fun i _ => center_contact_pow (hμ i).1
  rw [hB,hP] at hc h₄
  have hu := Tensor.scalar_places hu' h.sites (fun i _ => hg _)
  rw [←natDegree_map (Aster71.Plane.Cramer.incl k) (p:=F)] at hu
  have ht := Tensor.scar_total hq hr hfq hfr he hu' h₄ hh hW hE hZ hrel hdisc
    hi hs hc hM hu
  exact (h.sieve_data hd hμ).1.no_scar (h.mixed_cuts hd _ _ _ Dp) h.hits h.size hs hh ht

end
section
theorem Firm.angle_rest (h : Firm Γ g S T I site value A B)
    (hd : d=max (degreeOf 1 A) (degreeOf 1 B+1)) (hl : 5≤d) (hu : d≤7) (he : e+1=d)
    (hp : (fixedPlane k P₀).natDegree=e) (hf : (fixedPlane k P₀).IsPrimitive)
    (hB : polar k B=C U*fixedPlane k P₀)
    (hn : angular k A B e≠0) (hL : angular k A B e=fixedPlane k P₀*L) :
    IsRelPrime (fixedPlane k P₀) L := by
  have hU := (map_ne_zero_iff _ (polar_injective k)).mpr h.live
  rw [hB] at hU
  have hb : (polar k B).natDegree+1=d := by
    rw [hB,natDegree_mul (left_ne_zero_of_mul hU) (right_ne_zero_of_mul hU),
      natDegree_C,zero_add,hp,he]
  have hv : (fixedPlane k P₀ : (Frozen k)[X][X]) ∣ (polar k B : (Frozen k)[X][X]) := by rw [hB];exact dvd_mul_left (fixedPlane k P₀) (C U)
  have hk := h.simple_all hd hl hu hb hv hf
  have hr : IsRelPrime (fixedPlane k P₀ : (Frozen k)[X][X]) (polar k A : (Frozen k)[X][X]) := by
    intro V hv₁ hv₂
    exact polar_prime h.reduced hv₂ (hv₁.trans hv)
  have hu' := C_ne_zero.mp (left_ne_zero_of_mul hU)
  obtain ⟨F,G,rfl,hg⟩ := Tensor.extract_constants U hu'
  obtain ⟨μ,hμ⟩ := tube_powers site value (law_ne (A:=A) h.live)
  have hs := (contact_budget (value:=value) (μ:=μ) h.reduced h.live hd h.sites
    (fun i _ => (hμ i).1)).2
  have hh := (resultant_altitude h.live hd 132162).2
  have ha : (polar k A).natDegree≤d := by rw [polar_natDegree];omega
  obtain ⟨h₃,h₄⟩ := polar_weights A B 132162
  have hi : Set.InjOn (fun i => Aster71.Plane.Cramer.incl k (site i)) ↑I :=
    fun _ ha _ hb hxy => h.sites ha hb ((Aster71.Plane.Cramer.incl k).injective hxy)
  obtain ⟨M,hM,hm,hw,ho,hrest⟩ := Tensor.angle_linear (value:=value) (μ:=μ) (I:=I)
    (site:=site) ha hB hf e 132162 hn hL (fun i _ => (hμ i).1)
  apply hrest
  by_contra hbad
  rw [hB] at h₄
  have hc := Tensor.shared_line (value:=fun i => Aster71.Plane.Cramer.incl k (value i)) hl hu
    (hp.trans (show e=d-1 by omega)) ha (Tensor.small_degree (by omega) (by omega))
    hu' hf hk hr hh h₃ h₄ hw hM hm hi (fun i _ => hg _) hs
    (fun i _ => by rw [← hB];exact center_contact_pow (hμ i).1) ho hbad
  exact (h.sieve_data hd hμ).1.no_sand hl hu (h.mixed_cuts hd) h.hits h.size hs hh hc

end
section
theorem Firm.no_full_seven (h : Firm Γ g S T I site value A B)
    (hd : 7=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hp : (fixedPlane k P₀).natDegree=6) (hf : (fixedPlane k P₀).IsPrimitive)
    (hB : polar k B=C U*fixedPlane k P₀)
    (hn : angular k A B 6≠0) (hL : fixedPlane k P₀ ∣ angular k A B 6) : False := by
  obtain ⟨L,hL⟩ := hL
  have hU := (map_ne_zero_iff _ (polar_injective k)).mpr h.live
  rw [hB] at hU
  have hb : (polar k B).natDegree+1=7 := by
    rw [hB,natDegree_mul (left_ne_zero_of_mul hU) (right_ne_zero_of_mul hU),
      natDegree_C,zero_add,hp]
  have hv : (fixedPlane k P₀ : (Frozen k)[X][X]) ∣ (polar k B : (Frozen k)[X][X]) := by rw [hB];exact dvd_mul_left (fixedPlane k P₀) (C U)
  have hk := h.simple_all hd Dp Dp hb hv hf
  have hr : IsRelPrime (fixedPlane k P₀ : (Frozen k)[X][X]) (polar k A : (Frozen k)[X][X]) := by
    intro V hv₁ hv₂
    exact polar_prime h.reduced hv₂ (hv₁.trans hv)
  have hu' := C_ne_zero.mp (left_ne_zero_of_mul hU)
  obtain ⟨F,G,rfl,hg⟩ := Tensor.extract_constants U hu'
  obtain ⟨μ,hμ⟩ := tube_powers site value (law_ne (A:=A) h.live)
  have hs := (contact_budget (value:=value) (μ:=μ) h.reduced h.live hd h.sites
    (fun i _ => (hμ i).1)).2
  have hh := (resultant_altitude h.live hd 132162).2
  have ha : (polar k A).natDegree≤7 := by rw [polar_natDegree];omega
  obtain ⟨h₃,h₄⟩ := polar_weights A B 132162
  have hi : Set.InjOn (fun i => Aster71.Plane.Cramer.incl k (site i)) ↑I :=
    fun _ ha _ hb hxy => h.sites ha hb ((Aster71.Plane.Cramer.incl k).injective hxy)
  obtain ⟨M,hM,hm,hw,ho,hrest⟩ := Tensor.angle_linear (value:=value) (μ:=μ) (I:=I)
    (site:=site) ha hB hf 6 132162 hn hL (fun i _ => (hμ i).1)
  rw [hB] at h₄
  have hc : Tensor.gates I (fun i => Aster71.Plane.Cramer.incl k (site i)) (fun i => Aster71.Plane.Cramer.incl k (value i)) μ
      (polar k A) (C (F.map (Aster71.Plane.Cramer.incl k)*G)*fixedPlane k P₀) := by
    rw [← hB]
    exact fun i _ => center_contact_pow (hμ i).1
  have hdata := (h.sieve_data hd hμ).1
  by_cases hrel : IsRelPrime (fixedPlane k P₀) M
  · have ht := Tensor.bay_budget hp (Tensor.small_degree Dp Dp)
      hu' hk hrel hh h₄ hw hM hm hi (fun i _ => hg _) hs hc ho
    exact hdata.no_bay (h.mixed_cuts hd _ _ _ Dp) h.hits h.size hs hh ht
  have ht := Tensor.shared_line (by decide : 5≤7) Dp
    hp ha (Tensor.small_degree Dp Dp)
    hu' hf hk hr hh h₃ h₄ hw hM hm hi (fun i _ => hg _) hs hc ho hrel
  exact hdata.no_sand Dp Dp (h.mixed_cuts hd) h.hits h.size hs hh ht

end
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cramer.Sieve.River
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open MvPolynomial Finset Module
open scoped Classical
open QuadTaylor.Euler.Simple (applyTo narrow Four)
open QuadTaylor.Singular.Fine.Arrow (Firm)
variable {k : Type} [Field k] [CharP k 2130706433] [Infinite k]
variable {κ : Type} {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    {I : Finset κ} {site value : κ → k} {P Q : Four k} {μ : κ → ℕ} {m : ℕ}
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
section
private theorem feeLace61 (u:ℕ) (hu:u≤7) :
    toll 359 76 12243 (557-u) + toll 124 76 12243 (87-u) ≤
      (toll 124 76 12243 (322-u) + toll 359 76 12243 (322-u)) + toll 359 76 12243 (87-u) + 34622373668 * Tensor.ropeFee 6 true u + 610455029842948 := by
  interval_cases u <;> decide +kernel

theorem endLace61 (h : Firm Γ g S T I site value P Q)
    (hd : 6=max (degreeOf 1 P) (degreeOf 1 Q+1))
    (hm : ∀ i, C (Polynomial.X-Polynomial.C (site i))^(μ i) ∣ tube (site i) (value i) (law P Q) ∧
      ¬C (Polynomial.X-Polynomial.C (site i))^(μ i+1) ∣ tube (site i) (value i) (law P Q))
    {β H : Four k} (hp : Pure Q β H 132162 5)
    (hs : Supply P Q (mesh I site 235 * mesh I site 87) 5 12213 132162 m)
    (hc : (∑ i∈I,Tensor.ropeFee 6 true (μ i)) + 22996188 ≤
      6343776 + 29*altitude 132162 (law P Q) + 6*m) : False := by
  have ht : Chart Γ g S T P Q 5 :=
    ⟨⟨h.num.2,h.den.2,by omega,by omega⟩,h.equation,h.reg⟩
  obtain ⟨ha,_⟩ := h.sieve_data hd hm
  have hu := (contact_budget (value:=value) (μ:=μ) h.reduced h.live hd h.sites
    (fun i _ => (hm i).1)).2
  have hh := (resultant_altitude h.live hd 132162).2
  have ht₀ : 178305≤I.card := by
    have he:=h.large
    obtain ⟨z,hz⟩:=Finset.card_pos.mp (by omega : 0<Γ.card)
    exact (h.hits z hz).trans (Finset.card_filter_le ..)
  have hx:=hs.pureCurrent (D:=130) (B:=77) (J:=31) (L:=12244)
    (R:=132162*130+altitude 132162 (law P Q)+I.card*87)
    ht hp h.reduced h.live ha Dp Dp (by omega) Dp Dp
    (h.mixed_cuts hd _ _ _ Dp)
  have hx':=ha.river (p:=235) ⟨by decide,by decide,by decide,by decide,by decide⟩
    (h.mixed_cuts hd _ _ _ Dp) h.hits 87 235 ht₀ hx (le_refl _)
  have hsum := Finset.sum_le_sum (s:=I) (fun i hi => feeLace61 (μ i) (hu i hi))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    ←Finset.mul_sum] at hsum
  change altitude 132162 (law P Q)*1004284175664 + 10374158569240435200 +
    (235*I.card+15512535)*77533104711 + I.card*1363649199505775 +
    (∑ i∈I, (toll 124 76 12243 (322-μ i) + toll 359 76 12243 (322-μ i))) + 1395*(m*149181796) + I.card*26385096139275 + (∑ i∈I, toll 359 76 12243 (87-μ i)) ≤
    11653890406538300700 + I.card*260166335218400 + 235*I.card*113212139041 +
    I.card*485956520665150 + (∑ i∈I, toll 359 76 12243 (557-μ i)) + I.card*26897441204700 + (∑ i∈I, toll 124 76 12243 (87-μ i)) +
    235339290 * (17181060+altitude 132162 (law P Q)+I.card*87+1-15512535) at hx'
  have := h.size
  omega

end
section
private theorem feeLace71 (u:ℕ) (hu:u≤8) :
    toll 361 99 10458 (573-u) + toll 115 99 10458 (81-u) ≤
      (toll 115 99 10458 (327-u) + toll 361 99 10458 (327-u)) + toll 361 99 10458 (81-u) + 22038250543 * Tensor.ropeFee 7 true u + 634517763082326 := by
  interval_cases u <;> decide +kernel

theorem endLace71 (h : Firm Γ g S T I site value P Q)
    (hd : 7=max (degreeOf 1 P) (degreeOf 1 Q+1))
    (hm : ∀ i, C (Polynomial.X-Polynomial.C (site i))^(μ i) ∣ tube (site i) (value i) (law P Q) ∧
      ¬C (Polynomial.X-Polynomial.C (site i))^(μ i+1) ∣ tube (site i) (value i) (law P Q))
    {β H : Four k} (hp : Pure Q β H 132162 6)
    (hs : Supply P Q (mesh I site 246 * mesh I site 81) 6 10443 132162 m)
    (hc : (∑ i∈I,Tensor.ropeFee 7 true (μ i)) + 30529422 ≤
      7533234 + 33*altitude 132162 (law P Q) + 6*m) : False := by
  have ht : Chart Γ g S T P Q 6 :=
    ⟨⟨h.num.2,h.den.2,by omega,by omega⟩,h.equation,h.reg⟩
  obtain ⟨ha,_⟩ := h.sieve_data hd hm
  have hu := (contact_budget (value:=value) (μ:=μ) h.reduced h.live hd h.sites
    (fun i _ => (hm i).1)).2
  have hh := (resultant_altitude h.live hd 132162).2
  have ht₀ : 178305≤I.card := by
    have he:=h.large
    obtain ⟨z,hz⟩:=Finset.card_pos.mp (by omega : 0<Γ.card)
    exact (h.hits z hz).trans (Finset.card_filter_le ..)
  have hx:=hs.pureCurrent (D:=122) (B:=100) (J:=16) (L:=10459)
    (R:=132162*122+altitude 132162 (law P Q)+I.card*81)
    ht hp h.reduced h.live ha Dp Dp (by omega) Dp Dp
    (h.mixed_cuts hd _ _ _ Dp)
  have hx':=ha.river (p:=246) ⟨by decide,by decide,by decide,by decide,by decide⟩
    (h.mixed_cuts hd _ _ _ Dp) h.hits 81 246 ht₀ hx (le_refl _)
  have hsum := Finset.sum_le_sum (s:=I) (fun i hi => feeLace71 (μ i) (hu i hi))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    ←Finset.mul_sum] at hsum
  change altitude 132162 (law P Q)*727448028650 + 7305269234427306600 +
    (246*I.card+14442705)*79243698150 + I.card*1287844664835600 +
    (∑ i∈I, (toll 115 99 10458 (327-μ i) + toll 361 99 10458 (327-μ i))) + 1328*(m*109077136) + I.card*19168474673600 + (∑ i∈I, toll 361 99 10458 (81-μ i)) ≤
    8548105413156717600 + I.card*199109199088800 + 246*I.card*106673559150 +
    I.card*447042996442800 + (∑ i∈I, toll 361 99 10458 (573-μ i)) + I.card*21088101195600 + (∑ i∈I, toll 115 99 10458 (81-μ i)) +
    185760720 * (16123764+altitude 132162 (law P Q)+I.card*81+1-14442705) at hx'
  have := h.size
  omega

end
section
private theorem feeLace70 (u:ℕ) (hu:u≤8) :
    toll 361 99 10458 (573-u) + toll 115 99 10458 (81-u) ≤
      (toll 115 99 10458 (327-u) + toll 361 99 10458 (327-u)) + toll 361 99 10458 (81-u) + 9656962440 * Tensor.ropeFee 7 false u + 634722947311860 := by
  interval_cases u <;> decide +kernel

theorem endLace70 (h : Firm Γ g S T I site value P Q)
    (hd : 7=max (degreeOf 1 P) (degreeOf 1 Q+1))
    (hm : ∀ i, C (Polynomial.X-Polynomial.C (site i))^(μ i) ∣ tube (site i) (value i) (law P Q) ∧
      ¬C (Polynomial.X-Polynomial.C (site i))^(μ i+1) ∣ tube (site i) (value i) (law P Q))
    {β H : Four k} (hp : Pure Q β H 132162 6)
    (hs : Supply P Q (mesh I site 246 * mesh I site 81) 6 10443 132162 m)
    (hc : (∑ i∈I,Tensor.ropeFee 7 false (μ i)) + 69385050 ≤
      12687552 + 75*altitude 132162 (law P Q) + 15*m) : False := by
  have ht : Chart Γ g S T P Q 6 :=
    ⟨⟨h.num.2,h.den.2,by omega,by omega⟩,h.equation,h.reg⟩
  obtain ⟨ha,_⟩ := h.sieve_data hd hm
  have hu := (contact_budget (value:=value) (μ:=μ) h.reduced h.live hd h.sites
    (fun i _ => (hm i).1)).2
  have hh := (resultant_altitude h.live hd 132162).2
  have ht₀ : 178305≤I.card := by
    have he:=h.large
    obtain ⟨z,hz⟩:=Finset.card_pos.mp (by omega : 0<Γ.card)
    exact (h.hits z hz).trans (Finset.card_filter_le ..)
  have hx:=hs.pureCurrent (D:=122) (B:=100) (J:=16) (L:=10459)
    (R:=132162*122+altitude 132162 (law P Q)+I.card*81)
    ht hp h.reduced h.live ha Dp Dp (by omega) Dp Dp
    (h.mixed_cuts hd _ _ _ Dp)
  have hx':=ha.river (p:=246) ⟨by decide,by decide,by decide,by decide,by decide⟩
    (h.mixed_cuts hd _ _ _ Dp) h.hits 81 246 ht₀ hx (le_refl _)
  have hsum := Finset.sum_le_sum (s:=I) (fun i hi => feeLace70 (μ i) (hu i hi))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    ←Finset.mul_sum] at hsum
  change altitude 132162 (law P Q)*727448028650 + 7305269234427306600 +
    (246*I.card+14442705)*79243698150 + I.card*1287844664835600 +
    (∑ i∈I, (toll 115 99 10458 (327-μ i) + toll 361 99 10458 (327-μ i))) + 1328*(m*109077136) + I.card*19168474673600 + (∑ i∈I, toll 361 99 10458 (81-μ i)) ≤
    8548105413156717600 + I.card*199109199088800 + 246*I.card*106673559150 +
    I.card*447042996442800 + (∑ i∈I, toll 361 99 10458 (573-μ i)) + I.card*21088101195600 + (∑ i∈I, toll 115 99 10458 (81-μ i)) +
    185760720 * (16123764+altitude 132162 (law P Q)+I.card*81+1-14442705) at hx'
  have := h.size
  omega

end
end Aster71.Plane.Cramer.Sieve.River
end
noncomputable section
namespace Aster71.Plane.Cramer.Sieve
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open MvPolynomial Finset Module
open scoped Classical
variable {k ι κ : Type} [Field k]
variable {Γ : Finset ι} {g : ι → Polynomial k} {S T : ι → k}
  {I : Finset κ} {site value : κ → k} {F : Aster71.Plane.Cramer.Poly k} {μ : κ → ℕ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
private theorem clasp_fee51 (u:ℕ) (hu:u≤6) :
    toll 1251 244 14403 (1599-u) + toll 645 244 14403 (387-u) ≤
      (toll 645 244 14403 (993-u) + toll 1251 244 14403 (993-u)) + toll 1251 244 14403 (387-u) + 1331783411504*Tensor.twineFee false (u) + 16270865587481232 := by
  interval_cases u <;> decide +kernel

private theorem Data.clasp51 (h : Data Γ g S T I site value F 5 1 132162 μ)
    (hc : Cuts Γ g S T F 1256 245 14404)
    (hit : ∀ z∈Γ,178305≤(I.filter fun i => (g z).eval (site i)=value i).card)
    (hsize : I.card≤262144) (hμ : ∀ i∈I, μ i≤6)
    (hh : 660810≤altitude 132162 F)
    (hf : (∑ i∈I, Tensor.twineFee false (μ i))+13216200 ≤ 2907564+20*altitude 132162 F) : False := by
  have w : Room 5 1 650 245 14404 := ⟨by decide,by decide,by decide,by decide,by decide⟩
  have ht := h.trim (p:=606) w hc hit 387 606 (Trim.zero_bonus h w hc _ _)
  have hq := Finset.sum_le_sum (s:=I) (fun i hi => clasp_fee51 (μ i) (hμ i hi))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    ←Finset.mul_sum] at hq
  change altitude 132162 F*26635668230080 + 1333203915378155577120 +
    (606*I.card+69004035)*342137564195 + I.card*52813857419199925 +
    (∑ i∈I, (toll 645 244 14403 (993-μ i) + toll 1251 244 14403 (993-μ i))) + 0 + I.card*2426175656048650 + (∑ i∈I, toll 1251 244 14403 (387-μ i)) ≤
    1360140881582939263500 + I.card*16497494002923325 + 606*I.card*472162275575 +
    I.card*20006335812179150 + (∑ i∈I, toll 1251 244 14403 (1599-μ i)) + I.card*2426175656048650 + (∑ i∈I, toll 645 244 14403 (387-μ i)) at ht
  omega

private theorem clasp_fee52 (u:ℕ) (hu:u≤6) :
    toll 2001 342 14181 (2772-u) + toll 915 342 14181 (600-u) ≤
      (toll 915 342 14181 (1686-u) + toll 2001 342 14181 (1686-u)) + toll 2001 342 14181 (600-u) + 3212220668833*Tensor.twineFee true (u) + 73372772722198891 := by
  interval_cases u <;> decide +kernel

private theorem Data.clasp52 (h : Data Γ g S T I site value F 5 1 132162 μ)
    (hc : Cuts Γ g S T F 2006 343 14182)
    (hit : ∀ z∈Γ,178305≤(I.filter fun i => (g z).eval (site i)=value i).card)
    (hsize : I.card≤262144) (hμ : ∀ i∈I, μ i≤6)
    (hh : 660810≤altitude 132162 F)
    (hf : (∑ i∈I, Tensor.twineFee true (μ i))+10572960 ≤ 2907564+16*altitude 132162 F) : False := by
  have w : Room 5 1 920 343 14182 := ⟨by decide,by decide,by decide,by decide,by decide⟩
  have ht := h.trim (p:=1086) w hc hit 600 1086 (Trim.zero_bonus h w hc _ _)
  have hq := Finset.sum_le_sum (s:=I) (fun i hi => clasp_fee52 (μ i) (hμ i hi))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    ←Finset.mul_sum] at hq
  change altitude 132162 F*51395530701340 + 3643653141826873556472 +
    (1086*I.card+106983000)*468502372552 + I.card*214136247434755776 +
    (∑ i∈I, (toll 915 342 14181 (1686-μ i) + toll 2001 342 14181 (1686-μ i))) + 0 + I.card*8067858010411108 + (∑ i∈I, toll 2001 342 14181 (600-μ i)) ≤
    3695726068744624198128 + I.card*59479153970110368 + 1086*I.card*697525311376 +
    I.card*81118417793164206 + (∑ i∈I, toll 2001 342 14181 (2772-μ i)) + I.card*8068074858184250 + (∑ i∈I, toll 915 342 14181 (600-μ i)) at ht
  omega

theorem Data.no_braid (h : Data Γ g S T I site value F 5 1 132162 μ)
    (hc : ∀D b L : ℕ,D+b*5+2*5*(L+b)≤148980 → Cuts Γ g S T F D b L)
    (hit : ∀ z∈Γ,178305≤(I.filter fun i => (g z).eval (site i)=value i).card)
    (hsize : I.card≤262144) (hμ : ∀ i∈I, μ i≤6)
    (hh : 5*132162≤altitude 132162 F)
    (hf : Tensor.braidBill I μ (altitude 132162 F) 132162) : False := by
  rcases hf with hf|hf
  · exact h.clasp51 (hc _ _ _ Dp) hit hsize hμ hh hf
  exact h.clasp52 (hc _ _ _ Dp) hit hsize hμ hh hf

end Aster71.Plane.Cramer.Sieve
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
section
open Polynomial Finset Freeze Cramer Cramer.Sieve
open MvPolynomial (degreeOf)
open scoped Classical
open Tensor (fixedPlane angular)
variable {k : Type} [Field k] [CharP k 2130706433] [Infinite k]
variable {κ : Type} {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    {I : Finset κ} {site value : κ → k} {A B : Form k} {d e : ℕ}
    {P₀ : k[X][X]} {U : (Frozen k)[X]} {L : (Frozen k)[X][X]}
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
def tripleAngle {L : Type} [Field L] (P D : L[X][X]) : Prop := (gcd P D).natDegree = 3

theorem Firm.no_angle_three_five (h : Firm Γ g S T I site value A B)
    (hd : 5=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hp : (fixedPlane k P₀).natDegree=4) (hf : (fixedPlane k P₀).IsPrimitive)
    (hB : polar k B=C U*fixedPlane k P₀)
    (hn : tripleAngle (fixedPlane k P₀) (angular k A B 4)) : False := by
  have hU := (map_ne_zero_iff _ (polar_injective k)).mpr h.live
  rw [hB] at hU
  have hb : (polar k B).natDegree+1=5 := by
    rw [hB,natDegree_mul (left_ne_zero_of_mul hU) (right_ne_zero_of_mul hU),
      natDegree_C,zero_add,hp]
  have hv : (fixedPlane k P₀ : (Frozen k)[X][X]) ∣ (polar k B : (Frozen k)[X][X]) := by rw [hB];exact dvd_mul_left (fixedPlane k P₀) (C U)
  have hk := h.simple_all hd Dp Dp hb hv hf
  obtain ⟨Q,R,hP,hq,hQ,hn'⟩ := Tensor.split_quantity hk hn
  have hp' := right_ne_zero_of_mul hU
  rw [hP] at hp'
  have hr : R.natDegree=1 := by
    have h₂ := hp
    rw [hP,natDegree_mul (left_ne_zero_of_mul hp') (right_ne_zero_of_mul hp'),hq] at h₂
    omega
  have hks : IsRelPrime Q Q.derivative := by
    rw [hP,mul_comm Q R] at hk
    exact Tensor.relay_simple hk
  have he : ((3:ℕ):Frozen k)≠0 := Tensor.small_degree Dp Dp
  have he' : (2:Frozen k)≠0 := by
    simpa using (Tensor.small_degree (k:=k) (e:=2) Dp Dp)
  have hQA : IsRelPrime Q (polar k A) := (polar_prime h.reduced).symm.of_dvd_left
    ((show Q∣fixedPlane k P₀ by rw [hP]; exact dvd_mul_right Q R).trans hv)
  obtain ⟨hfq,hdisc,_⟩ := Tensor.simple_axis (by decide : 2≤3) hq he hks
  have hfr : R.IsPrimitive := fun f h => hf _ (h.trans
    (show R∣fixedPlane k P₀ by rw [hP];exact dvd_mul_left R Q))
  have hu' := C_ne_zero.mp (left_ne_zero_of_mul hU)
  obtain ⟨F,G,rfl,hg⟩ := Tensor.extract_constants U hu'
  obtain ⟨μ,hμ⟩ := tube_powers site value (law_ne (A:=A) h.live)
  have hs := (contact_budget (value:=value) (μ:=μ) h.reduced h.live hd h.sites
    (fun i _ => (hμ i).1)).2
  have hh := (resultant_altitude h.live hd 132162).2
  have ha : (polar k A).natDegree≤5 := by rw [polar_natDegree];omega
  obtain ⟨h₃,h₄⟩ := polar_weights A B 132162
  have hi : Set.InjOn (fun i => Aster71.Plane.Cramer.incl k (site i)) ↑I :=
    fun _ ha _ hb hxy => h.sites ha hb ((Aster71.Plane.Cramer.incl k).injective hxy)
  obtain ⟨«Z»,V,hz,hZ,hW,hM⟩ := Tensor.angle_normal (value:=value) (μ:=μ) (I:=I)
    (site:=site) ha hB 4 132162 (fun i _ => (hμ i).1)
  obtain ⟨E,rfl,hE,hrel⟩ := Tensor.extract_angle hfq (by omega : 0<R.natDegree) hz hQ hn'
  have hc : Tensor.gates I (fun i => Aster71.Plane.Cramer.incl k (site i)) (fun i => Aster71.Plane.Cramer.incl k (value i)) μ
      (polar k A) (polar k B) := fun i _ => center_contact_pow (hμ i).1
  rw [hB,hP] at hc h₄
  have hu := Tensor.scalar_places hu' h.sites (fun i _ => hg _)
  rw [←natDegree_map (Aster71.Plane.Cramer.incl k) (p:=F)] at hu
  have ht := Tensor.braid_total hq hr hfq hfr ha h₃ hQA he he' hu' h₄ hh hW hE hZ hrel hdisc
    hi hs hc hM hu
  exact (h.sieve_data hd hμ).1.no_braid (h.mixed_cuts hd) h.hits h.size hs hh ht

end
section
open Polynomial Finset Freeze Cramer Cramer.Sieve Cramer.Sieve.River
open MvPolynomial (degreeOf)
open scoped Classical
open Tensor (fixedPlane angular)
variable {k : Type} [Field k] [CharP k 2130706433] [Infinite k]
variable {κ : Type} {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    {I : Finset κ} {site value : κ → k} {A B : Form k} {d e : ℕ}
    {P₀ : k[X][X]} {U : (Frozen k)[X]} {L : (Frozen k)[X][X]}
set_option maxHeartbeats 2700000
set_option maxRecDepth 25000
theorem Firm.no_angle_central (h : Firm Γ g S T I site value A B)
    (hd : e+1=max (degreeOf 1 A) (degreeOf 1 B+1)) (hl : 5≤e) (hu : e≤6)
    (hp : (fixedPlane k P₀).natDegree=e) (hf : (fixedPlane k P₀).IsPrimitive)
    (hB : polar k B=C U*fixedPlane k P₀)
    {Q R : (Frozen k)[X][X]} (hs : fixedPlane k P₀=Q*R)
    (hq : Q.natDegree=3) (h₀ : Q∣angular k A B e) (h₁ : IsRelPrime R (angular k A B e))
    (hj : Tensor.centralCubic Q ∨ e=6) : False := by
  have hU := (map_ne_zero_iff _ (polar_injective k)).mpr h.live
  rw [hB] at hU
  have hb : (polar k B).natDegree+1=e+1 := by
    rw [hB,natDegree_mul (left_ne_zero_of_mul hU) (right_ne_zero_of_mul hU),
      natDegree_C,zero_add,hp]
  have hv : (fixedPlane k P₀ : (Frozen k)[X][X]) ∣ (polar k B : (Frozen k)[X][X]) := by
    rw [hB];exact dvd_mul_left (fixedPlane k P₀) (C U)
  have hk := h.simple_all hd (by omega) (by omega) hb hv hf
  have hU' := C_ne_zero.mp (left_ne_zero_of_mul hU)
  obtain ⟨β,H,hpure,_⟩ := h.channel hd (by omega) hu hp hB hU'
  obtain ⟨μ,hμ⟩ := tube_powers site value (law_ne (A:=A) h.live)
  have hcap := (contact_budget (value:=value) (μ:=μ) h.reduced h.live hd h.sites
    (fun i _ => (hμ i).1)).2
  have ha : (polar k A).natDegree≤e+1 := by rw [polar_natDegree];omega
  let X₀ := if e=5 then mesh I site 235 * mesh I site 87 else mesh I site 246 * mesh I site 81
  have hx : X₀≠0 := by
    unfold X₀
    split_ifs <;> exact mul_ne_zero (mesh_ne _ _ _) (mesh_ne _ _ _)
  obtain ⟨q,hqn,hq',h₂,h₃,h₄,h₅,h₆⟩ :=
    Tensor.protected_coil 132162 (by omega : 6≤e+1) (by omega) rfl hp hs hq
      (hj.imp_right (fun _ => by omega)) h₀ ha
      h.num.2.1 h.den.2.1 hB h₁ (polar_prime h.reduced) hk hx hU'
      (resultant_altitude h.live hd 132162).2 (polar_weights A B 132162).1 (polar_weights A B 132162).2 h.sites
      (h.size.trans Dp) hcap (fun i _ => (hμ i).1)
  have hh := Gulf.grant hqn (by omega : e≠0) hp hB ha hq' h₂ h₃ h₄ h₅
  dsimp only [X₀] at hh
  interval_cases e
  · exact endLace61 h hd hμ hpure (hh 12213 132162) h₆
  have hh' := hh 10443 132162
  rw [Tensor.ropeBill,if_neg Dp] at h₆
  rcases h₆ with h₆|h₆
  · exact endLace70 h hd hμ hpure hh' h₆
  exact endLace71 h hd hμ hpure hh' h₆

theorem Firm.no_angle_three_seven (h : Firm Γ g S T I site value A B)
    (hd : 7=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hp : (fixedPlane k P₀).natDegree=6) (hf : (fixedPlane k P₀).IsPrimitive)
    (hB : polar k B=C U*fixedPlane k P₀)
    (hn : tripleAngle (fixedPlane k P₀) (angular k A B 6)) : False := by
  have hU := (map_ne_zero_iff _ (polar_injective k)).mpr h.live
  rw [hB] at hU
  have hb : (polar k B).natDegree+1=7 := by
    rw [hB,natDegree_mul (left_ne_zero_of_mul hU) (right_ne_zero_of_mul hU),
      natDegree_C,zero_add,hp]
  have hv : (fixedPlane k P₀ : (Frozen k)[X][X]) ∣ (polar k B : (Frozen k)[X][X]) := by
    rw [hB];exact dvd_mul_left (fixedPlane k P₀) (C U)
  have hk := h.simple_all hd Dp Dp hb hv hf
  obtain ⟨Q,R,hs,hq,h₀,h₁⟩ := Tensor.split_quantity hk hn
  exact h.no_angle_central (e:=6) hd Dp Dp hp hf hB hs hq h₀ h₁ (Or.inr rfl)

end
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cramer.Sieve.River
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open MvPolynomial Finset Module
open scoped Classical
open QuadTaylor.Euler.Simple (applyTo narrow Four)
open QuadTaylor.Singular.Fine.Arrow (Firm)
variable {k : Type} [Field k] [CharP k 2130706433] [Infinite k]
variable {κ : Type} {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    {I : Finset κ} {site value : κ → k} {P Q : Four k} {μ : κ → ℕ} {m : ℕ}
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
section
private theorem feeDrive6 (u:ℕ) (hu:u≤7) :
    toll 321 72 12255 (494-u) + toll 108 72 12255 (68-u) ≤
      (toll 108 72 12255 (281-u) + toll 321 72 12255 (281-u)) + toll 321 72 12255 (68-u) + 61414559770 * Tensor.lineRate 6 u + 480246985503484 := by
  interval_cases u <;> decide +kernel

theorem endDrive6 (h : Firm Γ g S T I site value P Q)
    (hd : 6=max (degreeOf 1 P) (degreeOf 1 Q+1))
    (hm : ∀ i, C (Polynomial.X-Polynomial.C (site i))^(μ i) ∣ tube (site i) (value i) (law P Q) ∧
      ¬C (Polynomial.X-Polynomial.C (site i))^(μ i+1) ∣ tube (site i) (value i) (law P Q))
    {β H : Four k} (hp : Pure Q β H 132162 5)
    (hs : Supply P Q (mesh I site 213 * mesh I site 68) 5 12228 132162 m)
    (hc : (∑ i∈I,Tensor.lineRate 6 (μ i)) + 10308636 ≤
      2378916 + 13*altitude 132162 (law P Q) + 3*m) : False := by
  have ht : Chart Γ g S T P Q 5 :=
    ⟨⟨h.num.2,h.den.2,by omega,by omega⟩,h.equation,h.reg⟩
  obtain ⟨ha,_⟩ := h.sieve_data hd hm
  have hu := (contact_budget (value:=value) (μ:=μ) h.reduced h.live hd h.sites
    (fun i _ => (hm i).1)).2
  have hh := (resultant_altitude h.live hd 132162).2
  have ht₀ : 178305≤I.card := by
    have he:=h.large
    obtain ⟨z,hz⟩:=Finset.card_pos.mp (by omega : 0<Γ.card)
    exact (h.hits z hz).trans (Finset.card_filter_le ..)
  have hx:=hs.pureCurrent (D:=114) (B:=73) (J:=28) (L:=12256)
    (R:=132162*114+altitude 132162 (law P Q)+I.card*68)
    ht hp h.reduced h.live ha Dp Dp (by omega) Dp Dp
    (h.mixed_cuts hd _ _ _ Dp)
  have hx':=ha.river (p:=213) ⟨by decide,by decide,by decide,by decide,by decide⟩
    (h.mixed_cuts hd _ _ _ Dp) h.hits 68 213 ht₀ hx (le_refl _)
  have hsum := Finset.sum_le_sum (s:=I) (fun i hi => feeDrive6 (μ i) (hu i hi))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    ←Finset.mul_sum] at hsum
  change altitude 132162 (law P Q)*800466617344 + 7295249980217217024 +
    (213*I.card+12124740)*72242973297 + I.card*1014444298552874 +
    (∑ i∈I, (toll 108 72 12255 (281-μ i) + toll 321 72 12255 (281-μ i))) + 1232*(m*149548441) + I.card*15025808644784 + (∑ i∈I, toll 321 72 12255 (68-μ i)) ≤
    8344081988420408748 + I.card*182096136814067 + 213*I.card*104623978371 +
    I.card*346078103638057 + (∑ i∈I, toll 321 72 12255 (494-μ i)) + I.card*15285563315505 + (∑ i∈I, toll 108 72 12255 (68-μ i)) +
    204193290 * (15066468+altitude 132162 (law P Q)+I.card*68+1-12124740) at hx'
  have := h.size
  omega

end
section
private theorem feeDrive7 (u:ℕ) (hu:u≤8) :
    toll 281 89 10468 (421-u) + toll 110 89 10468 (79-u) ≤
      (toll 110 89 10468 (250-u) + toll 281 89 10468 (250-u)) + toll 281 89 10468 (79-u) + 40984593490 * Tensor.lineRate 7 u + 266741443705220 := by
  interval_cases u <;> decide +kernel

theorem endDrive7 (h : Firm Γ g S T I site value P Q)
    (hd : 7=max (degreeOf 1 P) (degreeOf 1 Q+1))
    (hm : ∀ i, C (Polynomial.X-Polynomial.C (site i))^(μ i) ∣ tube (site i) (value i) (law P Q) ∧
      ¬C (Polynomial.X-Polynomial.C (site i))^(μ i+1) ∣ tube (site i) (value i) (law P Q))
    {β H : Four k} (hp : Pure Q β H 132162 6)
    (hs : Supply P Q (mesh I site 171 * mesh I site 79) 6 10449 132162 m)
    (hc : (∑ i∈I,Tensor.lineRate 7 (μ i)) + 14802144 ≤
      3568374 + 16*altitude 132162 (law P Q) + 3*m) : False := by
  have ht : Chart Γ g S T P Q 6 :=
    ⟨⟨h.num.2,h.den.2,by omega,by omega⟩,h.equation,h.reg⟩
  obtain ⟨ha,_⟩ := h.sieve_data hd hm
  have hu := (contact_budget (value:=value) (μ:=μ) h.reduced h.live hd h.sites
    (fun i _ => (hm i).1)).2
  have hh := (resultant_altitude h.live hd 132162).2
  have ht₀ : 178305≤I.card := by
    have he:=h.large
    obtain ⟨z,hz⟩:=Finset.card_pos.mp (by omega : 0<Γ.card)
    exact (h.hits z hz).trans (Finset.card_filter_le ..)
  have hx:=hs.pureCurrent (D:=117) (B:=90) (J:=20) (L:=10469)
    (R:=132162*117+altitude 132162 (law P Q)+I.card*79)
    ht hp h.reduced h.live ha Dp Dp (by omega) Dp Dp
    (h.mixed_cuts hd _ _ _ Dp)
  have hx':=ha.river (p:=171) ⟨by decide,by decide,by decide,by decide,by decide⟩
    (h.mixed_cuts hd _ _ _ Dp) h.hits 79 171 ht₀ hx (le_refl _)
  have hsum := Finset.sum_le_sum (s:=I) (fun i hi => feeDrive7 (μ i) (hu i hi))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    ←Finset.mul_sum] at hsum
  change altitude 132162 (law P Q)*655955766585 + 6257063871233253540 +
    (171*I.card+14086095)*72255872115 + I.card*622900265141700 +
    (∑ i∈I, (toll 110 89 10468 (250-μ i) + toll 281 89 10468 (250-μ i))) + 1380*(m*109202500) + I.card*16976879162100 + (∑ i∈I, toll 281 89 10468 (79-μ i)) ≤
    7340752546776230400 + I.card*126509315095800 + 171*I.card*91323297225 +
    I.card*226519421930100 + (∑ i∈I, toll 281 89 10468 (421-μ i)) + I.card*18297920628000 + (∑ i∈I, toll 110 89 10468 (79-μ i)) +
    202270740 * (15462954+altitude 132162 (law P Q)+I.card*79+1-14086095) at hx'
  have := h.size
  omega

end
section
private theorem feeDrive5 (u:ℕ) (hu:u≤6) :
    toll 353 79 14719 (556-u) + toll 112 79 14719 (74-u) ≤
      (toll 112 79 14719 (315-u) + toll 353 79 14719 (315-u)) + toll 353 79 14719 (74-u) + 109163096064 * Tensor.lineRate 5 u + 974264518799360 := by
  interval_cases u <;> decide +kernel

theorem endDrive5 (h : Firm Γ g S T I site value P Q)
    (hd : 5=max (degreeOf 1 P) (degreeOf 1 Q+1))
    (hm : ∀ i, C (Polynomial.X-Polynomial.C (site i))^(μ i) ∣ tube (site i) (value i) (law P Q) ∧
      ¬C (Polynomial.X-Polynomial.C (site i))^(μ i+1) ∣ tube (site i) (value i) (law P Q))
    {β H : Four k} (hp : Pure Q β H 132162 4)
    (hs : Supply P Q (mesh I site 241 * mesh I site 74) 4 14687 132162 m)
    (hc : (∑ i∈I,Tensor.lineRate 5 (μ i)) + 7268910 ≤
      1453782 + 11*altitude 132162 (law P Q) + 3*m) : False := by
  have ht : Chart Γ g S T P Q 4 :=
    ⟨⟨h.num.2,h.den.2,by omega,by omega⟩,h.equation,h.reg⟩
  obtain ⟨ha,_⟩ := h.sieve_data hd hm
  have hu := (contact_budget (value:=value) (μ:=μ) h.reduced h.live hd h.sites
    (fun i _ => (hm i).1)).2
  have hh := (resultant_altitude h.live hd 132162).2
  have ht₀ : 178305≤I.card := by
    have he:=h.large
    obtain ⟨z,hz⟩:=Finset.card_pos.mp (by omega : 0<Γ.card)
    exact (h.hits z hz).trans (Finset.card_filter_le ..)
  have hx:=hs.pureCurrent (D:=117) (B:=80) (J:=33) (L:=14720)
    (R:=132162*117+altitude 132162 (law P Q)+I.card*74)
    ht hp h.reduced h.live ha Dp Dp (by omega) Dp Dp
    (h.mixed_cuts hd _ _ _ Dp)
  have hx':=ha.river (p:=241) ⟨by decide,by decide,by decide,by decide,by decide⟩
    (h.mixed_cuts hd _ _ _ Dp) h.hits 74 241 ht₀ hx (le_refl _)
  have hsum := Finset.sum_le_sum (s:=I) (fun i hi => feeDrive5 (μ i) (hu i hi))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    ←Finset.mul_sum] at hsum
  change altitude 132162 (law P Q)*1274068992000 + 12144230829195264000 +
    (241*I.card+13194570)*95091147438 + I.card*2003824375184583 +
    (∑ i∈I, (toll 112 79 14719 (315-μ i) + toll 353 79 14719 (315-μ i))) + 1518*(m*215737344) + I.card*27537498771552 + (∑ i∈I, toll 353 79 14719 (74-μ i)) ≤
    13570547381504951166 + I.card*328604284576827 + 241*I.card*147885359599 +
    I.card*689187495126501 + (∑ i∈I, toll 353 79 14719 (556-μ i)) + I.card*28488629485701 + (∑ i∈I, toll 112 79 14719 (74-μ i)) +
    248717568 * (15462954+altitude 132162 (law P Q)+I.card*74+1-13194570) at hx'
  have := h.size
  omega

end
end Aster71.Plane.Cramer.Sieve.River
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Polynomial Finset Freeze Cramer Cramer.Sieve Cramer.Sieve.River
open MvPolynomial (degreeOf)
open scoped Classical
open Tensor (fixedPlane angular)
variable {k : Type} [Field k] [CharP k 2130706433] [Infinite k]
variable {κ : Type} {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    {I : Finset κ} {site value : κ → k} {A B : Form k} {d e : ℕ}
    {P₀ : k[X][X]} {U : (Frozen k)[X]} {L : (Frozen k)[X][X]}
set_option maxHeartbeats 2700000
set_option maxRecDepth 25000
def singleAngle {L : Type} [Field L] (P D : L[X][X]) : Prop := (gcd P D).natDegree = 1

theorem Firm.no_angle_one (h : Firm Γ g S T I site value A B)
    (hd : e+1=max (degreeOf 1 A) (degreeOf 1 B+1)) (hl : 4≤e) (hu : e≤6)
    (hp : (fixedPlane k P₀).natDegree=e) (hf : (fixedPlane k P₀).IsPrimitive)
    (hB : polar k B=C U*fixedPlane k P₀)
    (hn : singleAngle (fixedPlane k P₀) (angular k A B e)) : False := by
  have hU := (map_ne_zero_iff _ (polar_injective k)).mpr h.live
  rw [hB] at hU
  have hb : (polar k B).natDegree+1=e+1 := by
    rw [hB,natDegree_mul (left_ne_zero_of_mul hU) (right_ne_zero_of_mul hU),
      natDegree_C,zero_add,hp]
  have hv : (fixedPlane k P₀ : (Frozen k)[X][X]) ∣ (polar k B : (Frozen k)[X][X]) := by
    rw [hB];exact dvd_mul_left (fixedPlane k P₀) (C U)
  have hk := h.simple_all hd (by omega) (by omega) hb hv hf
  have hU' := C_ne_zero.mp (left_ne_zero_of_mul hU)
  obtain ⟨β,H,hpure,_⟩ := h.channel hd hl hu hp hB hU'
  obtain ⟨Q,R,hs,hq,h₀,h₁⟩ := Tensor.split_angle hk hn
  obtain ⟨μ,hμ⟩ := tube_powers site value (law_ne (A:=A) h.live)
  have hcap := (contact_budget (value:=value) (μ:=μ) h.reduced h.live hd h.sites
    (fun i _ => (hμ i).1)).2
  have ha : (polar k A).natDegree≤e+1 := by rw [polar_natDegree];omega
  let X₀ := if e=4 then mesh I site 241 * mesh I site 74 else if e=5 then
    mesh I site 213 * mesh I site 68 else mesh I site 171 * mesh I site 79
  have hx : X₀≠0 := by
    unfold X₀
    split_ifs <;> exact mul_ne_zero (mesh_ne _ _ _) (mesh_ne _ _ _)
  obtain ⟨q,hqn,hq',h₂,h₃,h₄,h₅,h₆⟩ :=
    Tensor.protected_relay 132162 (by omega : 5≤e+1) (by omega) rfl hp hs hq h₀ ha
      h.num.2.1 h.den.2.1 hB h₁ (polar_prime h.reduced) hk hx hU'
      (resultant_altitude h.live hd 132162).2 (polar_weights A B 132162).2 h.sites
      (h.size.trans Dp) hcap (fun i _ => (hμ i).1)
  have hh := Gulf.grant hqn (by omega : e≠0) hp hB ha hq' h₂ h₃ h₄ h₅
  dsimp only [X₀] at hh
  interval_cases e
  · exact endDrive5 h hd hμ hpure (hh 14687 132162) h₆
  · exact endDrive6 h hd hμ hpure (hh 12228 132162) h₆
  exact endDrive7 h hd hμ hpure (hh 10449 132162) h₆

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cramer.Sieve.River
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open MvPolynomial Finset Module
open scoped Classical
open QuadTaylor.Euler.Simple (applyTo narrow Four)
open QuadTaylor.Singular.Fine.Arrow (Firm)
variable {k : Type} [Field k] [CharP k 2130706433] [Infinite k]
variable {κ : Type} {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    {I : Finset κ} {site value : κ → k} {P Q : Four k} {μ : κ → ℕ} {m : ℕ}
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
section
private theorem feeCrank6 (u:ℕ) (hu:u≤7) :
    toll 223 56 12285 (334-u) + toll 89 56 12285 (66-u) ≤
      (toll 89 56 12285 (200-u) + toll 223 56 12285 (200-u)) + toll 223 56 12285 (66-u) + 29131599775 * Tensor.forkFee 6 u + 143173014774395 := by
  interval_cases u <;> decide +kernel

theorem endCrank6 (h : Firm Γ g S T I site value P Q)
    (hd : 6=max (degreeOf 1 P) (degreeOf 1 Q+1))
    (hm : ∀ i, C (Polynomial.X-Polynomial.C (site i))^(μ i) ∣ tube (site i) (value i) (law P Q) ∧
      ¬C (Polynomial.X-Polynomial.C (site i))^(μ i+1) ∣ tube (site i) (value i) (law P Q))
    {β H : Four k} (hp : Pure Q β H 132162 5)
    (hs : Supply P Q (mesh I site 134 * mesh I site 66) 5 12261 132162 m)
    (hc : (∑ i∈I,Tensor.forkFee 6 (μ i)) + 14273496 ≤
      3700536 + 18*altitude 132162 (law P Q) + 4*m) : False := by
  have ht : Chart Γ g S T P Q 5 :=
    ⟨⟨h.num.2,h.den.2,by omega,by omega⟩,h.equation,h.reg⟩
  obtain ⟨ha,_⟩ := h.sieve_data hd hm
  have hu := (contact_budget (value:=value) (μ:=μ) h.reduced h.live hd h.sites
    (fun i _ => (hm i).1)).2
  have hh := (resultant_altitude h.live hd 132162).2
  have ht₀ : 178305≤I.card := by
    have he:=h.large
    obtain ⟨z,hz⟩:=Finset.card_pos.mp (by omega : 0<Γ.card)
    exact (h.hits z hz).trans (Finset.card_filter_le ..)
  have hx:=hs.pureCurrent (D:=95) (B:=57) (J:=25) (L:=12286)
    (R:=132162*95+altitude 132162 (law P Q)+I.card*66)
    ht hp h.reduced h.live ha Dp Dp (by omega) Dp Dp
    (h.mixed_cuts hd _ _ _ Dp)
  have hx':=ha.river (p:=134) ⟨by decide,by decide,by decide,by decide,by decide⟩
    (h.mixed_cuts hd _ _ _ Dp) h.hits 66 134 ht₀ hx (le_refl _)
  have hsum := Finset.sum_le_sum (s:=I) (fun i hi => feeCrank6 (μ i) (hu i hi))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    ←Finset.mul_sum] at hsum
  change altitude 132162 (law P Q)*533442443064 + 3970409092356721800 +
    (134*I.card+11768130)*57606551571 + I.card*363368165620196 +
    (∑ i∈I, (toll 89 56 12285 (200-μ i) + toll 223 56 12285 (200-μ i))) + 775*(m*150356644) + I.card*11425437525920 + (∑ i∈I, toll 223 56 12285 (66-μ i)) ≤
    4661393585158727472 + I.card*82939497439744 + 134*I.card*78024269591 +
    I.card*135366071660160 + (∑ i∈I, toll 223 56 12285 (334-μ i)) + I.card*11716055486245 + (∑ i∈I, toll 89 56 12285 (66-μ i)) +
    138223125 * (12555390+altitude 132162 (law P Q)+I.card*66+1-11768130) at hx'
  have := h.size
  omega

end
section
private theorem feeCrank7 (u:ℕ) (hu:u≤8) :
    toll 339 86 10481 (539-u) + toll 108 86 10481 (77-u) ≤
      (toll 108 86 10481 (308-u) + toll 339 86 10481 (308-u)) + toll 339 86 10481 (77-u) + 26281046628 * Tensor.forkFee 7 u + 490264558233192 := by
  interval_cases u <;> decide +kernel

theorem endCrank7 (h : Firm Γ g S T I site value P Q)
    (hd : 7=max (degreeOf 1 P) (degreeOf 1 Q+1))
    (hm : ∀ i, C (Polynomial.X-Polynomial.C (site i))^(μ i) ∣ tube (site i) (value i) (law P Q) ∧
      ¬C (Polynomial.X-Polynomial.C (site i))^(μ i+1) ∣ tube (site i) (value i) (law P Q))
    {β H : Four k} (hp : Pure Q β H 132162 6)
    (hs : Supply P Q (mesh I site 231 * mesh I site 77) 6 10468 132162 m)
    (hc : (∑ i∈I,Tensor.forkFee 7 (μ i)) + 22203216 ≤
      5550804 + 24*altitude 132162 (law P Q) + 4*m) : False := by
  have ht : Chart Γ g S T P Q 6 :=
    ⟨⟨h.num.2,h.den.2,by omega,by omega⟩,h.equation,h.reg⟩
  obtain ⟨ha,_⟩ := h.sieve_data hd hm
  have hu := (contact_budget (value:=value) (μ:=μ) h.reduced h.live hd h.sites
    (fun i _ => (hm i).1)).2
  have hh := (resultant_altitude h.live hd 132162).2
  have ht₀ : 178305≤I.card := by
    have he:=h.large
    obtain ⟨z,hz⟩:=Finset.card_pos.mp (by omega : 0<Γ.card)
    exact (h.hits z hz).trans (Finset.card_filter_le ..)
  have hx:=hs.pureCurrent (D:=115) (B:=87) (J:=14) (L:=10482)
    (R:=132162*115+altitude 132162 (law P Q)+I.card*77)
    ht hp h.reduced h.live ha Dp Dp (by omega) Dp Dp
    (h.mixed_cuts hd _ _ _ Dp)
  have hx':=ha.river (p:=231) ⟨by decide,by decide,by decide,by decide,by decide⟩
    (h.mixed_cuts hd _ _ _ Dp) h.hits 77 231 ht₀ hx (le_refl _)
  have hsum := Finset.sum_le_sum (s:=I) (fun i hi => feeCrank7 (μ i) (hu i hi))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    ←Finset.mul_sum] at hsum
  change altitude 132162 (law P Q)*630886884408 + 5896767432611478456 +
    (231*I.card+13729485)*70232299412 + I.card*1013504044997180 +
    (∑ i∈I, (toll 108 86 10481 (308-μ i) + toll 339 86 10481 (308-μ i))) + 1008*(m*109599961) + I.card*15770566117812 + (∑ i∈I, toll 339 86 10481 (77-μ i)) ≤
    6931066255187009232 + I.card*163500993666824 + 231*I.card*96038982776 +
    I.card*354048044476016 + (∑ i∈I, toll 339 86 10481 (539-μ i)) + I.card*16880488336712 + (∑ i∈I, toll 108 86 10481 (77-μ i)) +
    141765330 * (15198630+altitude 132162 (law P Q)+I.card*77+1-13729485) at hx'
  have := h.size
  omega

end
section
private theorem feeCrank5 (u:ℕ) (hu:u≤6) :
    toll 447 103 14660 (677-u) + toll 169 103 14660 (121-u) ≤
      (toll 169 103 14660 (399-u) + toll 447 103 14660 (399-u)) + toll 447 103 14660 (121-u) + 92940659715 * Tensor.forkFee 5 u + 1625788033970106 := by
  interval_cases u <;> decide +kernel

theorem endCrank5 (h : Firm Γ g S T I site value P Q)
    (hd : 5=max (degreeOf 1 P) (degreeOf 1 Q+1))
    (hm : ∀ i, C (Polynomial.X-Polynomial.C (site i))^(μ i) ∣ tube (site i) (value i) (law P Q) ∧
      ¬C (Polynomial.X-Polynomial.C (site i))^(μ i+1) ∣ tube (site i) (value i) (law P Q))
    {β H : Four k} (hp : Pure Q β H 132162 4)
    (hs : Supply P Q (mesh I site 278 * mesh I site 121) 4 14616 132162 m)
    (hc : (∑ i∈I,Tensor.forkFee 5 (μ i)) + 18502680 ≤
      5022156 + 28*altitude 132162 (law P Q) + 6*m) : False := by
  have ht : Chart Γ g S T P Q 4 :=
    ⟨⟨h.num.2,h.den.2,by omega,by omega⟩,h.equation,h.reg⟩
  obtain ⟨ha,_⟩ := h.sieve_data hd hm
  have hu := (contact_budget (value:=value) (μ:=μ) h.reduced h.live hd h.sites
    (fun i _ => (hm i).1)).2
  have hh := (resultant_altitude h.live hd 132162).2
  have ht₀ : 178305≤I.card := by
    have he:=h.large
    obtain ⟨z,hz⟩:=Finset.card_pos.mp (by omega : 0<Γ.card)
    exact (h.hits z hz).trans (Finset.card_filter_le ..)
  have hx:=hs.pureCurrent (D:=174) (B:=104) (J:=45) (L:=14661)
    (R:=132162*174+altitude 132162 (law P Q)+I.card*121)
    ht hp h.reduced h.live ha Dp Dp (by omega) Dp Dp
    (h.mixed_cuts hd _ _ _ Dp)
  have hx':=ha.river (p:=278) ⟨by decide,by decide,by decide,by decide,by decide⟩
    (h.mixed_cuts hd _ _ _ Dp) h.hits 121 278 ht₀ hx (le_refl _)
  have hsum := Finset.sum_le_sum (s:=I) (fun i hi => feeCrank5 (μ i) (hu i hi))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    ←Finset.mul_sum] at hsum
  change altitude 132162 (law P Q)*2648981206404 + 37266615764459538912 +
    (278*I.card+21574905)*127411154856 + I.card*3857251688826620 +
    (∑ i∈I, (toll 169 103 14660 (399-μ i) + toll 447 103 14660 (399-μ i))) + 2610*(m*213656689) + I.card*97806831792680 + (∑ i∈I, toll 447 103 14660 (121-μ i)) ≤
    40093210021425870120 + I.card*804416423108480 + 278*I.card*188021781264 +
    I.card*1412265771859460 + (∑ i∈I, toll 447 103 14660 (677-μ i)) + I.card*100252163818180 + (∑ i∈I, toll 169 103 14660 (121-μ i)) +
    432807480 * (22996188+altitude 132162 (law P Q)+I.card*121+1-21574905) at hx'
  have := h.size
  omega

end
end Aster71.Plane.Cramer.Sieve.River
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Polynomial Finset Freeze Cramer Cramer.Sieve Cramer.Sieve.River
open MvPolynomial (degreeOf)
open scoped Classical
open Tensor (fixedPlane angular)
variable {k : Type} [Field k] [CharP k 2130706433] [Infinite k]
variable {κ : Type} {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    {I : Finset κ} {site value : κ → k} {A B : Form k} {d e : ℕ}
    {P₀ : k[X][X]} {U : (Frozen k)[X]} {L : (Frozen k)[X][X]}
set_option maxHeartbeats 2700000
set_option maxRecDepth 25000
def doubleAngle {L : Type} [Field L] (P D : L[X][X]) : Prop := (gcd P D).natDegree = 2

theorem Firm.no_angle_two (h : Firm Γ g S T I site value A B)
    (hd : e+1=max (degreeOf 1 A) (degreeOf 1 B+1)) (hl : 4≤e) (hu : e≤6)
    (hp : (fixedPlane k P₀).natDegree=e) (hf : (fixedPlane k P₀).IsPrimitive)
    (hB : polar k B=C U*fixedPlane k P₀)
    (hn : doubleAngle (fixedPlane k P₀) (angular k A B e)) : False := by
  have hU := (map_ne_zero_iff _ (polar_injective k)).mpr h.live
  rw [hB] at hU
  have hb : (polar k B).natDegree+1=e+1 := by
    rw [hB,natDegree_mul (left_ne_zero_of_mul hU) (right_ne_zero_of_mul hU),
      natDegree_C,zero_add,hp]
  have hv : (fixedPlane k P₀ : (Frozen k)[X][X]) ∣ (polar k B : (Frozen k)[X][X]) := by
    rw [hB];exact dvd_mul_left (fixedPlane k P₀) (C U)
  have hk := h.simple_all hd (by omega) (by omega) hb hv hf
  have hU' := C_ne_zero.mp (left_ne_zero_of_mul hU)
  obtain ⟨β,H,hpure,_⟩ := h.channel hd hl hu hp hB hU'
  obtain ⟨Q,R,hs,hq,h₀,h₁⟩ := Tensor.split_quantity hk hn
  obtain ⟨μ,hμ⟩ := tube_powers site value (law_ne (A:=A) h.live)
  have hcap := (contact_budget (value:=value) (μ:=μ) h.reduced h.live hd h.sites
    (fun i _ => (hμ i).1)).2
  have ha : (polar k A).natDegree≤e+1 := by rw [polar_natDegree];omega
  let X₀ := if e=4 then mesh I site 278 * mesh I site 121 else if e=5 then
    mesh I site 134 * mesh I site 66 else mesh I site 231 * mesh I site 77
  have hx : X₀≠0 := by
    unfold X₀
    split_ifs <;> exact mul_ne_zero (mesh_ne _ _ _) (mesh_ne _ _ _)
  obtain ⟨q,hqn,hq',h₂,h₃,h₄,h₅,h₆⟩ :=
    Tensor.protected_track 132162 (by omega : 5≤e+1) (by omega) rfl hp hs hq h₀ ha
      h.num.2.1 h.den.2.1 hB h₁ (polar_prime h.reduced) hk hx hU'
      (resultant_altitude h.live hd 132162).2 (polar_weights A B 132162).2 h.sites
      (h.size.trans Dp) hcap (fun i _ => (hμ i).1)
  have hh := Gulf.grant hqn (by omega : e≠0) hp hB ha hq' h₂ h₃ h₄ h₅
  dsimp only [X₀] at hh
  interval_cases e
  · exact endCrank5 h hd hμ hpure (hh 14616 132162) h₆
  · exact endCrank6 h hd hμ hpure (hh 12261 132162) h₆
  exact endCrank7 h hd hμ hpure (hh 10468 132162) h₆

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Jet
set_option linter.all false
open MvPolynomial Finset Sieve Cubic.Grid.Arc Cubic.Grid.Arc.Tag QuadTaylor.Euler.Simple
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Aster71.Plane.Cramer.Poly k}
local notation "em" => Cramer.embed k
variable {U V D K Zeta:Four k} {d b l:ℕ}
variable [Infinite k] [CharP k 2130706433]
variable {g:k→Polynomial k} {S T:k→k} {α:Type} {Γ:Finset k} {I:Finset α}
  {site value:α→k}
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
section
namespace Panel
variable {A B M W:Four k} {a t:k}

theorem bilinear (h:AxisPair A) : A=clip 0 0 A+MvPolynomial.X 2*cs A+
    MvPolynomial.X 3*ct A+MvPolynomial.X 2*MvPolynomial.X 3*cu A := by
  have h₂ (i:k) : degreeOf 2 (Tag.slot 3 i A)≤1 := (slot_degree ..).trans
    ((if_neg (by decide : (2:Fin 4)≠3)).le.trans h.1)
  conv_lhs => rw [affine_eq h.2,affine_eq (h₂ 0),affine_eq (h₂ 1)]
  unfold cs ct cu clip
  ring

theorem joints (h:AxisPair A) (s t:k) :
    clip s t (pderiv 2 A)=cs A+C t*cu A ∧ clip s t (pderiv 3 A)=ct A+C s*cu A ∧
    clip s t (pderiv 3 (pderiv 2 A))=cu A := by
  have hs (i:Fin 4) (hi:i=2 ∨ i=3) (a b:k) : pderiv i (clip a b A)=0:=
    (clip_limit ..).1.still hi
  have hb : pderiv 2 A=cs A+MvPolynomial.X 3*cu A := by
    conv_lhs => rw [bilinear h]
    simp only [cs,ct,cu,map_add,map_sub,pderiv_mul,pderiv_X_self,
      pderiv_X_of_ne (by decide : (3:Fin 4)≠2),hs 2 (.inl rfl)]
    ring
  have hc : pderiv 3 A=ct A+MvPolynomial.X 2*cu A := by
    conv_lhs => rw [bilinear h]
    simp only [cs,ct,cu,map_add,map_sub,pderiv_mul,pderiv_X_self,
      pderiv_X_of_ne (by decide : (2:Fin 4)≠3),hs 3 (.inr rfl)]
    ring
  have hu : pderiv 3 (pderiv 2 A)=cu A := by
    simp only [hb,cs,cu,map_sub,pderiv_mul,map_add,pderiv_X_self,hs 3 (.inr rfl)]
    ring
  have he (a b:k) : clip s t (clip a b A)=clip a b A := clip_fixed (clip_limit ..).1 s t
  have hx : clip s t (MvPolynomial.X 2:Four k)=C s ∧ clip s t (MvPolynomial.X 3:Four k)=C t := by
    simp [clip,Tag.slot]
  have ha (P Q:Four k) : clip s t (P+Q)=clip s t P+clip s t Q:=by simp [clip]
  rw [hu,hb,hc]
  simp only [ha,clip_mul,hx.1,hx.2,cs,cu,ct,clip_sub,he,and_self]

theorem minor_panel (he:axisMinor A B=0) (W:Four k) : axisPanel A W B=0 := by
  by_cases hz:A=0
  · simp [axisPanel,axisMinor,hz]
  apply mul_left_cancel₀ hz
  have hm:=congrArg (pderiv 1) he
  simp only [axisPanel,axisMinor,map_sub,pderiv_mul,map_zero] at hm he ⊢
  linear_combination (A*pderiv 1 W-W*pderiv 1 A)*hm + (W*pderiv 1 (pderiv 1 A)-A*pderiv 1 (pderiv 1 W))*he

theorem minor_change (A B W:Four k) (s t:k) :
    axisPanel (A+C t*W) (B+C s*W) W=axisPanel A B W := by
  simp only [axisPanel,axisMinor,map_add,pderiv_mul,pderiv_C,zero_mul,zero_add]
  ring

theorem minor_third (A B W:Four k) (c d e:k) :
    axisPanel A B (C c*W+C d*A-C e*B)=C c*axisPanel A B W := by
  simp only [axisPanel,axisMinor,map_add,map_sub,pderiv_mul,pderiv_C,zero_mul,zero_add]
  ring

theorem nonzero_minor (A B W:Four k) (s t:k) {c:k} (d e:k)
    (hc:(C c:Four k)≠0) (hp:axisPanel A B W≠0) :
    axisMinor (A+C t*W) (C c*W+C d*(A+C t*W)-C e*(B+C s*W))≠0 := by
  intro he
  have hx:=minor_panel he (B+C s*W)
  rw [minor_third,minor_change] at hx
  exact mul_ne_zero hc hp hx
end Panel
end
section
namespace Radius
open Panel
variable {A B M W:Four k} {a t:k}
theorem shade_part (A K:Four k) (s t:k) :
    clip s t (pderiv 2 (shade K A s t))=clip s t (axis A K) := by
  have h₁ := (clip_limit K s t).1.still (.inl rfl)
  have h₂ := (clip_limit A s t).1.still (.inl rfl)
  rw [shade,map_sub,pderiv_mul,pderiv_mul,h₁,h₂,zero_mul,mul_zero,zero_add,add_zero,
    clip_sub,clip_mul,clip_mul,clip_fixed (clip_limit ..).1,clip_fixed (clip_limit ..).1,
    axis,wr,clip_sub,clip_mul,clip_mul]
  ring

theorem shade_cross (A K:Four k) (s t:k) :
    let H:=shade K A s t
    clip s t K*clip s t (pderiv 3 (axis A K))=
    clip s t K*clip s t (pderiv 3 (pderiv 2 H))+
      clip s t (pderiv 3 K)*clip s t (pderiv 2 H)-
      clip s t (pderiv 2 K)*clip s t (pderiv 3 H) := by
  have hs (i:Fin 4) (hi:i=2 ∨ i=3) (W:Four k) : pderiv i (clip s t W)=0:=
    (clip_limit ..).1.still hi
  have he (W:Four k) : clip s t (clip s t W)=clip s t W :=clip_fixed (clip_limit ..).1 s t
  have ha (P Q:Four k) : clip s t (P+Q)=clip s t P+clip s t Q:=by simp [clip]
  simp only [shade,axis,wr,pderiv_mul,map_sub,map_add,hs 2 (.inl rfl),hs 3 (.inr rfl),
    zero_mul,mul_zero,zero_add,add_zero,ha,clip_mul,clip_sub,he]
  ring

theorem fork_live (hA:Aster71.Plane.Cubic.Grid.Arc.Short A) (hK:Aster71.Plane.Cubic.Grid.Arc.Short K) (hk:Tag.Pure K)
    (hn:lift a t K≠0)
    (hp:axisPanel (cs (shade K A a t)) (ct (shade K A a t)) (cu (shade K A a t))≠0) :
    axisMinor (clip a t (axis A K)) (clip a t (pderiv 3 (axis A K)))≠0 := by
  have hk':Tag.Pure (pderiv 3 K) := by
    have hd (i:Fin 4) (hi:degreeOf i K=0) : degreeOf i (pderiv 3 K)=0:=
      Nat.eq_zero_of_le_zero ((part_cap ..).trans (by omega))
    exact ⟨hd _ hk.1,hd _ hk.2⟩
  obtain ⟨c,hc⟩:=clip_scalar hk a t
  obtain ⟨d,hd⟩:=clip_scalar hk' a t
  obtain ⟨e,he⟩:=clip_scalar (pure_part hk) a t
  let H:=shade K A a t
  have hm:(C c:Four k)≠0:=by intro hz;apply hn;rw [lift,hc,hz,map_zero]
  have hj:=joints (show AxisPair H from (shade_lim hA hk hK a t).2) a t
  have hv:=nonzero_minor (cs H) (ct H) (cu H) a t d e hm hp
  rw [←hj.1,←hj.2.1,←hj.2.2,←hc,←hd,←he,←shade_cross,shade_part,hc] at hv
  intro hz
  apply hv
  simp only [axisMinor,pderiv_mul,pderiv_C] at hz ⊢
  linear_combination C c*hz
end Radius
end
section
namespace Radius
open Panel
variable {A B M W:Four k} {a t:k}

theorem minor_bound (ha:degreeOf 1 A≤d) (hb:degreeOf 1 B≤d)
    (hn:axisMinor A B≠0) :
    degreeOf 1 (axisMinor A B)+2≤2*d := by
  have hm:degreeOf 1 (stripMinor d A B)≤d+(d-1) :=
    (degreeOf_sub_le ..).trans (max_le
      ((degreeOf_mul_le ..).trans (Nat.add_le_add ha (Aster71.Plane.Jet.Panel.strip_bound hb)))
      ((degreeOf_mul_le ..).trans (Nat.add_le_add hb (Aster71.Plane.Jet.Panel.strip_bound ha))))
  have he:stripMinor d A B=MvPolynomial.X 1*axisMinor A B := by
    unfold stripMinor strip axisMinor;ring
  rw [he,degreeOf_mul_eq (X_ne_zero _) hn,degreeOf_X_self] at hm
  omega

theorem axis_content (hr:IsRelPrime U V) (hi:invariant U V A B) :
    V∣axisMinor A B := by
  apply hr.symm.dvd_of_dvd_mul_left
  refine ⟨2*eastMinor A B,?_⟩
  simp only [axisMinor,eastMinor,invariant,Tag.transport] at hi ⊢
  linear_combination -hi

theorem axis_partner (hd:Fixed D) (hu:Fixed U) (hv:Fixed V)
    (hn:D≠0) (hi:invariant U V D A) : invariant U V A (pderiv 3 A) := by
  have hz (W:Four k) : pderiv 3 (Tag.transport U V W)=Tag.transport U V (pderiv 3 W) := by
    have ht:pderiv 3 (2:Four k)=0:=by rw [←map_ofNat C 2,pderiv_C]
    simp only [Tag.transport,map_sub,pderiv_mul,ht,hu.still (.inr rfl),hv.still (.inr rfl),
      pderiv_comm 3 0 W,pderiv_comm 3 1 W,zero_mul,mul_zero,zero_add]
  apply linked hn hi
  have hh:=congrArg (pderiv 3) (show D*Tag.transport U V A=Tag.transport U V D*A from hi)
  have hm:Tag.transport U V (0:Four k)=0:=by simp [Tag.transport]
  simpa only [invariant,pderiv_mul,hz,hd.still (.inr rfl),zero_mul,zero_add,hm] using hh

def stem (W:Four k) := axisMinor W (pderiv 3 W)

theorem stem_factor (hm:Fixed M) (W:Four k) : stem (M*W)=M^2*stem W := by
  simp only [stem,axisMinor,pderiv_mul,hm.still (.inr rfl),zero_mul,zero_add]
  ring

theorem stem_live (hA:Aster71.Plane.Cubic.Grid.Arc.Short A) (hK:Aster71.Plane.Cubic.Grid.Arc.Short K) (hk:Tag.Pure K)
    (hn:lift a t K≠0)
    (hp:axisPanel (cs (shade K A a t)) (ct (shade K A a t)) (cu (shade K A a t))≠0) :
    stem (axis A K)≠0 := by
  intro hz
  apply fork_live hA hK hk hn hp
  have hh:=congrArg (clip a t) hz
  simpa only [stem,axisMinor,clip,part_slot (by decide : (1:Fin 4)≠2),
    part_slot (by decide : (1:Fin 4)≠3),map_mul,map_zero,map_sub] using hh
end Radius
end
section
namespace Radius
open Panel
variable {A B M W:Four k} {a t:k}

theorem stem_dvd (hA:Aster71.Plane.Cubic.Grid.Arc.Short A) (hK:Aster71.Plane.Cubic.Grid.Arc.Short K) (hk:Tag.Pure K)
    (hn:lift a t K≠0)
    (hp:axisPanel (cs (shade K A a t)) (ct (shade K A a t)) (cu (shade K A a t))≠0)
    (hd:Fixed D) (hu:Fixed U) (hv:Fixed V) (hnv:V≠0) (hr:IsRelPrime U V)
    (hc:Central U V (centerPoly A K D U V)) (ht:LastAxis U V (centerPoly A K D U V))
    (hm:Fixed M) (hf:axis A K=M*W) :
    ∃J:Four k,J≠0 ∧ stem W=V*J ∧ degreeOf 1 J+degreeOf 1 V+2≤2*degreeOf 1 W := by
  have h₀:=stem_live hA hK hk hn hp
  rw [hf,stem_factor hm] at h₀
  have hnw:=right_ne_zero_of_mul h₀
  have hmm:M≠0:=fun h => h₀ (by simp [h])
  obtain ⟨Z₀,hZ,hz,hi⟩:=stationary hA.2 hK.2 hk hd hu hv hnv hc ht hp
  have hh:=axis_partner hZ hu hv hz hi
  rw [hf,pderiv_mul,hm.still (.inr rfl),zero_mul,zero_add] at hh
  obtain ⟨J,hJ⟩:=axis_content hr (remove_both hmm hh)
  change stem W=V*J at hJ
  have hj:J≠0:=fun h => hnw (by rw [hJ,h,mul_zero])
  have hy:degreeOf 1 (pderiv 3 W)≤degreeOf 1 W:=(part_cap ..).trans (by omega)
  have hl:=minor_bound (le_refl _) hy hnw
  change degreeOf 1 (stem W)+2≤2*degreeOf 1 W at hl
  rw [hJ,degreeOf_mul_eq hnv hj] at hl
  exact ⟨J,hj,hJ,by omega⟩

section
open Cramer
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
private theorem stem_coeff_formula (G:Jet.Poly k) (i:ℕ) :
    (velocity k G).coeff i = ∑ u∈G.support,
      if i=u 1 then Aster71.Plane.Cramer.base k (G.coeff u) * (MvPolynomial.X 1^u 0 * (MvPolynomial.X 2^u 2 * MvPolynomial.X 3^u 3)) else 0 := by
  conv_lhs => rw [G.as_sum,map_sum,Polynomial.finsetSum_coeff]
  refine sum_congr rfl fun u hu => ?_
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by intro i; simp),Fin.prod_univ_four]
  have he : velocity k (C (G.coeff u) * (MvPolynomial.X 0 ^ u 0 * MvPolynomial.X 1 ^ u 1 * MvPolynomial.X 2 ^ u 2 * MvPolynomial.X 3 ^ u 3)) =
      pc (Aster71.Plane.Cramer.base k (G.coeff u) * (MvPolynomial.X 1^u 0 * (MvPolynomial.X 2^u 2 * MvPolynomial.X 3^u 3))) * px^(u 1) := by
    simp only [map_mul,map_pow,velocity_C,velocity_X]
    simp
    <;> ring
  rw [he,Polynomial.coeff_C_mul_X_pow]

theorem rate_limit (F:Jet.Poly k) (n:ℕ) (i:Fin 4) (hi:i≠0) :
    degreeOf i (rate F n) ≤ degreeOf (if i=1 then 0 else i) F := by
  rw [rate,stem_coeff_formula]
  apply (degreeOf_sum_le ..).trans
  refine Finset.sup_le fun u hu => ?_
  split
  · refine (degreeOf_mul_le ..).trans ((Nat.add_le_add (base_degree _ _ hi).le
      ((degreeOf_mul_le ..).trans (Nat.add_le_add (degreeOf_pow_le ..)
        ((degreeOf_mul_le ..).trans (Nat.add_le_add (degreeOf_pow_le ..) (degreeOf_pow_le ..)))))).trans ?_)
    fin_cases i <;> simp [degreeOf_X] at hi ⊢ <;> exact monomial_le_degreeOf _ hu
  simp
end
end Radius
end
section
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)
variable {A B:Four k} {M N W R:Aster71.Plane.Cramer.Poly k}

variable {L O:Aster71.Plane.Cramer.Poly k}

open Panel
def pass (a b:k) : Aster71.Plane.Cramer.Poly k→+*Aster71.Plane.Cramer.Poly k:=eval₂Hom C ![MvPolynomial.X 0,MvPolynomial.X 1,cn a,cn b]

theorem pass_solid (hs:Solid M) (a b:k) : pass a b M=M := by
  have hid: (eval₂Hom C MvPolynomial.X:Aster71.Plane.Cramer.Poly k→+*Aster71.Plane.Cramer.Poly k)=RingHom.id _ := by
    apply MvPolynomial.ringHom_ext <;> simp
  refine (eval₂Hom_congr' (f₁:=C) (f₂:=C) (p₁:=M) (p₂:=M)
    (g₁:=![MvPolynomial.X 0,MvPolynomial.X 1,cn a,cn b]) (g₂:=MvPolynomial.X) rfl ?_ rfl).trans (DFunLike.congr_fun hid M)
  intro i hi _
  have hh:=mem_vars_iff_degreeOf_ne_zero.mp hi
  fin_cases i
  · rfl
  · rfl
  · exact (hh hs.2.1).elim
  · exact (hh hs.2.2).elim

theorem pass_lift (A:Four k) (a b:k) : pass a b (em A)=lift a b A := by
  have he:(pass a b).comp (em)=(em).comp ((Tag.slot 2 a).comp (Tag.slot 3 b)) := by
    apply MvPolynomial.ringHom_ext
    · intro c;simp [pass,Tag.slot,Cramer.embed]
    intro i;fin_cases i <;> simp [pass,Tag.slot,Cramer.embed,cn]
  exact DFunLike.congr_fun he A

theorem pure_cleared (hk:Pure K) {a b:k} (hn:lift a b K≠0) :
    Cleared (em K) := by
  intro H hs he R hr hd
  have hh:=map_dvd (pass a b) hr
  rw [pass_lift,pass_solid (hs.factor he hd)] at hh
  obtain ⟨c,hc⟩:=top_scalar hk a b
  rw [hc] at hh hn
  have hu:c≠0 := fun e=>hn (by simp [e,cn])
  exact isUnit_of_dvd_unit hh (((isUnit_iff_ne_zero.mpr hu).map Polynomial.C).map C)

end Radius
end
section
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)
variable {A B:Four k} {M N W R:Aster71.Plane.Cramer.Poly k}

variable {L O:Aster71.Plane.Cramer.Poly k}

theorem term_drift (J:Aster71.Plane.Cramer.Poly k) (s:ℕ) (B:Aster71.Plane.Cramer.Poly k) :
    J^s∣J*drift (J^s*B) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ',mul_assoc,drift_product,mul_add]
    exact dvd_add (mul_dvd_mul_left _ (by rw [mul_left_comm]; exact dvd_mul_right ..))
      (mul_dvd_mul_left _ ih)

theorem once_log (hm:M≠0) (hn:N≠0) (hr:IsRelPrime N W)
    (he:N*drift M=M*W) : Squarefree N := by
  intro J hJ
  by_contra hu
  have hj:J≠0 := left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero hn hJ)
  obtain ⟨p,hp,hd⟩:=WfDvdMonoid.exists_irreducible_factor hu hj
  have hp':Prime p:=hp.prime
  obtain ⟨B,hB,hc⟩:=(FiniteMultiplicity.of_not_isUnit hp.not_isUnit hm).exists_eq_pow_mul_and_not_dvd
  let s:=multiplicity p M
  have hv:p^s∣p*drift M:=by rw [hB];exact term_drift p s B
  have ht:p*p∣N := (mul_dvd_mul hd hd).trans hJ
  have hq:p∣B*W := by
    apply (mul_dvd_mul_iff_left (pow_ne_zero s hp'.ne_zero)).mp
    rw [←mul_assoc (p^s) B,show p^s*B=M from hB.symm,←he,mul_comm (p^s)]
    obtain ⟨A,hA⟩:=ht
    rw [hA,mul_assoc p p A,mul_assoc p,show p*A*drift M=A*(p*drift M) by ring]
    exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right hv _)
  exact hp.not_isUnit (hr ((dvd_mul_right p p).trans ht) ((hp'.dvd_or_dvd hq).resolve_left hc))

end Radius
end
section
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)
variable {A B:Four k} {M N W R:Aster71.Plane.Cramer.Poly k}

variable {L O:Aster71.Plane.Cramer.Poly k}

theorem logged_motion (hK:Pure K) (hP:F=P+Q*MvPolynomial.X 2)
    (h:F=em K*slab B D+em A) (hQ:Q=em (pderiv 2 K)*slab B D+em (pderiv 2 A))
    (hR:motion P Q=G*R) (hw:R*η G=lin (em B) (em D)*em (axis A K))
    (ha:em (axis A K)=M*W) (hg:η G=L*N*W) (hW:W≠0)
    (hL:L≠0) (hV:lin (em B) (em D)=L*O)
    (hm:M≠0) {H:Aster71.Plane.Cramer.Poly k} (hx:N*drift M=M*H) :
    R*N=O*M ∧ em K*G*O=N*W*(drift F+δ F*MvPolynomial.X 2)-F*(H*W+N*drift W) := by
  have hr:R*N=O*M:=by
    apply mul_left_cancel₀ hL
    apply mul_right_cancel₀ hW
    rw [←mul_assoc, mul_comm L R, mul_assoc R, mul_assoc R,←hg,hw,ha,hV]
    ring
  refine ⟨hr,?_⟩
  apply mul_right_cancel₀ hm
  have hs:=swing hK hP h hQ
  rw [hR,ha,drift_product] at hs
  linear_combination N*hs - em K*G*hr - F*W*hx

theorem logged_distinct {H:Aster71.Plane.Cramer.Poly k} (hm:M≠0) (hn:N≠0)
    (hx:N*drift M=M*H) (hs:Solid N) (hO:IsRelPrime N O)
    (hG:Prime G) (hd:degreeOf 2 G=1) (hc:Cleared (em K))
    (he:em K*G*O=N*W*(drift F+δ F*MvPolynomial.X 2)-F*(H*W+N*drift W)) :
    Squarefree N := by
  have hG':IsRelPrime N G := by
    apply IsRelPrime.symm
    apply hG.irreducible.isRelPrime_iff_not_dvd.mpr
    intro hdv
    have := degree_dvd hdv hn 2
    rw [hs.2.1,hd] at this
    omega
  apply once_log hm hn _ hx
  intro q hq hh
  apply ((hc N hs hn).symm.mul_right hG' |>.mul_right hO) hq
  rw [he]
  exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hq _) _)
    (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left hh _) (dvd_mul_of_dvd_left hq _)) _)

end Radius
end
section
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)
variable {A B:Four k} {M N W R:Aster71.Plane.Cramer.Poly k}

variable {L O:Aster71.Plane.Cramer.Poly k}

structure Partition (N M A L O Y₀:Aster71.Plane.Cramer.Poly k) : Prop where
  left : N=L*Y₀
  right : A=L*O
  cop : IsRelPrime Y₀ O
  lower : Solid L
  upper : Solid Y₀
  split : Y₀∣M
  distinct : Squarefree Y₀
  xpart : M∣Y₀*dx M
  ypart : M∣Y₀*θ M

theorem scene_residual (h:Scene Γ g S T I site value F)
    (p:Projected Γ g S T F P Q G (weightedTotalDegree Cramer.total F) 2)
    (hd:Fixed D) (hb:Fixed B) (hk:Pure K) {a b:k} (ht:Panel.lift a b K≠0)
    (h₁:rate F 1=K*B) (h₂:rate F 2=K*D)
    (hs:Solid M) (hc:Cleared W) (he:em (axis (rate F 0) K)=M*W) (hw:η G=N*W)
    (hnn:Solid N) : ∃L O Y₀:Aster71.Plane.Cramer.Poly k,Partition N M (lin (em B) (em D)) L O Y₀ := by
  have hQ:η F=Q := by
    rw [p.split,map_add,pderiv_mul,pderiv_X_self,p.left.deriv,p.right.deriv,
      zero_mul,zero_add,zero_add,mul_one]
  obtain ⟨ha,hb'⟩:=parts h.bounds hd hb p.split hQ h₁ h₂
  have hl:=axis_live h hd hb h₁ h₂
  have hMW:M*W≠0:=he ▸ left_ne_zero_of_mul hl
  have hr₁:=first p.left p.right hk p.split ha hb'
  obtain ⟨R,hR⟩:=p.factor
  have hm:η (motion P Q)≠0 := by
    obtain ⟨z,hz⟩:=Finset.card_pos.mp (lt_of_lt_of_le Dp (exposed_size h p))
    obtain ⟨hz',ha'⟩:=mem_filter.mp hz
    intro he
    exact motion_live p.left p.right p.split (h.equation z hz') ha' (scene_slope h z hz')
      (by rw [he,map_zero])
  have hn:R≠0:=by intro hz;rw [hR,hz,mul_zero,map_zero] at hm;exact hm rfl
  have hv':=(motion_cap p.left p.right (le_trans Dp h.total_bounds.1) Dp).2
  have hη:η R=0 := by
    rw [hR,degreeOf_mul_eq p.prime.ne_zero hn,p.linear] at hv'
    exact part_static (by omega)
  rw [hR,pderiv_mul,hη,mul_zero,add_zero,mul_comm] at hr₁
  have hN:N≠0:=by
    intro hz
    rw [hR,pderiv_mul,hη,mul_zero,add_zero,hw,hz,zero_mul,zero_mul] at hm
    exact hm rfl
  letI : GCDMonoid (Aster71.Plane.Cramer.Poly k) := UniqueFactorizationMonoid.toGCDMonoid _
  obtain ⟨Y₀,O,hY,hO,hcop⟩:=_root_.extract_gcd N (lin (em B) (em D))
  let L:=GCDMonoid.gcd N (lin (em B) (em D))
  have hnl:L*Y₀≠0 := hY ▸ hN
  have hL:=left_ne_zero_of_mul hnl
  have hny:=right_ne_zero_of_mul hnl
  have hSL:=hnn.factor hN (show L∣N from ⟨Y₀,hY⟩)
  have hSY:=hnn.factor hN (show Y₀∣N from ⟨L,hY.trans (mul_comm ..)⟩)
  have hr:IsRelPrime Y₀ O:=gcd_isUnit_iff_isRelPrime.mp hcop
  have hw':η G=L*Y₀*W:=hw.trans (congrArg (·*W) hY)
  have hm':=common_drift h.prime h.velocity hs (left_ne_zero_of_mul hMW) hc
    (peel_motion hk p.split ha hb' hR hr₁ he hw' (right_ne_zero_of_mul hMW) hL hO)
  obtain ⟨hy,hx⟩:=drift_log hs hSY hm'
  obtain ⟨H,hH⟩:=hm'
  obtain ⟨hr',hlog⟩:=logged_motion hk p.split ha hb' hR hr₁ he hw' (right_ne_zero_of_mul hMW)
    hL hO (left_ne_zero_of_mul hMW) hH
  refine ⟨L,O,Y₀,hY,hO,hr,hSL,hSY,hr.dvd_of_dvd_mul_left ?_,?_,hx,hy⟩
  · rw [←hr'];exact dvd_mul_left ..
  exact logged_distinct (left_ne_zero_of_mul hMW) hny hH hSY hr p.prime p.linear
    (pure_cleared hk ht) hlog

end Radius
end
section
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)
variable {A B:Four k} {M N W R:Aster71.Plane.Cramer.Poly k}

variable {L O:Aster71.Plane.Cramer.Poly k}
local notation "pc" => Polynomial.C

theorem Solid.zero_part (h:Solid N) : N=em (rate N 0) := by
  apply (Cramer.velocity k).injective
  rw [show Cramer.velocity k (em (rate N 0))=pc (rate N 0) from Cramer.forward_embed _]
  exact Polynomial.eq_C_of_natDegree_eq_zero ((veldeg N).trans h.1)

theorem Solid.rate_div (h:Solid N) (hd:N∣F) (i:ℕ) : rate N 0∣rate F i := by
  obtain ⟨R,hR⟩:=hd
  have hh:Cramer.velocity k N=pc (rate N 0):=
    Polynomial.eq_C_of_natDegree_eq_zero ((veldeg N).trans h.1)
  exact ⟨rate R i, by rw [rate,hR,map_mul,hh,Polynomial.coeff_C_mul];rfl⟩

theorem lin_clear (hr:IsRelPrime U V) : Cleared (lin (em U) (em V)) := by
  intro H hs hn J hj hh
  have hJ:=hs.factor hn hh
  have hw:Cramer.velocity k (lin (em U) (em V))=pc U+pc (2*V)*Polynomial.X := by
    have h (A:Four k) : Cramer.velocity k (em A)=pc A:=Cramer.forward_embed _
    simp [lin,Cramer.velocity_X,h,map_ofNat]
  have h₀:=hJ.rate_div hj 0
  have h₁:=hJ.rate_div hj 1
  change rate J 0∣(Cramer.velocity k (lin (em U) (em V))).coeff 0 at h₀
  change rate J 0∣(Cramer.velocity k (lin (em U) (em V))).coeff 1 at h₁
  rw [hw] at h₀ h₁
  simp at h₀ h₁
  have ht:(2:k)≠0:=by exact_mod_cast mt (CharP.cast_eq_zero_iff k 2130706433 2).mp Dp
  have hu:IsUnit (2:Four k):=by rw [←map_ofNat C 2];exact (isUnit_iff_ne_zero.mpr ht).map C
  have hd:rate J 0∣V:= by
    have hb:2*V∣V:=by simpa using mul_dvd_mul_right (show (2:Four k)∣1 from hu.dvd) V
    exact h₁.trans hb
  exact hJ.zero_part.symm ▸ (hr h₀ hd).map (em)

end Radius
end
section
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)
variable {A B:Four k} {M N W R:Aster71.Plane.Cramer.Poly k}

variable {L O:Aster71.Plane.Cramer.Poly k}
variable {H:Aster71.Plane.Cramer.Poly k}

theorem Partition.strip (h:Partition N M (lin (em (D*U)) (em (D*V))) L O H)
    (hr:IsRelPrime U V) (hn:N≠0) : ∃A:Aster71.Plane.Cramer.Poly k,em D=L*A ∧ IsRelPrime H A := by
  have he:lin (em (D*U)) (em (D*V))=em D*lin (em U) (em V):=by
    simp only [lin,map_mul];ring
  have hl:L≠0:=left_ne_zero_of_mul (show L*H≠0 from h.left ▸ hn)
  have hh:=h.right
  rw [he] at hh
  obtain ⟨R,hR⟩:=(lin_clear hr L h.lower hl).symm.dvd_of_dvd_mul_right ( 
    show L∣em D*lin (em U) (em V) from ⟨O,hh⟩)
  have hO:O=R*lin (em U) (em V) := by
    apply mul_left_cancel₀ hl
    rw [←hh,hR,mul_assoc]
  exact ⟨R,hR,h.cop.of_dvd_right ⟨_,hO⟩⟩

theorem Partition.layers (h:Partition N M (lin (em (D*U)) (em (D*V))) L O H)
    (hr:IsRelPrime U V) (hn:N≠0) (hs:Solid M) (hm:M≠0)
    (hy:degreeOf 0 M<2130706433) (hx:∀i∈M.support,(M.coeff i).natDegree<2130706433) :
    (∃n:ℕ,M∣H^n) ∧ ∃A:Aster71.Plane.Cramer.Poly k, em D=L*A ∧ IsRelPrime M A := by
  obtain ⟨n,hpow⟩:=missing h.ypart h.xpart hs hm hy hx
  obtain ⟨R,hR,hcop⟩:=h.strip hr hn
  exact ⟨⟨n,hpow⟩,R,hR,hcop.pow_left.of_dvd_left hpow⟩

end Radius
end
end Aster71.Plane.Jet
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
set_option linter.all false
open Polynomial Koala29.Contact.Syl
local notation "px" => Polynomial.X
variable {K:Type} [Field K] {P Q H:K[X][X]} {R:K[X]} {d g n:ℕ}
set_option maxHeartbeats 260000
set_option maxRecDepth 5000
theorem high_bound (hf:fiber P≠0) (hp:Koala29.Contact.Syl.ordinary P g) : g≤P.natDegree := by
  have hh:=natDegree_le_of_dvd (ordinary_fiber hp) hf
  rw [natDegree_X_pow] at hh
  exact hh.trans (natDegree_map_le ..)

theorem high_live (h:Sharp H n) : fiber H≠0 := by
  intro hz
  apply h.top
  rw [←fiber_coeff,hz,coeff_zero]

theorem high_saturation (hp:ExactAt P g) (h:Sharp H H.natDegree) (hd:P∣H) :
    g=P.natDegree := by
  obtain ⟨Q,rfl⟩:=hd
  have hf:=high_live h
  have hh:P*Q≠0:=by
    intro he
    exact hf (by simp [he,fiber])
  rw [fiber_mul] at hf
  have hv:=high_bound (left_ne_zero_of_mul hf) hp.low
  have hu:=high_bound (right_ne_zero_of_mul hf) (ordinary_tail hp h.low)
  rw [natDegree_mul (left_ne_zero_of_mul hh) (right_ne_zero_of_mul hh)] at hu
  omega

theorem high_power (hp:ExactAt P g) (h:Sharp H H.natDegree) (hd:P∣H^d) :
    g=P.natDegree := by
  apply high_saturation hp _ hd
  rw [natDegree_pow]
  exact h.pow _


end Aster71.Plane.Cubic.Grid.Arc
end
noncomputable section
namespace Aster71.Plane.Jet
set_option linter.all false
open MvPolynomial Finset Sieve Cubic.Grid.Arc Cubic.Grid.Arc.Tag QuadTaylor.Euler.Simple
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Aster71.Plane.Cramer.Poly k}
local notation "em" => Cramer.embed k
section
variable {U V D K Z₀:Four k} {d b l:ℕ}
variable [Infinite k] [CharP k 2130706433]
variable {g:k→Polynomial k} {S T:k→k} {α:Type} {Γ:Finset k} {I:Finset α}
  {site value:α→k}
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
section
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)
variable {A B:Four k} {M N W R:Aster71.Plane.Cramer.Poly k}

variable {L O:Aster71.Plane.Cramer.Poly k}
open Koala29.Contact.Syl
variable {H:Aster71.Plane.Cramer.Poly k} {a r:k} {m:ℕ}

theorem Partition.ground (h:Partition N M (lin (em (D*U)) (em (D*V))) L O H)
    (hr:IsRelPrime U V) (hn:N≠0)
    (he:em (D*V)∣N*θ (em (D*V))) (hs:Solid (em (D*V))) (hd:em (D*V)≠0)
    (hy:degreeOf 0 (em (D*V))<2130706433) :
    ∃ (B:Polynomial k) (n:ℕ), B≠0 ∧ em D∣L^n*C B := by
  obtain ⟨T,hT,ha,_⟩:=head_coeff he hs hd hy
  obtain ⟨A,hA,hcop⟩:=h.strip hr hn
  rw [h.left,mul_pow,mul_right_comm] at ha
  let d:=degreeOf 0 (em (D*V))
  have hdv:A∣em (D*V):=by rw [map_mul,hA];exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  have hh:A∣L^d*C T:=hcop.symm.pow_right.dvd_of_dvd_mul_right (hdv.trans ha)
  exact ⟨T,d+1,hT,by rw [hA,pow_succ',mul_assoc]; exact mul_dvd_mul_left _ hh⟩



end Radius
end
section
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)
variable {A B:Four k} {M N W R:Aster71.Plane.Cramer.Poly k}

variable {L O:Aster71.Plane.Cramer.Poly k}
open Koala29.Contact.Syl
variable {H J E T₀:Aster71.Plane.Cramer.Poly k} {n:ℕ}

structure Sheet (H M:Aster71.Plane.Cramer.Poly k) : Prop where
  live : M≠0
  free : Squarefree H
  floor : H∣M
  roof : ∃n:ℕ, M∣H^n

theorem Sheet.root_ne (h:Sheet H M) : H≠0 := ne_zero_of_dvd_ne_zero h.live h.floor

theorem Sheet.flat (h:Sheet H M) (hc:degreeOf 0 H=0) : degreeOf 0 M=0 := by
  obtain ⟨i,hi⟩:=h.roof
  have he:=degree_dvd hi (pow_ne_zero _ h.root_ne) 0
  rw [degreeOf_pow_eq _ _ _ h.root_ne,hc,mul_zero] at he
  exact Nat.eq_zero_of_le_zero he

theorem prime_section (h:0<degreeOf 0 H) :
    ∃P:Aster71.Plane.Cramer.Poly k,Prime P ∧ 0<degreeOf 0 P ∧ P∣H := by
  induction H using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simp at h
  | h₂ B hu =>
    have he:=degree_dvd (show B∣1 from hu.dvd) one_ne_zero 0
    simp at he
    omega
  | h₃ B P hn hp ih =>
    by_cases hx:0<degreeOf 0 P
    · exact ⟨P,hp,hx,dvd_mul_right ..⟩
    rw [degreeOf_mul_eq hp.ne_zero hn] at h
    obtain ⟨A,hA,hy,hv⟩:=ih (by omega)
    exact ⟨A,hA,hy,dvd_mul_of_dvd_right hv _⟩

theorem Sheet.peel (h:Sheet (P*H) M) (hp:Prime P) :
    ∃r:ℕ, ∃B:Aster71.Plane.Cramer.Poly k,0<r ∧ M=P^r*B ∧ IsRelPrime P H ∧ IsRelPrime P B ∧ Sheet H B := by
  obtain ⟨B,hB,hpB⟩:=(FiniteMultiplicity.of_not_isUnit hp.not_unit h.live).exists_eq_pow_mul_and_not_dvd
  have hr:0< multiplicity P M:=by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,pow_zero,one_mul] at hB
    exact hpB (hB ▸ (dvd_mul_right P H).trans h.floor)
  have hc:IsRelPrime P H:=by
    apply hp.irreducible.isRelPrime_iff_not_dvd.mpr
    intro he
    exact hp.not_unit (h.free P (mul_dvd_mul_left _ he))
  have hb:=hp.irreducible.isRelPrime_iff_not_dvd.mpr hpB
  refine ⟨_,B,hr,hB,hc,hb,right_ne_zero_of_mul (hB ▸ h.live),fun A ha=>?_,?_,?_⟩
  · exact h.free _ (dvd_mul_of_dvd_right ha _)
  · apply hc.symm.pow_right.dvd_of_dvd_mul_left
    rw [←hB]
    exact (dvd_mul_left ..).trans h.floor
  obtain ⟨u,hu⟩:=h.roof
  rw [mul_pow] at hu
  exact ⟨u,hb.symm.pow_right.dvd_of_dvd_mul_left ((show B∣M by rw [hB];exact dvd_mul_left ..).trans hu)⟩

end Radius
end
section
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)
variable {A B:Four k} {M N W R:Aster71.Plane.Cramer.Poly k}

variable {L O:Aster71.Plane.Cramer.Poly k}
open Koala29.Contact.Syl
variable {H J E T₀:Aster71.Plane.Cramer.Poly k} {n:ℕ}

theorem Sheet.next (h:Sheet H M) (hd:0<degreeOf 0 H) :
    ∃ (P Q B:Aster71.Plane.Cramer.Poly k) (e:ℕ),Prime P ∧ 0<degreeOf 0 P ∧ H=P*Q ∧ M=P^e*B ∧ 0<e ∧
      IsRelPrime P Q ∧ IsRelPrime P B ∧ Sheet Q B ∧ degreeOf 0 Q<degreeOf 0 H := by
  obtain ⟨P,hp,hy,Q,hQ⟩:=prime_section hd
  subst H
  obtain ⟨e,B,hpos,hB,hr,hc,hs⟩:=h.peel hp
  exact ⟨P,Q,B,e,hp,hy,rfl,hB,hpos,hr,hc,hs,
    by rw [degreeOf_mul_eq hp.ne_zero hs.root_ne];omega⟩

theorem Sheet.induct_sections {C₀: Aster71.Plane.Cramer.Poly k→Aster71.Plane.Cramer.Poly k→Prop}
    (base:∀H M:Aster71.Plane.Cramer.Poly k,Sheet H M→degreeOf 0 H=0→degreeOf 0 M=0→C₀ H M)
    (step:∀P Q B:Aster71.Plane.Cramer.Poly k,∀e:ℕ,Prime P→0<degreeOf 0 P→0<e→IsRelPrime P Q→
      IsRelPrime P B→Sheet Q B→C₀ Q B→C₀ (P*Q) (P^e*B))
    (h:Sheet H M) : C₀ H M := by
  induction hdeg:degreeOf 0 H using Nat.strong_induction_on generalizing H M with
  | ind n ih =>
    by_cases hv:degreeOf 0 H=0
    · exact base H M h hv (h.flat hv)
    obtain ⟨P,Q,B,e,hp,hy,hQ,hB,hpos,hr,hc,hs,hl⟩:=h.next (by omega)
    subst H M
    exact step P Q B e hp hy hpos hr hc hs (ih _ (hl.trans_eq hdeg) hs rfl)

theorem Sheet.linear (h:Sheet H M) (hd:degreeOf 0 H=1) :
    ∃ P Q B:Aster71.Plane.Cramer.Poly k, Prime P ∧ degreeOf 0 P=1 ∧ H=P*Q ∧ M=P^(degreeOf 0 M)*B ∧
      degreeOf 0 Q=0 ∧ degreeOf 0 B=0 ∧ Sheet Q B := by
  obtain ⟨P,Q,B,e,hp,hy,hQ,hB,hpos,hr,hc,hs,hl⟩:=h.next (by omega)
  have hq:degreeOf 0 Q=0:=by omega
  have hh:=hs.flat hq
  rw [hQ,degreeOf_mul_eq hp.ne_zero hs.root_ne] at hd
  have he:degreeOf 0 P=1:=by omega
  have hv:degreeOf 0 M=e:=by
    rw [hB,degreeOf_mul_eq (pow_ne_zero _ hp.ne_zero) hs.live,degreeOf_pow_eq _ _ _ hp.ne_zero,
      he,hh,mul_one,add_zero]
  exact ⟨P,Q,B,hp,he,hQ,by rw [hv,hB],hq,hh,hs⟩

theorem Partition.frame (h:Partition N M (lin (em (D*U)) (em (D*V))) L O H)
    (hr:IsRelPrime U V) (hn:N≠0) (hs:Solid M) (hm:M≠0)
    (hy:degreeOf 0 M<2130706433) (hx:∀i∈M.support,(M.coeff i).natDegree<2130706433) :
    Sheet H M ∧ ∃A:Aster71.Plane.Cramer.Poly k, em D=L*A ∧ IsRelPrime M A := by
  obtain ⟨hh,ha⟩:=h.layers hr hn hs hm hy hx
  exact ⟨⟨hm,h.distinct,h.split,hh⟩,ha⟩

end Radius
end
end
section
variable {U V D K Zeta:Four k} {d b l:ℕ}
variable [Infinite k] [CharP k 2130706433]
variable {g:k→Polynomial k} {S T:k→k} {α:Type} {Γ:Finset k} {I:Finset α}
  {site value:α→k}
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
namespace Radius
open Panel
variable {A B:Four k} {a t:k} {M N W:Aster71.Plane.Cramer.Poly k}
local notation "η" => pderiv (2:Fin 4)

theorem stem_bound (hA:Aster71.Plane.Cubic.Grid.Arc.Short A) (hK:Aster71.Plane.Cubic.Grid.Arc.Short K) (hk:Tag.Pure K)
    (hn:lift a t K≠0)
    (hp:axisPanel (cs (shade K A a t)) (ct (shade K A a t)) (cu (shade K A a t))≠0)
    (hd:Fixed D) (hu:Fixed U) (hv:Fixed V) (hnv:V≠0) (hr:IsRelPrime U V)
    (hc:Central U V (centerPoly A K D U V)) (ht:LastAxis U V (centerPoly A K D U V))
    (hm:Solid M) (hf:em (axis A K)=M*W) :
    ∃J:Four k,J≠0 ∧ stem (rate W 0)=V*J ∧ degreeOf 1 J+degreeOf 1 V+2≤2*degreeOf 0 W := by
  have hfixed:Fixed (rate M 0):=⟨Nat.eq_zero_of_le_zero ((rate_limit M 0 2 Dp).trans hm.2.1.le),
    Nat.eq_zero_of_le_zero ((rate_limit M 0 3 Dp).trans hm.2.2.le)⟩
  have he:axis A K=rate M 0*rate W 0 := by
    have he:=Cramer.forward_embed (axis A K)
    change Cramer.velocity k (em (axis A K))=Polynomial.C (axis A K) at he
    rw [hf,map_mul,show Cramer.velocity k M=Polynomial.C (rate M 0) from
      Polynomial.eq_C_of_natDegree_eq_zero ((veldeg M).trans hm.1)] at he
    have hg:=congrArg (fun p:Polynomial (Four k) => p.coeff 0) he
    simpa only [Polynomial.coeff_C_mul,Polynomial.coeff_C_zero,rate] using hg.symm
  obtain ⟨J,hj,hJ,hL⟩:=stem_dvd hA hK hk hn hp hd hu hv hnv hr hc ht hfixed he
  exact ⟨J,hj,hJ,hL.trans (Nat.mul_le_mul_left _ (rate_limit W 0 1 Dp))⟩

theorem eta_load (hh:degreeOf 2 G=1) (he:η G=N*W) :
    N≠0 ∧ W≠0 ∧ degreeOf 0 N+degreeOf 0 W+1≤weightedTotalDegree total G := by
  have hh':η G≠0 := by
    by_contra hz
    have hz':degreeOf 2 G=0 := by
      apply Nat.eq_zero_of_le_zero
      refine degreeOf_le_iff.mpr fun i hi => ?_
      have hx: i 2 ≤ 1 := (monomial_le_degreeOf _ hi).trans hh.le
      by_contra! h
      have hk:i 2=1:=by omega
      let j:=i-Finsupp.single 2 1
      have hle:Finsupp.single 2 1 ≤ i:=by
        intro s
        by_cases hs:s=2 <;> simp [Finsupp.single_apply,hs,hk]
      have he:j+Finsupp.single 2 1=i:=tsub_add_cancel_of_le hle
      have hzero:(η G).coeff j=0 := by simp [hz]
      have hj:j 2=0:=by simp [j,hk]
      simp [coeff_pderiv,he,hj,mem_support_iff.mp hi] at hzero
    omega
  have hl:degreeOf 0 (η G)+1≤weightedTotalDegree total G := by
    obtain ⟨i,hi,hs⟩:=Finset.exists_mem_eq_sup (η G).support (support_nonempty.mpr hh') (fun u=>u 0)
    have h:i+Finsupp.single 2 1∈G.support := by
      by_contra hn
      apply mem_support_iff.mp hi
      simp [coeff_pderiv,notMem_support_iff.mp hn]
    have hx:=le_weightedTotalDegree total h
    simp [total_eq,Finsupp.single_apply] at hx
    rw [←degreeOf_eq_sup] at hs
    omega
  rw [he] at hh' hl
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hh') (right_ne_zero_of_mul hh')] at hl
  exact ⟨left_ne_zero_of_mul hh',right_ne_zero_of_mul hh',hl⟩

end Radius
end
end Aster71.Plane.Jet
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
set_option linter.all false
open Polynomial Koala29.Contact.Syl
local notation "px" => Polynomial.X
variable {K:Type} [Field K] {D M N H:K[X][X]} {d m q p:ℕ}
set_option maxHeartbeats 260000
set_option maxRecDepth 5000
private theorem euler_div {A:K[X]} (h:px^d∣A) :
    px^(d+1)∣px*A.derivative - (d:K[X])*A := by
  obtain ⟨P,rfl⟩:=h
  refine ⟨P.derivative,?_⟩
  rw [derivative_mul,derivative_X_pow]
  cases d with
  | zero => simp
  | succ d => rw [Nat.succ_sub_one,map_natCast,pow_succ',pow_succ'];ring

private theorem euler_three {A B E:K[X]} (ha:px^d∣A) (hb:px^m∣B) (he:px^q∣E)
    (h:px^(d+m+q+1)∣px*(B*E*A.derivative+A*B*E.derivative-A*E*B.derivative)-
      ((q:K[X])+(p:K[X])-2)*(A*B*E)) :
    px^(d+m+q+1)∣((d:K[X])+2-((m:K[X])+(p:K[X])))*(A*B*E) := by
  have h₁:=mul_dvd_mul (mul_dvd_mul hb he) (euler_div ha)
  have h₂:=mul_dvd_mul (mul_dvd_mul ha hb) (euler_div he)
  have h₃:=mul_dvd_mul (mul_dvd_mul ha he) (euler_div hb)
  rw [←pow_add,←pow_add,show m+q+(d+1)=d+m+q+1 by omega] at h₁
  rw [←pow_add,←pow_add,show d+m+(q+1)=d+m+q+1 by omega] at h₂
  rw [←pow_add,←pow_add,show d+q+(m+1)=d+m+q+1 by omega] at h₃
  convert dvd_add (dvd_sub (dvd_sub h h₁) h₂) h₃ using 1
  ring


end Aster71.Plane.Cubic.Grid.Arc
end
noncomputable section
namespace Aster71.Plane.Jet
set_option linter.all false
open MvPolynomial Finset Sieve Cubic.Grid.Arc Cubic.Grid.Arc.Tag QuadTaylor.Euler.Simple
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Aster71.Plane.Cramer.Poly k}
local notation "em" => Cramer.embed k
section
variable {U V D K Z₀:Four k} {d b l:ℕ}
variable [Infinite k] [CharP k 2130706433]
variable {g:k→Polynomial k} {S T:k→k} {α:Type} {Γ:Finset k} {I:Finset α}
  {site value:α→k}
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)
variable {A B:Four k} {M N W R:Aster71.Plane.Cramer.Poly k}

open Cramer (Frozen incl)
open Koala29.Contact.Syl
local notation "px" => Polynomial.X
local notation "pc" => Polynomial.C
local notation "pc₂" => Polynomial.C.comp Polynomial.C
variable {a r:k} {m n q p:ℕ}

def probeC (a:k) : Polynomial k→+* Polynomial (Polynomial (Frozen k)) := (chartAt a 0).comp C
def stage (a r:k) : Aster71.Plane.Cramer.Poly k→+* Polynomial (Polynomial (Frozen k)) :=
  eval₂Hom (probeC a) ![px+pc (pc (Aster71.Plane.Cramer.incl k r)),0,0,0]
def aperture (a:k) : Aster71.Plane.Cramer.Poly k→+* Polynomial (Polynomial (Frozen k)) :=
  eval₂Hom (probeC a) ![0,(px:Polynomial (Polynomial (Frozen k))),0,0]

theorem probe_eq (a:k) (u:Polynomial k) :
    probeC a u=pc (Polynomial.taylor (Aster71.Plane.Cramer.incl k a) (u.map (Aster71.Plane.Cramer.incl k))) :=
  chartAt_base a 0 u

theorem probe_tick (a:k) : probeC a (px-pc a)=pc px := by
  rw [probe_eq,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,map_sub,
    Polynomial.taylor_X,Polynomial.taylor_C,add_sub_cancel_right]

theorem stage_solid (a r:k) (h:Solid F) : stage a r F=chartAt a r F := by
  have hX:chartAt a r (MvPolynomial.X 0)=px+pc (pc (Aster71.Plane.Cramer.incl k r)) := by
    rw [Aster71.Plane.Cubic.Grid.Arc.chartAt,RingHom.comp_apply]
    have hx:atSpeed (RingHom.id k) 0 (MvPolynomial.X 0)=MvPolynomial.X 1 := by simp [atSpeed]
    rw [hx,Aster71.Plane.Cubic.Grid.Arc.spot,RingHom.comp_apply]
    have hp:Cramer.polar k (MvPolynomial.X 1)=px := by simp [Cramer.polar]
    rw [hp,moved_def,Polynomial.map_X,Polynomial.taylor_X]
  have he:eval₂Hom (probeC a) (fun i=>chartAt a r (MvPolynomial.X i))=chartAt a r := by
    apply MvPolynomial.ringHom_ext
    · intro c;simp only [eval₂Hom_C,probe_eq,chartAt_base]
    intro i;exact eval₂Hom_X' _ _ _
  conv_rhs => rw [←he]
  apply eval₂Hom_congr' rfl _ rfl
  intro i hi _
  have hh:=mem_vars_iff_degreeOf_ne_zero.mp hi
  fin_cases i
  · exact hX.symm
  · exact (hh h.1).elim
  · exact (hh h.2.1).elim
  · exact (hh h.2.2).elim


end Radius
end
section
set_option maxHeartbeats 180000
set_option maxRecDepth 4500
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)
variable {A B:Four k} {M N W R:Aster71.Plane.Cramer.Poly k}

open Cramer (Frozen incl)
open Koala29.Contact.Syl
local notation "px" => Polynomial.X
local notation "pc" => Polynomial.C
local notation "pc₂" => Polynomial.C.comp Polynomial.C
variable {a r:k} {m n q p:ℕ}
theorem aperture_tick (a:k) : aperture a (tick a)=pc px := by
  rw [tick,aperture,eval₂Hom_C,probe_tick]

theorem aperture_ray (a r:k) (h:degreeOf 1 F=0) :
    aperture a (ray a r F)=zoom (stage a r F) := by
  let L : Polynomial (Polynomial (Frozen k))→+*Polynomial (Polynomial (Frozen k)) :=
    Polynomial.compRingHom (pc px*px)
  let U:=px+pc (pc (Aster71.Plane.Cramer.incl k r))
  let P:=eval₂Hom (probeC a) ![L U,px,0,0]
  have hp:(aperture a).comp (ray a r)=P := by
    apply MvPolynomial.ringHom_ext
    · intro c;simp [aperture,ray,P]
    intro i
    fin_cases i
    · have ht:aperture a (MvPolynomial.X 1)=px := by simp [aperture]
      have h0:ray a r (MvPolynomial.X 0)=C (pc r)+tick a*MvPolynomial.X 1 := by simp [ray]
      change (aperture a).comp (ray a r) (MvPolynomial.X 0)=P (MvPolynomial.X 0)
      rw [RingHom.comp_apply,h0]
      rw [map_add,map_mul,ht,aperture_tick]
      simp [P,L,U,aperture,probe_eq,Polynomial.add_comp,Polynomial.X_comp,Polynomial.C_comp]
      exact add_comm ..
    all_goals simp [aperture,ray,P]
  have hq:L.comp (stage a r)=eval₂Hom (probeC a) ![L U,0,0,0] := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply,stage,eval₂Hom_C,eval₂Hom_C,probe_eq]
      exact Polynomial.C_comp
    intro i
    fin_cases i <;> simp [stage,U]
  change (aperture a).comp (ray a r) F=L.comp (stage a r) F
  rw [hp,hq]
  apply eval₂Hom_congr' rfl _ rfl
  intro i hi _
  have hh:=mem_vars_iff_degreeOf_ne_zero.mp hi
  fin_cases i
  · rfl
  · exact (hh h).elim
  · rfl
  · rfl

theorem ray_low (a r:k) (h:degreeOf 1 F=0) (hv:tick a^n∣ray a r F) :
    Koala29.Contact.Syl.ordinary (stage a r F) n := by
  have hh:=map_dvd (aperture a) hv
  rw [map_pow,aperture_tick,aperture_ray a r h] at hh
  exact ordinary_iff.mpr hh

end Radius
end
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)
variable {A B:Four k} {M N W R:Aster71.Plane.Cramer.Poly k}

variable {H E:Aster71.Plane.Cramer.Poly k}

theorem derivative_drift (hv:degreeOf 1 P=0) : δ (drift P)=θ P := by
  have hd:degreeOf 1 (dx P)=0:=Nat.eq_zero_of_le_zero ((dx_bound ..).trans hv.le)
  have hp:degreeOf 1 (θ P)=0 := Nat.eq_zero_of_le_zero ((part_bound ..).trans ((Nat.sub_le ..).trans hv.le))
  rw [drift,map_add,pderiv_mul,pderiv_X_self,part_static hd,part_static hp]
  ring

def riseTerm (E M N:Aster71.Plane.Cramer.Poly k) := M*N*θ E+E*M*θ N-E*N*θ M

theorem rise_velocity (h:Balance E (M*W) G) (hη:η G=N*W) (hk:kick G=W*H)
    (hw:W≠0) (hv:degreeOf 1 W=0) (hn:Solid N) :
    E*M*δ H=riseTerm E M N := by
  have ht:degreeOf 1 (η G)=0:=by
    rw [hη]
    exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le ..).trans (by rw [hv,hn.1]))
  have he:=congrArg (δ) hk
  rw [kick,map_add,derivative_drift ht,pderiv_mul,part_static hv,hη,pderiv_mul] at he
  rw [Balance,hη,pderiv_mul] at h
  apply mul_right_cancel₀ (pow_ne_zero 2 hw)
  rw [riseTerm]
  linear_combination -h - E*M*W * he

theorem kick_width (hh:weightedTotalDegree heat G=2)
    (h:degreeOf 1 (η G)=0) (hw:W≠0) (hk:kick G=W*H) :
    degreeOf 1 H≤1 := by
  by_cases hz:H=0
  · simp [hz]
  apply (degree_dvd (dvd_mul_left _ _) (mul_ne_zero hw hz) 1).trans
  rw [←hk,kick]
  apply (degreeOf_add_le ..).trans
  apply max_le
  · have hv:degreeOf 1 G≤2:=by
      apply degreeOf_le_iff.mpr
      intro i hi
      have he:=(le_weightedTotalDegree heat hi).trans hh.le
      rw [heat_eq] at he
      omega
    exact (part_bound ..).trans (by simp;omega)
  rw [drift]
  apply (degreeOf_add_le ..).trans
  apply max_le ((dx_bound ..).trans (h.le.trans Dp))
  apply (degreeOf_mul_le ..).trans
  have hp:degreeOf 1 (θ (η G))≤0:=(part_bound ..).trans ((Nat.sub_le ..).trans h.le)
  rw [degreeOf_X,if_pos rfl]
  omega

end Radius
end
section
set_option maxHeartbeats 180000
set_option maxRecDepth 4500
section
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)
variable {A B:Four k} {M N W R:Aster71.Plane.Cramer.Poly k}

open Cramer (Frozen incl)
open Koala29.Contact.Syl
local notation "px" => Polynomial.X
local notation "pc" => Polynomial.C
local notation "pc₂" => Polynomial.C.comp Polynomial.C
variable {a r:k} {m n q p:ℕ}
variable {H E:Aster71.Plane.Cramer.Poly k}

theorem linear_kick (hh:degreeOf 1 H≤1) :
    ∃R:Aster71.Plane.Cramer.Poly k, degreeOf 1 R=0 ∧ H=R+MvPolynomial.X 1*δ H := by
  have hv: (Cramer.velocity k H).natDegree≤1 := (veldeg H).trans_le hh
  have he:=Match.as_quad (hv.trans Dp)
  simp only [Match.quad,Polynomial.coeff_eq_zero_of_natDegree_lt (show
    (Cramer.velocity k H).natDegree<2 by omega),map_zero,zero_mul,zero_add] at he
  apply_fun (Cramer.velocity k).symm at he
  simp only [RingEquiv.symm_apply_apply,map_add,map_mul,Cramer.from_C,Cramer.from_X] at he
  refine ⟨em (rate H 0),Nat.eq_zero_of_le_zero (Cramer.degree_embed _ _),?_⟩
  have hp:=congrArg (δ) he
  rw [map_add,pderiv_mul,pderiv_X_self,vv_embed,vv_embed] at hp
  rw [hp]
  exact he.trans (by rw [rate];ring)

theorem kick_tail (h:tick a^(q+p+1)∣tube a r G)
    (hq:η G=N*W) (hk:kick G=W*H) (hw₀:tick a^p∣ray a r W) (hw:¬tick a^(p+1)∣ray a r W) :
    tick a^(q+1)∣tick a*ray a r H-((q:Aster71.Plane.Cramer.Poly k)+(p:Aster71.Plane.Cramer.Poly k)-2)*ray a r N := by
  have ht:=separate h hq hk
  rw [Nat.cast_add,show q+p+1=p+(q+1) by omega,pow_add] at ht
  have h₀:Prime (tick a):=(prime_C_iff _).mpr (Polynomial.prime_X_sub_C a)
  obtain ⟨L,hL⟩:=hw₀
  have hb:¬tick a∣L:=by
    intro hv
    apply hw
    rw [pow_succ,hL]
    exact mul_dvd_mul_left _ hv
  rw [hL,mul_assoc,mul_dvd_mul_iff_left (pow_ne_zero p h₀.ne_zero)] at ht
  exact (h₀.irreducible.isRelPrime_iff_not_dvd.mpr hb).pow_left.dvd_of_dvd_mul_left ht

end Radius
end
section
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)
variable {A B:Four k} {M N W R:Aster71.Plane.Cramer.Poly k}

open Cramer (Frozen incl)
open Koala29.Contact.Syl
local notation "px" => Polynomial.X
local notation "pc" => Polynomial.C
local notation "pc₂" => Polynomial.C.comp Polynomial.C
variable {a r:k} {m n q p:ℕ}
variable {H E:Aster71.Plane.Cramer.Poly k}


end Radius
end
section
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)
variable {A B:Four k} {M N W R:Aster71.Plane.Cramer.Poly k}

open Cramer (Frozen incl)
open Koala29.Contact.Syl
local notation "px" => Polynomial.X
local notation "pc" => Polynomial.C
local notation "pc₂" => Polynomial.C.comp Polynomial.C
variable {a r:k} {m n q p:ℕ}
variable {H E:Aster71.Plane.Cramer.Poly k}


theorem sharp_natural {K:Type} [Field K] [CharP K 2130706433] (h:d<2130706433)
    (e:m<2130706433) (hc:(d:K)=m) : d=m := by
  have helper (u v:ℕ) (hu:u<2130706433) (hs:v≤u) (hh:(u:K)=(v:K)) : u=v := by
    by_contra hz
    have he:((u-v:ℕ):K)=0:=by rw [Nat.cast_sub hs,hh,sub_self]
    exact (show u-v<2130706433 by omega).not_ge (Nat.le_of_dvd (by omega)
      ((CharP.cast_eq_zero_iff K 2130706433 _).mp he))
  rcases le_total m d with he|he
  · exact helper _ _ h he hc
  exact (helper _ _ e he hc.symm).symm


end Radius
end
end
end
section
variable {U V D K Zeta:Four k} {d b l:ℕ}
variable [Infinite k] [CharP k 2130706433]
variable {g:k→Polynomial k} {S T:k→k} {α:Type} {Γ:Finset k} {I:Finset α}
  {site value:α→k}
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
section
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
variable {A B:Four k} {M R:Aster71.Plane.Cramer.Poly k}

local notation "θ" => pderiv (0:Fin 4)
theorem slab_der (B D:Four k) :
    δ (δ (drift (slab B D)))=2*drift (em D)+2*θ (lin (em B) (em D)) := by
  have h₀:dx (1: Aster71.Plane.Cramer.Poly k)=0 := by rw [←map_one C,dx_C,Polynomial.derivative_one,map_zero]
  have hv:drift (MvPolynomial.X 1 :Aster71.Plane.Cramer.Poly k)=0 := by
    have hh:dx (MvPolynomial.X 1 :Aster71.Plane.Cramer.Poly k)=0 := by simpa [h₀] using dx_mul_X (1:Aster71.Plane.Cramer.Poly k) 1
    rw [drift,hh,pderiv_X_of_ne (by decide:(1:Fin 4)≠0),mul_zero,add_zero]
  have ha (R S:Aster71.Plane.Cramer.Poly k) : drift (R+S)=drift R+drift S := by
    rw [drift,dx_add,map_add,drift,drift]
    ring
  have ht:θ (2:Aster71.Plane.Cramer.Poly k)=0 :=by rw [←map_ofNat C 2,pderiv_C]
  simp only [slab,lin,pow_two,ha,drift_product,hv,drift_embed,vy_embed,map_sub,map_mul,map_add,
    pderiv_mul,vv_embed,pderiv_X_self,pderiv_X_of_ne (by decide:(1:Fin 4)≠0),
    Derivation.map_one_eq_zero,map_zero,ht,mul_zero,zero_mul,zero_add,add_zero,mul_one,one_mul]
  ring

def Spun (B D M G:Aster71.Plane.Cramer.Poly k) : Prop :=
  let L:=lin B D
  2*D*M*η G*(drift D+θ L)-2*D^2*η G*drift M-
    L*η G*(D*θ M+M*θ D)=4*D^2*M*δ G

theorem spun {A B W:Aster71.Plane.Cramer.Poly k} (h:Balance A M G) (hm:M≠0)
    (hr:R*η G=lin B A*M) (hw:W*η G=2*M*A)
    (he:R*δ (δ G)+2*W*δ G=M*(2*drift A+2*θ (lin B A))-2*A*drift M-2*lin B A*θ M) :
    Spun B A M G := by
  dsimp only [Spun]
  linear_combination - A*η G * he + η G*h.swap hm hr + 2*A*δ G*hw

theorem scene_spun (h:Scene Γ g S T I site value F)
    (p:Projected Γ g S T F P Q G (weightedTotalDegree Cramer.total F) 2)
    (hh:weightedTotalDegree heat G=2) (ht:degreeOf 3 G=2)
    (hd:Fixed D) (hb:Fixed B) (hk:Tag.Pure K)
    (h₁:rate F 1=K*B) (h₂:rate F 2=K*D)
    : Spun (em B) (em D) (em (axis (rate F 0) K)) G := by
  have hQ:η F=Q := by
    rw [p.split,map_add,pderiv_mul,pderiv_X_self,p.left.deriv,p.right.deriv,
      zero_mul,zero_add,zero_add,mul_one]
  obtain ⟨ha,hb'⟩:=parts h.bounds hd hb p.split hQ h₁ h₂
  obtain ⟨hu,hv⟩:=width_pair hk p.split ha hb'
  have hh':=heat_bound p.left p.right hu hv
  have hl:=axis_live h hd hb h₁ h₂
  have hL:=(motion_extract p.left p.right hk p.split ha hb').1
  have h₂k:(2:k)≠0:=by exact_mod_cast mt (CharP.cast_eq_zero_iff k 2130706433 2).mp Dp
  have h₂p:(2:Aster71.Plane.Cramer.Poly k)≠0:=by
    rw [←map_ofNat C 2,←map_ofNat Polynomial.C 2]
    exact (map_ne_zero_iff C (C_injective _ _)).mpr (Polynomial.C_ne_zero.mpr h₂k)
  have hx:2*em (axis (rate F 0) K)*em D≠0 := by rw [mul_assoc];exact mul_ne_zero h₂p hl
  have hn:motion P Q≠0 := by intro hz;rw [hz,map_zero,map_zero] at hL;exact hx hL.symm
  obtain ⟨R,hR⟩:=p.factor
  have hr:R≠0:=right_ne_zero_of_mul (hR ▸ hn)
  obtain ⟨hsize,hv'⟩:=motion_cap p.left p.right (le_trans Dp h.total_bounds.1) Dp
  have ht':degreeOf 3 (motion P Q)≤degreeOf 3 G := by
    rw [ht]
    exact ((size_iff ..).mp hsize).2.2
  obtain ⟨hδ,hhδ⟩:=lever hh' hh hn hR ht'
  have hw':=hhδ.symm.trans hL
  have hη:η R=0 := by
    rw [hR,degreeOf_mul_eq p.prime.ne_zero hr,p.linear] at hv'
    exact part_static (by omega)
  have hr₁:=first p.left p.right hk p.split ha hb'
  rw [hR,pderiv_mul,hη,mul_zero,add_zero,mul_comm] at hr₁
  have he:=(split_second hδ hR).trans (second hk p.split ha hb')
  rw [slab_der] at he
  exact spun (scene_balance h p hh hd hb hk h₁ h₂) (left_ne_zero_of_mul hl) hr₁ hw' he
end Radius
end
section
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)
variable {A B E M W H:Aster71.Plane.Cramer.Poly k} {a r:k} {m q:ℕ}
theorem ray_turn (a r:k) (F:Aster71.Plane.Cramer.Poly k) :
    δ (ray a r F)=ray a r (δ F)+tick a*ray a r (θ F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [ray]
  | add P Q hp hq =>
    simp only [map_add] at *
    linear_combination hp+hq
  | mul_X P i hp =>
    have hm:δ (ray a r (MvPolynomial.X i))=
        ray a r (δ (MvPolynomial.X i))+tick a*ray a r (θ (MvPolynomial.X i)):=by
      fin_cases i <;> simp [ray,tick,pderiv_X,Pi.single_apply,pderiv_mul]
    simp only [map_mul,pderiv_mul,map_add]
    linear_combination ray a r (MvPolynomial.X i)*hp+ray a r P*hm

theorem turn_speed (h:tick a^d∣ray a r E) (hv:δ E=0) : tick a^d∣tick a*ray a r (θ E) := by
  have hx:=tick_dvd h 1
  rwa [ray_turn,hv,map_zero,zero_add] at hx

theorem turn_line (h:tick a^d∣ray a r (lin B E)) (hb:δ B=0) (he:δ E=0) :
    tick a^d∣2*ray a r E+tick a*ray a r (θ (lin B E)) := by
  have hh:δ (lin B E)=2*E:=by
    have h₂:δ (2:Aster71.Plane.Cramer.Poly k)=0:=by rw [←map_ofNat C 2,pderiv_C]
    rw [lin,map_add,pderiv_mul,pderiv_mul,h₂,hb,he,pderiv_X_self];ring
  have hx:=tick_dvd h 1
  rwa [ray_turn,hh,map_mul,map_ofNat] at hx

def ExactRay (a r:k) (W:Aster71.Plane.Cramer.Poly k) (m:ℕ) : Prop :=
  tick a^m∣ray a r W ∧ ¬ tick a^(m+1)∣ray a r W

theorem ExactRay.mul (h:ExactRay a r E d) (hm:ExactRay a r M m) :
    ExactRay a r (E*M) (d+m) := by
  have hp:Prime (tick a):=(prime_C_iff _).mpr (Polynomial.prime_X_sub_C a)
  constructor
  · rw [map_mul,pow_add];exact mul_dvd_mul h.1 hm.1
  rw [map_mul];exact Koala29.Contact.Syl.exact_product hp h.1 hm.1 h.2 hm.2

theorem ray_load (h:tick a^d∣ray a r E) :
    tick a^(d+1)∣tick a*ray a r (drift E)-(d:Aster71.Plane.Cramer.Poly k)*ray a r E:=by
  rw [←ray_time]
  exact tick_shift h

end Radius
end
section
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)
variable {A B E M W H:Aster71.Plane.Cramer.Poly k} {a r:k} {m q:ℕ}

theorem combine₄ {L I:Aster71.Plane.Cramer.Poly k} {i j f n:ℕ} (h₁:tick a^i∣L) (h₂:tick a^j∣I)
    (h₃:tick a^d∣A) (h₄:tick a^f∣B) (he:i+j+d+f=n) :
    tick a^n∣L*I*A*B := by
  rw [←he,pow_add,pow_add,pow_add]
  exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul h₁ h₂) h₃) h₄

set_option maxHeartbeats 2500000 in
theorem spin_price (h:Spun B E M G) (hb:δ B=0) (he:δ E=0) (hm:δ M=0)
    (hd:tick a^d∣ray a r E) (hu:tick a^m∣ray a r M)
    (hv:tick a^(d+1)∣ray a r (lin B E))
    (hp:tick a^(q+1)∣tube a r G) :
    tick a^(d+d+m+q+1)∣(2*((d:Aster71.Plane.Cramer.Poly k)+2-m))*ray a r E*ray a r E*ray a r M*ray a r (η G) := by
  have hh:=drop hp
  let n:=d+d+m+q+1
  have h₁:=combine₄ (n:=n) hd hu hh (ray_load hd) (by unfold n;omega)
  have h₂:=combine₄ (n:=n) hd hu hh (turn_line hv hb he) (by unfold n;omega)
  have h₃:=combine₄ (n:=n) hd hd hh (ray_load hu) (by unfold n;omega)
  have h₄:=combine₄ (n:=n) hv hh hd (turn_speed hu hm) (by unfold n;omega)
  have h₅:=combine₄ (n:=n) hv hh hu (turn_speed hd he) (by unfold n;omega)
  have h₆:=combine₄ (n:=n) hd hd hu (reduce hp) (by unfold n;omega)
  have hS:=congrArg (ray a r) (show
    2*E*M*η G*(drift E+θ (lin B E))-2*E^2*η G*drift M-
      lin B E*η G*(E*θ M+M*θ E)=4*E^2*M*δ G from h)
  simp only [map_mul,map_add,map_sub,map_pow,map_ofNat] at hS
  convert dvd_sub (dvd_add (dvd_add (dvd_mul_of_dvd_right h₆ (4:Aster71.Plane.Cramer.Poly k)) (dvd_add h₄ h₅))
    (dvd_mul_of_dvd_right h₃ (2:Aster71.Plane.Cramer.Poly k))) (dvd_mul_of_dvd_right (dvd_add h₁ h₂) (2:Aster71.Plane.Cramer.Poly k)) using 1
  linear_combination tick a*hS

end Radius
end
section
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)
variable {A B E M W H:Aster71.Plane.Cramer.Poly k} {a r:k} {m q:ℕ}

theorem spin_bound (h:Spun B E M G) (hb:δ B=0) (he:δ E=0) (hm:δ M=0)
    (hd:ExactRay a r E d) (hu:ExactRay a r M m)
    (hv:tick a^(d+1)∣ray a r (lin B E))
    (hp:tick a^(q+1)∣tube a r G) (hq:ExactRay a r (η G) q)
    (hD:d+2<2130706433) (hM:m<2130706433) : d+2=m := by
  have hh:=spin_price h hb he hm hd.1 hu.1 hv hp
  apply sharp_natural (K:=k) hD hM
  by_contra hn
  have h₂:(2:k)≠0:=by exact_mod_cast mt (CharP.cast_eq_zero_iff k 2130706433 2).mp Dp
  have hx:IsUnit ((2:Aster71.Plane.Cramer.Poly k)*((d:Aster71.Plane.Cramer.Poly k)+2-m)):=by
    have hi:IsUnit ((2:k)*(((d+2:ℕ):k)-m)):=isUnit_iff_ne_zero.mpr
      (mul_ne_zero h₂ (sub_ne_zero.mpr hn))
    simpa only [map_add,map_sub,map_natCast,map_mul,map_ofNat,Nat.cast_add,Nat.cast_ofNat] using
      hi.map (C.comp Polynomial.C : k→+*Aster71.Plane.Cramer.Poly k)
  apply (((hd.mul hd).mul hu).mul hq).2
  rw [map_mul,map_mul,map_mul]
  apply hx.dvd_mul_left.mp
  convert hh using 1
  ring


end Radius
end
end
end Aster71.Plane.Jet
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
set_option linter.all false
section
open Polynomial Koala29.Contact.Syl
variable {K:Type} [Field K] {P Q G J A U:K[X][X]} {R:K[X]} {n d r g j:ℕ}
variable {P₁ P₂:K[X][X]} {e b m:ℕ}
set_option maxHeartbeats 260000
set_option maxRecDepth 5000
theorem Second.residue (h:Second (P*P₂) (P*P₁) A n)
    (hr:Koala29.Contact.Syl.ordinary P m) (hm:m≤e) (he:P.natDegree≤e)
    (h₁:P₁.natDegree+1+e≤b) (h₂:P₂.natDegree+2+e≤b) :
    (Polynomial.X:K[X])^(m*(n+2)-2*e)∣resultant P A e b := by
  let W:=Polynomial.X*(Polynomial.X*P₂+C Polynomial.X*P₁)
  have hd:W.natDegree+e≤b := by
    have ha:=natDegree_mul_le (p:=Polynomial.X) (q:=P₂)
    have hb:=natDegree_mul_le (p:=C (Polynomial.X:K[X])) (q:=P₁)
    have hc:=natDegree_add_le (Polynomial.X*P₂) (C Polynomial.X*P₁)
    have ht:=natDegree_mul_le (p:=Polynomial.X) (q:=Polynomial.X*P₂+C Polynomial.X*P₁)
    rw [natDegree_X] at ha ht
    rw [natDegree_C] at hb
    unfold W
    omega
  have ho:Koala29.Contact.Syl.ordinary (C (Polynomial.X^2)*A+P*W) (n+2) := by
    unfold W
    convert h.low using 1
    ring
  have hz:=order_resultant (q:=b) hm hr ho
  rw [resultant_add_mul_right _ _ _ _ _ hd he,resultant_C_mul_right,←pow_mul] at hz
  by_cases hh:2*e≤ m*(n+2)
  · apply (mul_dvd_mul_iff_left (pow_ne_zero (2*e) (X_ne_zero (R:=K)))).mp
    rw [←pow_add,Nat.add_sub_of_le hh]
    exact hz
  simp [Nat.sub_eq_zero_of_le (le_of_not_ge hh)]


end
section
open Polynomial Koala29.Contact.Syl Cramer QuadTaylor.Euler.Simple
variable {k:Type} [Field k] {P:Aster71.Plane.Cramer.Poly k} {K J G R U W:Four k} {a b:k} {n:ℕ}
open MvPolynomial (degreeOf weightedTotalDegree)
section
set_option maxHeartbeats 295000
set_option maxRecDepth 5600
theorem weighted_spot (G:Four k) (v:ℕ) :
    weighted (polar k G) v (altitude v (embed k G)) := by
  intro i hi
  have hv : velocity k (embed k G)=Polynomial.C G := forward_embed _
  simpa only [hv,coeff_C_zero,Nat.add_zero,mul_comm v] using
    polar_height (embed k G) v 0 i (by simpa [hv] using hi)

theorem weighted_low (P:Aster71.Plane.Cramer.Poly k) (v:ℕ) :
    weighted (polar k (rate P 0)) v (altitude v P) := by
  intro i hi
  simpa only [rate,Nat.add_zero,mul_comm v] using polar_height P v 0 i hi

end
section
variable {ι:Type} {I:Finset ι} {site value:ι→k} {m:ι→ℕ} {d e:ℕ}
set_option maxHeartbeats 295000
set_option maxRecDepth 5600
section
end
section
end
end
end
section
open Polynomial Koala29.Contact.Syl
variable {K:Type} [Field K] {P Q G J A U:K[X][X]} {R:K[X]} {n d r g j:ℕ}
variable {N H : ℕ} {z : K[X]} {a b : K} {c : ℕ → ℕ}
set_option maxHeartbeats 260000
set_option maxRecDepth 5000
theorem fee_height (hw:weighted P N H) (hz:z.natDegree≤N) (hP:P≠0) (hj:j≤P.natDegree) :
    (P.taylor z |>.coeff j).natDegree+j*N≤H := by
  have htop := hw P.natDegree (leadingCoeff_ne_zero.mpr hP)
  have hN:j*N≤H := (Nat.mul_le_mul_right _ hj).trans ((Nat.le_add_left ..).trans htop)
  rw [taylor_coeff,eval_eq_sum,sum_def]
  apply (Nat.le_sub_iff_add_le hN).mp
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hi' := Polynomial.mem_support_iff.mp hi
  rw [hasseDeriv_coeff] at hi' ⊢
  have hki := hw (i+j) (right_ne_zero_of_mul hi')
  rw [add_mul] at hki
  have hh := natDegree_mul_le (p:=((↑((i+j).choose j)):K[X])) (q:=P.coeff (i+j))
  simp at hh
  refine natDegree_mul_le.trans ((Nat.add_le_add hh (natDegree_pow_le.trans (Nat.mul_le_mul_left i hz))).trans ?_)
  omega

theorem fee_move (P : K[X][X]) (z : K[X]) (a b : K) (j:ℕ) :
    taylor a ((taylor z P).coeff j) = (taylor (taylor a z-C b) (moved a b P)).coeff j := by
  rw [moved_def,taylor_taylor,sub_add_cancel]
  change (taylorAlgHom a).toRingHom ((taylor z P).coeff j)=_
  rw [←coeff_map,map_taylor]
  rfl

theorem fee_hit (hd:P.natDegree≤d) (hc:∀ i, (Polynomial.X:K[X])^c i ∣ P.coeff i)
    (ha:Antitone c) (hl:∀ i j, c j≤c (i+j)+i) {hit:Prop} [Decidable hit]
    (hh:hit → (Polynomial.X:K[X]) ∣ z) :
    (Polynomial.X:K[X])^(if hit then c j else c d)∣(taylor z P).coeff j := by
  rw [taylor_coeff,eval_eq_sum,sum_def]
  refine Finset.dvd_sum fun i hi => ?_
  have hi':=Polynomial.mem_support_iff.mp hi
  rw [hasseDeriv_coeff] at hi' ⊢
  have hij:i+j≤d := (le_natDegree_of_ne_zero (right_ne_zero_of_mul hi')).trans hd
  split
  · rename_i h
    apply dvd_trans (pow_dvd_pow _ (hl i j))
    rw [pow_add]
    exact mul_dvd_mul (dvd_mul_of_dvd_right (hc _) _) (pow_dvd_pow_of_dvd (hh h) _)
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ((pow_dvd_pow _ (ha hij)).trans (hc _)) _) _


theorem fee_site [DecidableEq K]
    (hd:P.natDegree≤d) (hc:∀ i, (Polynomial.X:K[X])^c i ∣ (moved a b P).coeff i)
    (ha:Antitone c) (hl:∀ i j, c j≤c (i+j)+i) :
    (Polynomial.X-C a)^(if z.eval a=b then c j else c d)∣(taylor z P).coeff j := by
  rw [←xd_taylor,fee_move _ _ _ b]
  refine fee_hit ((moved_natDegree ..).trans_le hd) hc ha hl ?_
  intro hh
  rw [X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,taylor_eval,zero_add,eval_C,hh,sub_self]


theorem fee_nonzero [CharP K 2130706433] (hd:P.natDegree<2130706433)
    (hP:P≠0) (hj:j≤P.natDegree) : hasseDeriv j P≠0 := by
  have hp:∀ d:ℕ, d<2130706433 → (d.factorial:K)≠0 := by
    intro D
    induction D with
    | zero => simp
    | succ d ih =>
      intro hd
      rw [Nat.factorial_succ,Nat.cast_mul]
      exact mul_ne_zero (fun h => hd.not_ge (Nat.le_of_dvd (Nat.succ_pos _)
        ((CharP.cast_eq_zero_iff K 2130706433 _).mp h))) (ih (by omega))
  have hn:(P.natDegree.choose j:K)≠0 := by
    have ha:= hp P.natDegree hd
    rw [← Nat.choose_mul_factorial_mul_factorial hj,Nat.cast_mul,Nat.cast_mul] at ha
    exact left_ne_zero_of_mul (left_ne_zero_of_mul ha)
  intro hh
  have h := congrArg (fun f:K[X][X]=>f.coeff (P.natDegree-j)) hh
  rw [hasseDeriv_coeff,Nat.sub_add_cancel hj,coeff_zero] at h
  have hn' : (P.natDegree.choose j:K[X])≠0 := by simpa using (C_ne_zero.mpr hn)
  exact mul_ne_zero hn' (leadingCoeff_ne_zero.mpr hP) h

end
end Aster71.Plane.Cubic.Grid.Arc
end
noncomputable section
namespace Aster71.Plane.Jet
set_option linter.all false
open MvPolynomial Finset Sieve Cubic.Grid.Arc Cubic.Grid.Arc.Tag QuadTaylor.Euler.Simple
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Aster71.Plane.Cramer.Poly k}
local notation "em" => Cramer.embed k
variable {U V D K Zeta:Four k} {d b l:ℕ}
variable [Infinite k] [CharP k 2130706433]
variable {g:k→Polynomial k} {S T:k→k} {α:Type} {Γ:Finset k} {I:Finset α}
  {site value:α→k}
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
section
namespace Radius
open Panel
local notation "η" => pderiv (2:Fin 4)

structure Branched (F G:Aster71.Plane.Cramer.Poly k) : Prop where
  form : ∃ (K J U L R:Four k) (M N W:Aster71.Plane.Cramer.Poly k) (H:Four k) (a t:k),
    Tag.Pure K ∧ Fixed J ∧ Fixed U ∧ Fixed L ∧ Fixed R ∧ degreeOf 1 R=0 ∧
    IsRelPrime U (L*R) ∧ lift a t K≠0 ∧
    rate F 1=K*(L*J*U) ∧ rate F 2=K*(L*J*(L*R)) ∧
    em (axis (rate F 0) K)=M*W ∧ η G=N*W ∧
    Solid M ∧ Solid N ∧ Cleared W ∧
    N∣2*M*em (L*J*(L*R)) ∧ W∣kick G ∧
    Balance (em (L*J*(L*R))) (M*W) G ∧
    H≠0 ∧ stem (rate W 0)=L*R*H ∧ degreeOf 1 H+degreeOf 1 (L*R)+2≤2*degreeOf 0 W ∧
    N≠0 ∧ W≠0 ∧ degreeOf 0 N+degreeOf 0 W+1≤weightedTotalDegree total G ∧
    ∃ A B C₀:Aster71.Plane.Cramer.Poly k,Partition N M (lin (em (L*J*U)) (em (L*J*(L*R)))) A B C₀

end Radius
end
section
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)
variable {A B E M W H:Aster71.Plane.Cramer.Poly k} {a r:k} {m q:ℕ}
open Panel
variable {J L:Four k}

def cross (J L:Four k) :=
  em (eastMinor J L)+MvPolynomial.X 1*em (axisMinor J L)

theorem cross_vel (J L:Four k) : δ (cross J L)=em (axisMinor J L) := by
  rw [cross,map_add,vv_embed,pderiv_mul,pderiv_X_self,vv_embed];ring

theorem cross_move (h:invariant U V J L) :
    2*em V*cross J L=lin (em U) (em V)*em (axisMinor J L) := by
  have he:=congrArg (em) (show J*Tag.transport U V L=Tag.transport U V J*L from h)
  simp only [cross,lin,eastMinor,axisMinor,Tag.transport,map_mul,map_add,map_sub,map_ofNat] at he ⊢
  linear_combination he

theorem cross_log (J L:Four k) :
    em J*drift (em (axisMinor J L))-2*drift (em J)*em (axisMinor J L)=
      em J*θ (cross J L)-2*θ (em J)*cross J L := by
  rw [drift_embed,drift_embed,vy_embed,cross,map_add,pderiv_mul,vy_embed,vy_embed,
    pderiv_X_of_ne (by decide:(1:Fin 4)≠0)]
  simp only [axisMinor,eastMinor,map_mul,map_add,map_sub,pderiv_mul,pderiv_comm 1 0 L,pderiv_comm 1 0 J]
  ring

theorem cross_high (h:invariant U V J L)
    (hv:ExactRay a r (em V) m)
    (hl:tick a^(m+1)∣ray a r (lin (em U) (em V)))
    (hw:tick a^q∣ray a r (em (axisMinor J L))) :
    tick a^(q+1)∣ray a r (cross J L) := by
  have hh:=mul_dvd_mul hl hw
  rw [←pow_add,show m+1+q=m+(q+1) by omega,←map_mul,←cross_move h,map_mul,map_mul,map_ofNat] at hh
  have h₂:(2:k)≠0:=by exact_mod_cast mt (CharP.cast_eq_zero_iff k 2130706433 2).mp Dp
  have ht:IsUnit (2:Aster71.Plane.Cramer.Poly k):=by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr h₂).map (C.comp Polynomial.C : k→+*Aster71.Plane.Cramer.Poly k)
  rw [mul_assoc] at hh
  have hd:=ht.dvd_mul_left.mp hh
  have hp:Prime (tick a):=(prime_C_iff _).mpr (Polynomial.prime_X_sub_C a)
  obtain ⟨R,hR⟩:=hv.1
  have hn:¬tick a∣R:=by
    intro hz;apply hv.2;rw [hR,pow_succ];exact mul_dvd_mul_left _ hz
  rw [hR,pow_add,mul_assoc,mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)] at hd
  exact (hp.irreducible.isRelPrime_iff_not_dvd.mpr hn).pow_left.dvd_of_dvd_mul_left hd

end Radius
end
section
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)
variable {A B E M W H:Aster71.Plane.Cramer.Poly k} {a r:k} {m q:ℕ}
open Panel
variable {J L:Four k}
variable {p:ℕ}

theorem cross_excess (hp:tick a^p∣ray a r (em J))
    (hw:tick a^q∣ray a r (em (axisMinor J L)))
    (hx:tick a^(q+1)∣ray a r (cross J L)) :
    tick a^(p+q+1)∣((q:Aster71.Plane.Cramer.Poly k)+1-2*p)*ray a r (em J)*ray a r (em (axisMinor J L)) := by
  have h₁:=mul_dvd_mul hp (ray_load hw)
  have h₂:=mul_dvd_mul (ray_load hp) hw
  have h₃:=mul_dvd_mul hp (tick_dvd hx 1)
  have h₄:=mul_dvd_mul (turn_speed hp (vv_embed _)) hx
  rw [←pow_add,←add_assoc] at h₁ h₃ h₄
  rw [←pow_add,show p+1+q=p+q+1 by omega] at h₂
  rw [ray_turn,cross_vel] at h₃
  have hz:=congrArg (ray a r) (cross_log J L)
  simp only [map_mul,map_sub,map_ofNat] at hz
  convert dvd_sub (dvd_add h₃ (dvd_mul_of_dvd_right h₂ (2:Aster71.Plane.Cramer.Poly k)))
    (dvd_add h₁ (dvd_mul_of_dvd_right h₄ (2:Aster71.Plane.Cramer.Poly k))) using 1
  linear_combination tick a*hz

theorem center_radius (h:invariant U V J L)
    (hv:ExactRay a r (em V) m)
    (hl:tick a^(m+1)∣ray a r (lin (em U) (em V)))
    (hw:ExactRay a r (em (axisMinor J L)) q)
    (hp:ExactRay a r (em J) p) (hq:q+1<2130706433) (hm:2*p<2130706433) : q+1=2*p := by
  have hx:=cross_high h hv hl hw.1
  have hh:=cross_excess hp.1 hw.1 hx
  apply sharp_natural (K:=k) hq hm
  by_contra hn
  have hu:IsUnit ((q:Aster71.Plane.Cramer.Poly k)+1-2*p):=by
    have hi:IsUnit ((((q+1:ℕ):k))-((2*p:ℕ):k)):=isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hn)
    simpa only [map_add,map_sub,map_natCast,map_mul,map_ofNat,Nat.cast_add,Nat.cast_mul,
      Nat.cast_ofNat,Nat.cast_one,map_one] using hi.map (C.comp Polynomial.C : k→+*Aster71.Plane.Cramer.Poly k)
  apply (hp.mul hw).2
  rw [map_mul]
  apply hu.dvd_mul_left.mp
  rwa [←mul_assoc]

end Radius
end
section
namespace Radius
open Panel
variable {A B M W:Four k} {a t:k}
local notation "∂ₜ" => pderiv (3:Fin 4)
local notation "∂ₛ" => pderiv (2:Fin 4)

theorem third_plain (hA:AxisPair A) : ∂ₜ (∂ₜ A)=0 := by
  have ht:degreeOf 3 (∂ₜ A)=0:=by have hd := part_cap A 3 3;simp at hd;have := hA.2;omega
  exact frozen_part ht

theorem shade_twice (hA:AxisPair A) (hK:AxisPair K) (s t:k) :
    let H:=shade K A s t
    clip s t K*clip s t (∂ₜ (∂ₜ (axis A K)))=
    2*(clip s t (∂ₜ K)*clip s t (∂ₜ (∂ₛ H))-
      clip s t (∂ₜ (∂ₛ K))*clip s t (∂ₜ H)) := by
  have hs (i:Fin 4) (hi:i=2 ∨ i=3) (W:Four k) : pderiv i (clip s t W)=0:=
    (clip_limit ..).1.still hi
  have he (W:Four k) : clip s t (clip s t W)=clip s t W :=clip_fixed (clip_limit ..).1 s t
  have ha (P Q:Four k) : clip s t (P+Q)=clip s t P+clip s t Q:=by simp [clip]
  have h1 (B:Four k) (hb:AxisPair B) : ∂ₜ (∂ₜ (∂ₛ B))=0:=by
    rw [pderiv_comm 3 2 B,pderiv_comm 3 2 (∂ₜ B),third_plain hb,map_zero]
  simp only [shade,axis,wr,pderiv_mul,map_sub,map_add,hs 2 (.inl rfl),hs 3 (.inr rfl),
    zero_mul,mul_zero,zero_add,add_zero,ha,clip_mul,clip_sub,he,h1 _ hA,h1 _ hK,third_plain hA,third_plain hK]
  ring

def full_axis (K:Four k) (s t:k) :=
  clip s t K*clip s t (∂ₜ (∂ₛ K))≠clip s t (∂ₛ K)*clip s t (∂ₜ K)

theorem panel_step (A B W:Four k) (c d e f:k) :
    axisPanel A (C c*W+C d*A-C e*B) (2*(C d*W-C f*B))=
      2*(C c*C f-C e*C d)*axisPanel A B W := by
  have ht:pderiv 1 (2:Four k)=0:=by rw [←map_ofNat C 2,pderiv_C]
  simp only [axisPanel,axisMinor,map_sub,map_add,pderiv_C,pderiv_mul,ht,zero_mul,zero_add]
  ring

theorem panel_shift (A B W:Four k) (c:k) :
    axisPanel A (C c*B) (C c*W)=C c^2*axisPanel A B W := by
  simp only [axisPanel,axisMinor,map_sub,map_add,pderiv_C,pderiv_mul,zero_mul,zero_add]
  ring

end Radius
end
section
namespace Radius
open Panel
variable {A B M W:Four k} {a t:k}
local notation "∂ₜ" => pderiv (3:Fin 4)
local notation "∂ₛ" => pderiv (2:Fin 4)

theorem tail_pure (hk:Tag.Pure K) : Tag.Pure (∂ₜ K) := by
  have hd (i:Fin 4) (hi:degreeOf i K=0) : degreeOf i (∂ₜ K)=0:=
    Nat.eq_zero_of_le_zero ((part_cap ..).trans (by omega))
  exact ⟨hd _ hk.1,hd _ hk.2⟩

def grove (A:Four k):=axisPanel A (∂ₜ A) (∂ₜ (∂ₜ A))

theorem grove_live (hA:Aster71.Plane.Cubic.Grid.Arc.Short A) (hK:Aster71.Plane.Cubic.Grid.Arc.Short K) (hk:Tag.Pure K)
    (hn:full_axis K a t)
    (hp:axisPanel (cs (shade K A a t)) (ct (shade K A a t)) (cu (shade K A a t))≠0) :
    grove (axis A K)≠0 := by
  obtain ⟨c,hc⟩:=clip_scalar hk a t
  obtain ⟨d,hd⟩:=clip_scalar (tail_pure hk) a t
  obtain ⟨e,he⟩:=clip_scalar (pure_part hk) a t
  obtain ⟨f,hf⟩:=clip_scalar (tail_pure (pure_part hk)) a t
  let H:=shade K A a t
  have hj:=joints (show AxisPair H from (shade_lim hA hk hK a t).2) a t
  have h₂:(2:k)≠0:=by exact_mod_cast mt (CharP.cast_eq_zero_iff k 2130706433 2).mp Dp
  have ht:(2:Four k)≠0:=by rw [←map_ofNat C 2];exact (map_ne_zero_iff C (C_injective _ _)).mpr h₂
  have hv:axisPanel (clip a t (axis A K)) (clip a t K*clip a t (∂ₜ (axis A K)))
      (clip a t K*clip a t (∂ₜ (∂ₜ (axis A K))))≠0 := by
    rw [shade_cross,shade_twice hA.2 hK.2,←shade_part,hj.1,hj.2.1,hj.2.2,hc,hd,he,hf,panel_step,minor_change]
    rw [full_axis,hc,hd,he,hf] at hn
    exact mul_ne_zero (mul_ne_zero ht (sub_ne_zero.mpr hn)) hp
  intro heq
  apply hv
  rw [hc,panel_shift]
  apply mul_eq_zero.mpr;right
  have hh:=congrArg (clip a t) heq
  simpa only [grove,axisPanel,axisMinor,clip,part_slot (by decide : (1:Fin 4)≠2),
    part_slot (by decide : (1:Fin 4)≠3),map_mul,map_zero,map_add,map_sub] using hh

theorem grove_mul (hm:Fixed M) (W:Four k) : grove (M*W)=M^3*grove W := by
  simp only [grove,axisPanel,axisMinor,pderiv_mul,map_add,hm.still (.inr rfl),zero_mul,zero_add]
  ring

end Radius
end
end Aster71.Plane.Jet
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
set_option linter.all false
open Polynomial Koala29.Contact.Syl
variable {K:Type} [Field K] {P Q G J A U:K[X][X]} {R:K[X]} {n d r g j:ℕ}
section
variable {N H : ℕ} {z : K[X]} {a b : K} {c : ℕ → ℕ}
open scoped Classical
open Cramer
variable {ι β : Type} {I:Finset ι} {site value:ι→K} {u:ι→ℕ→ℕ}
set_option maxHeartbeats 260000
set_option maxRecDepth 5000
theorem fee_charge (hw:weighted P N H) (hz:z.natDegree≤N) (hP:P≠0) (hj:j≤P.natDegree)
    (hi:Set.InjOn site I) (hc:∀i∈I,∀r,(Polynomial.X:K[X])^(u i r) ∣ (moved (site i) (value i) P).coeff r)
    (ha:∀i∈I, Antitone (u i)) (hl:∀i∈I,∀ r s, u i s≤u i (r+s)+r)
    (he:(hasseDeriv j P).eval z≠0) :
    (∑i∈I,if z.eval (site i)=value i then u i j else u i P.natDegree)+j*N≤H := by
  rw [←taylor_coeff] at he
  have hn:= fee_height hw hz hP hj
  exact (Nat.add_le_add_right (charge_length he hi (fun i hi' =>
    fee_site le_rfl (hc i hi') (ha i hi') (hl i hi'))) _).trans hn

theorem fee_avoid {Γ : Finset β} {g:β→K[X]} (hi:Set.InjOn g Γ)
    (hP:P≠0) (hd:P.natDegree<Γ.card) : ∃ z∈Γ,P.eval (g z)≠0 := by
  by_contra! hh
  have hc:Γ.image g⊆P.roots.toFinset := by
    intro x hx
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr (hh z hz))
  have hm:= (Finset.card_le_card hc).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P))
  rw [Finset.card_image_of_injOn hi] at hm
  omega

theorem fee_select [CharP K 2130706433] {Γ : Finset β} {g:β→K[X]} (hi:Set.InjOn g Γ)
    {T: Finset ι} {W:ι→K[X][X]} {f:ι→ℕ}
    (hw:∀i∈T,W i≠0) (hf:∀i∈T,f i≤(W i).natDegree)
    (hp:∀i∈T,(W i).natDegree<2130706433) (hd:(∑i∈T,(W i).natDegree)<Γ.card) :
    ∃z∈Γ,∀i∈T,(hasseDeriv (f i) (W i)).eval (g z)≠0 := by
  let Q:=fun i => hasseDeriv (f i) (W i)
  have hn:(∏i∈T,Q i)≠0 := Finset.prod_ne_zero_iff.mpr fun i hi' =>
    fee_nonzero (hp i hi') (hw i hi') (hf i hi')
  have ht:(∏i∈T,Q i).natDegree<Γ.card := by
    refine lt_of_le_of_lt (natDegree_prod_le ..) (lt_of_le_of_lt ?_ hd)
    exact Finset.sum_le_sum fun i _ => (natDegree_hasseDeriv_le ..).trans (Nat.sub_le ..)
  obtain ⟨z,hz,hq⟩:=fee_avoid hi hn ht
  rw [Polynomial.eval_prod] at hq
  exact ⟨z,hz,Finset.prod_ne_zero_iff.mp hq⟩

end
section
set_option maxHeartbeats 260000
set_option maxRecDepth 5000
theorem fiber_tail (hg:Sharp G g) (hh:Polynomial.X^n∣fiber G*fiber J) :
    Polynomial.X^(n-g)∣fiber J := by
  by_cases hn:g<n
  · obtain ⟨m,hm⟩:=ordinary_fiber hg.low
    have hl:¬Polynomial.X∣m:=by
      intro hd
      apply hg.top
      rw [←fiber_coeff]
      apply X_pow_dvd_iff.mp _ g (Nat.lt_succ_self _)
      rw [pow_succ,hm]
      exact mul_dvd_mul_left _ hd
    rw [show n=g+(n-g) by omega,pow_add,hm,mul_assoc,
      mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)] at hh
    exact (prime_X.irreducible.isRelPrime_iff_not_dvd.mpr hl).pow_left.dvd_of_dvd_mul_left hh
  rw [Nat.sub_eq_zero_of_le (by omega)]
  simp

theorem split_once {R:K[X]} (hg:Sharp G g) (ht:¬Polynomial.X∣R)
    (hm:Koala29.Contact.Syl.ordinary (center (Polynomial.X*R) G U) (g+3)) :
    Sharp (Polynomial.X*(C R*G)+U) (g+1) := by
  have hr:Sharp (C R) 0:=⟨ordinary_zero _,by rw [coeff_C_zero];exact mt X_dvd_iff.mpr ht⟩
  have hx:Sharp (Polynomial.X:K[X][X]) 1 := by
    refine ⟨fun i=>?_,by simp⟩
    cases i <;> simp
  have hp:Sharp (Polynomial.X*(C R*G)) (g+1) := by
    simpa only [zero_add,Nat.add_comm 1] using hx.mul (hr.mul hg)
  have hc:Koala29.Contact.Syl.ordinary (Polynomial.X*(C R*G)+(Polynomial.X*(C R*G)+U)) (g+2) := by
    intro i
    have hh:=hm i
    rw [show center (Polynomial.X*R) G U=C Polynomial.X*(Polynomial.X*(C R*G)+
      (Polynomial.X*(C R*G)+U)) by unfold center;rw [map_mul];ring,coeff_C_mul] at hh
    by_cases h:g+2≤ i
    · rw [Nat.sub_eq_zero_of_le h];simp
    rw [show g+3-i=1+(g+2-i) by omega,pow_add,pow_one,
      mul_dvd_mul_iff_left X_ne_zero] at hh
    exact hh
  constructor
  · intro i
    have hz:=hc i
    rw [coeff_add] at hz
    exact (dvd_add_right (hp.low i)).mp ((pow_dvd_pow Polynomial.X
      (show g+1-i≤g+2-i by omega)).trans hz)
  intro he
  have hx':=X_pow_dvd_iff.mp (hc (g+1)) 0 (by omega)
  rw [coeff_add,coeff_add _ _ 0,he,add_zero] at hx'
  exact hp.top hx'

end
section
set_option maxHeartbeats 330000
set_option maxRecDepth 5000
theorem Second.double_edge (h:Second (C R*(G^2*J)) (G*J*U) A n)
    (hg:Sharp G g) (hr:Polynomial.X∣R) (ht:¬Polynomial.X^2∣R)
    (hm:Koala29.Contact.Syl.ordinary (center R G U) (g+3)) :
    Polynomial.X^(n-(2*g+1))∣fiber J := by
  obtain ⟨R,rfl⟩:=hr
  have hn:¬Polynomial.X∣R:=by intro he;apply ht;rw [pow_two];exact mul_dvd_mul_left _ he
  have hb:=split_once hg hn hm
  let P:=G*(Polynomial.X*(C R*G)+U)
  have he:Koala29.Contact.Syl.ordinary (C Polynomial.X*(Polynomial.X*(P*J)+C Polynomial.X*A)) (n+2) := by
    convert h.low using 1
    simp only [P,map_pow,map_mul]
    ring
  have hx:ExactAt (C (Polynomial.X:K[X])) 1:=by
    constructor
    · intro i;cases i <;> simp [coeff_C]
    intro hz
    have hu:=hz 0
    rw [coeff_C_zero] at hu
    exact one_ne_zero ((coeff_X_one).symm.trans (X_pow_dvd_iff.mp hu 1 Dp))
  have hc:=ordinary_tail hx he
  rw [show n+2-1=n+1 by omega] at hc
  have hv:=ordinary_fiber hc
  have hh:fiber (Polynomial.X*(P*J)+C Polynomial.X*A)=Polynomial.X*(fiber P*fiber J):=by
    simp [fiber]
  rw [hh,pow_succ',mul_dvd_mul_iff_left X_ne_zero] at hv
  rw [show 2*g+1=g+(g+1) by omega]
  exact fiber_tail (hg.mul hb) hv

end
end Aster71.Plane.Cubic.Grid.Arc
end
noncomputable section
namespace Aster71.Plane.Jet
set_option linter.all false
open MvPolynomial Finset Sieve Cubic.Grid.Arc Cubic.Grid.Arc.Tag QuadTaylor.Euler.Simple
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Aster71.Plane.Cramer.Poly k}
local notation "em" => Cramer.embed k
variable {U V D K Zeta:Four k} {d b l:ℕ}
variable [Infinite k] [CharP k 2130706433]
variable {g:k→Polynomial k} {S T:k→k} {α:Type} {Γ:Finset k} {I:Finset α}
  {site value:α→k}
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
section
namespace Radius
open Panel
variable {A B M W:Four k} {a t:k}
local notation "∂ₜ" => pderiv (3:Fin 4)
local notation "∂ₛ" => pderiv (2:Fin 4)
theorem axis_next (hd:Fixed D) (hu:Fixed U) (hv:Fixed V)
    (hi:invariant U V D A) : invariant U V D (pderiv 3 A) := by
  have hz (W:Four k) : pderiv 3 (Tag.transport U V W)=Tag.transport U V (pderiv 3 W) := by
    have ht:pderiv 3 (2:Four k)=0:=by rw [←map_ofNat C 2,pderiv_C]
    simp only [Tag.transport,map_sub,pderiv_mul,ht,hu.still (.inr rfl),hv.still (.inr rfl),
      pderiv_comm 3 0 W,pderiv_comm 3 1 W,zero_mul,mul_zero,zero_add]
  have hh:=congrArg (pderiv 3) (show D*Tag.transport U V A=Tag.transport U V D*A from hi)
  have hm:Tag.transport U V (0:Four k)=0:=by simp [Tag.transport]
  simpa only [invariant,pderiv_mul,hz,hd.still (.inr rfl),zero_mul,zero_add,hm] using hh

theorem grove_content (hA:Aster71.Plane.Cubic.Grid.Arc.Short A) (hK:Aster71.Plane.Cubic.Grid.Arc.Short K) (hk:Tag.Pure K)
    (hn:full_axis K a t)
    (hp:axisPanel (cs (shade K A a t)) (ct (shade K A a t)) (cu (shade K A a t))≠0)
    (hd:Fixed D) (hu:Fixed U) (hv:Fixed V) (hnv:V≠0) (hr:IsRelPrime U V)
    (hc:Central U V (centerPoly A K D U V)) (ht:LastAxis U V (centerPoly A K D U V))
    (hm:Fixed M) (hf:axis A K=M*W) :
    ∃J:Four k,J≠0 ∧ grove W=V^3*J ∧ degreeOf 1 J+3*degreeOf 1 V+6≤3*degreeOf 1 W := by
  have h₀:=grove_live hA hK hk hn hp
  rw [hf,grove_mul hm] at h₀
  have hnw:=right_ne_zero_of_mul h₀
  have hmm:M≠0:=fun h => h₀ (by simp [h])
  obtain ⟨Z₀,hZ,hz,hi⟩:=stationary hA.2 hK.2 hk hd hu hv hnv hc ht hp
  rw [hf] at hi
  have hn₁:=axis_next hZ hu hv hi
  rw [pderiv_mul,hm.still (.inr rfl),zero_mul,zero_add] at hn₁
  have hn₂:=axis_next hZ hu hv hn₁
  rw [pderiv_mul,hm.still (.inr rfl),zero_mul,zero_add] at hn₂
  obtain ⟨J,hJ⟩:=content hr (three_intertwine hnv hz hmm hi hn₁ hn₂)
  change grove W=V^3*J at hJ
  have hj:J≠0:=fun h => hnw (by rw [hJ,h,mul_zero])
  have hy (W:Four k):degreeOf 1 (∂ₜ W)≤degreeOf 1 W:=(part_cap ..).trans (by omega)
  have hl:=panel_bound (le_refl _) (hy W) ((hy _).trans (hy W)) hnw
  change degreeOf 1 (grove W)+6≤3*degreeOf 1 W at hl
  rw [hJ,degreeOf_mul_eq (pow_ne_zero 3 hnv) hj,degreeOf_pow_eq _ _ _ hnv] at hl
  exact ⟨J,hj,hJ,by omega⟩

end Radius
end
section
namespace Radius
open Panel
variable {A B:Four k} {a t:k} {M N W:Aster71.Plane.Cramer.Poly k}
local notation "η" => pderiv (2:Fin 4)

theorem grove_bound (hA:Aster71.Plane.Cubic.Grid.Arc.Short A) (hK:Aster71.Plane.Cubic.Grid.Arc.Short K) (hk:Tag.Pure K)
    (hn:lift a t K≠0)
    (hp:axisPanel (cs (shade K A a t)) (ct (shade K A a t)) (cu (shade K A a t))≠0)
    (hd:Fixed D) (hu:Fixed U) (hv:Fixed V) (hnv:V≠0) (hr:IsRelPrime U V)
    (hc:Central U V (centerPoly A K D U V)) (ht:LastAxis U V (centerPoly A K D U V))
    (hm:Solid M) (hf:em (axis A K)=M*W) :
    invariant U V (rate W 0) (pderiv 3 (rate W 0)) ∧
    (full_axis K a t → ∃J:Four k,J≠0 ∧ grove (rate W 0)=V^3*J ∧
      degreeOf 1 J+3*degreeOf 1 V+6≤3*degreeOf 0 W) := by
  have hfixed:Fixed (rate M 0):=⟨Nat.eq_zero_of_le_zero ((rate_limit M 0 2 Dp).trans hm.2.1.le),
    Nat.eq_zero_of_le_zero ((rate_limit M 0 3 Dp).trans hm.2.2.le)⟩
  have he:axis A K=rate M 0*rate W 0 := by
    have he:=Cramer.forward_embed (axis A K)
    change Cramer.velocity k (em (axis A K))=Polynomial.C (axis A K) at he
    rw [hf,map_mul,show Cramer.velocity k M=Polynomial.C (rate M 0) from
      Polynomial.eq_C_of_natDegree_eq_zero ((veldeg M).trans hm.1)] at he
    have hg:=congrArg (fun p:Polynomial (Four k) => p.coeff 0) he
    simpa only [Polynomial.coeff_C_mul,Polynomial.coeff_C_zero,rate] using hg.symm
  constructor
  · have h₀:=stem_live hA hK hk hn hp
    rw [he,stem_factor hfixed] at h₀
    have hmm:rate M 0≠0:=fun h => h₀ (by simp [h])
    obtain ⟨Z₀,hZ,hz,hi⟩:=stationary hA.2 hK.2 hk hd hu hv hnv hc ht hp
    have hh:=axis_partner hZ hu hv hz hi
    rw [he,pderiv_mul,hfixed.still (.inr rfl),zero_mul,zero_add] at hh
    exact remove_both hmm hh
  intro hf'
  obtain ⟨J,hj,hJ,hL⟩:=grove_content hA hK hk hf' hp hd hu hv hnv hr hc ht hfixed he
  exact ⟨J,hj,hJ,hL.trans (Nat.mul_le_mul_left _ (rate_limit W 0 1 Dp))⟩

structure Crowned (F G:Aster71.Plane.Cramer.Poly k) : Prop where
  form : ∃ (K J U L R:Four k) (M N W:Aster71.Plane.Cramer.Poly k) (H:Four k) (a t:k),
    Tag.Pure K ∧ Fixed J ∧ Fixed U ∧ Fixed L ∧ Fixed R ∧ degreeOf 1 R=0 ∧
    IsRelPrime U (L*R) ∧ lift a t K≠0 ∧
    rate F 1=K*(L*J*U) ∧ rate F 2=K*(L*J*(L*R)) ∧
    em (axis (rate F 0) K)=M*W ∧ η G=N*W ∧
    Solid M ∧ Solid N ∧ Cleared W ∧
    N∣2*M*em (L*J*(L*R)) ∧ W∣kick G ∧
    Balance (em (L*J*(L*R))) (M*W) G ∧
    H≠0 ∧ stem (rate W 0)=L*R*H ∧ degreeOf 1 H+degreeOf 1 (L*R)+2≤2*degreeOf 0 W ∧
    N≠0 ∧ W≠0 ∧ degreeOf 0 N+degreeOf 0 W+1≤weightedTotalDegree total G ∧
    invariant U (L*R) (rate W 0) (pderiv 3 (rate W 0)) ∧
    (full_axis K a t → ∃C₁:Four k,C₁≠0 ∧ grove (rate W 0)=(L*R)^3*C₁ ∧
      degreeOf 1 C₁+3*degreeOf 1 (L*R)+6≤3*degreeOf 0 W) ∧
    ∃ A B C₀:Aster71.Plane.Cramer.Poly k,Partition N M (lin (em (L*J*U)) (em (L*J*(L*R)))) A B C₀

end Radius
end
end Aster71.Plane.Jet
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
set_option linter.all false
section
open Polynomial Koala29.Contact.Syl Cramer QuadTaylor.Euler.Simple
variable {k:Type} [Field k] {P:Aster71.Plane.Cramer.Poly k} {K J G R U W:Four k} {a b:k} {n:ℕ}
open MvPolynomial (degreeOf weightedTotalDegree)
open scoped Classical
variable {ι β:Type} {g:k→k[X]} {Γ:Finset k} {I:Finset ι} {site value:ι→k}
variable {F:Finset β} {B:β→Four k} {f:β→ℕ} {u:β→ι→ℕ→ℕ}
set_option maxHeartbeats 295000
set_option maxRecDepth 5600
theorem Sample.account [CharP k 2130706433]
    (hs:Sample Γ g I site value) (hw:∀j∈F,B j≠0) (hf:∀j∈F,f j≤degreeOf 1 (B j))
    (hp:∀j∈F,degreeOf 1 (B j)<2130706433) (hd:(∑j∈F,degreeOf 1 (B j))<Γ.card)
    (hc:∀j∈F,∀i∈I,∀r,(Polynomial.X:(Frozen k)[X])^(u j i r) ∣
      (Cubic.Grid.Arc.spot (site i) (value i) (B j)).coeff r)
    (ha:∀j∈F,∀i∈I, Antitone (u j i)) (hl:∀j∈F,∀i∈I,∀ r s, u j i s≤u j i (r+s)+r) :
    ∃L:Finset ι,L⊆I ∧ 178305≤L.card ∧ ∀j∈F,
    (∑i∈I,if i∈L then u j i (f j) else u j i (degreeOf 1 (B j)))+f j*132162≤
      altitude 132162 (embed k (B j)) := by
  letI : CharP (Frozen k) 2130706433 :=
    charP_of_injective_ringHom (Aster71.Plane.Cramer.incl k).injective 2130706433
  let g' := fun z => (g z).map (Aster71.Plane.Cramer.incl k)
  have hgi:Set.InjOn g' Γ := fun _ h _ h' he =>
    hs.inj h h' (Polynomial.map_injective (Aster71.Plane.Cramer.incl k) (Aster71.Plane.Cramer.incl k).injective he)
  have hq:∀j∈F,polar k (B j)≠0:=fun j hj =>(map_ne_zero_iff _ (polar_injective k)).mpr (hw j hj)
  have hf':∀j∈F,f j≤(polar k (B j)).natDegree:=by simpa only [polar_natDegree] using hf
  obtain ⟨z,hz,he⟩:= fee_select hgi hq hf' (by simpa only [polar_natDegree] using hp)
    (by simpa only [polar_natDegree] using hd)
  refine ⟨I.filter fun i=>(g z).eval (site i)=value i,Finset.filter_subset ..,hs.hits z hz,?_⟩
  intro j hj
  have hi:Set.InjOn (fun i=>Aster71.Plane.Cramer.incl k (site i)) I:=fun _ h _ h' he=>
    hs.sites h h' ((Aster71.Plane.Cramer.incl k).injective he)
  have hn:(g' z).natDegree≤132162:= natDegree_map_le.trans (hs.degrees z hz)
  have h:=fee_charge (value:=fun i=>Aster71.Plane.Cramer.incl k (value i)) (u:=u j) (weighted_spot (B j) 132162)
    hn (hq j hj) (hf' j hj) hi (hc j hj) (ha j hj) (hl j hj) (he j hj)
  refine le_trans (le_of_eq (congrArg (·+f j*132162) (Finset.sum_congr rfl fun i hi' => ?_))) h
  simp only [Finset.mem_filter,hi',true_and,g',eval_map_apply,(Aster71.Plane.Cramer.incl k).injective.eq_iff,polar_natDegree]

end
section
open Polynomial Koala29.Contact.Syl
variable {K:Type} [Field K] {P Q G J A U:K[X][X]} {R:K[X]} {n d r g j:ℕ}
variable {N H : ℕ} {z : K[X]} {a b : K} {c : ℕ → ℕ}
variable {v l : ℕ}
set_option maxHeartbeats 260000
set_option maxRecDepth 5000
def amount (m v l j:ℕ) : ℕ := max (max (m-j) v) (if j<l then 1 else 0)



theorem amount_dvd (hm:Koala29.Contact.Syl.ordinary P n) (hv:(Polynomial.X:K[X])^v ∣ P.coeff j)
    (hl:(Polynomial.X:K[X])^l ∣ fiber P) :
    (Polynomial.X:K[X])^amount n v l j ∣ P.coeff j := by
  have ha:∀ x y:ℕ,(Polynomial.X:K[X])^x∣P.coeff j → (Polynomial.X:K[X])^y∣P.coeff j →
      (Polynomial.X:K[X])^max x y ∣ P.coeff j := by
    intro x y hx hy
    rcases le_total x y with h|h
    · rwa [max_eq_right h]
    rwa [max_eq_left h]
  refine ha _ _ (ha _ _ (hm j) hv) ?_
  split
  · rename_i h
    rw [pow_one,X_dvd_iff,←fiber_coeff]
    exact X_pow_dvd_iff.mp hl j h
  simp

theorem amount_static (hm:Koala29.Contact.Syl.ordinary P n) (hv:C ((Polynomial.X:K[X])^v)∣P)
    (hl:(Polynomial.X:K[X])^l ∣ fiber P) (j:ℕ) :
    (Polynomial.X:K[X])^amount n v l j ∣ P.coeff j := by
  refine amount_dvd hm ?_ hl
  obtain ⟨Q,rfl⟩:=hv
  rw [coeff_C_mul]
  exact dvd_mul_right .. 

end
end Aster71.Plane.Cubic.Grid.Arc
end
noncomputable section
namespace Aster71.Plane.Jet
set_option linter.all false
open MvPolynomial Finset Sieve Cubic.Grid.Arc Cubic.Grid.Arc.Tag QuadTaylor.Euler.Simple
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Aster71.Plane.Cramer.Poly k}
local notation "em" => Cramer.embed k
variable {U V D K Zeta:Four k} {d b l:ℕ}
variable [Infinite k] [CharP k 2130706433]
variable {g:k→Polynomial k} {S T:k→k} {α:Type} {Γ:Finset k} {I:Finset α}
  {site value:α→k}
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)
variable {A B E M W H:Aster71.Plane.Cramer.Poly k} {a r:k} {m q:ℕ}
open Panel
variable {J L:Four k}
variable {p:ℕ}
theorem cross_drift (J L : Four k) : cross J L=em J*drift (em L)-em L*drift (em J) := by
  simp only [cross,eastMinor,axisMinor,map_mul,map_sub,drift_embed]
  ring



end Radius
end Aster71.Plane.Jet
end
noncomputable section
namespace Aster71.Plane.Cramer.Tensor
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Polynomial Finset Koala29.Contact.Syl
open scoped Classical
variable {K : Type} [Field K] {U V P Q : K[X][X]} {a b : K}
  {i d e u r q w z v H N : ℕ} {g : K[X]}
variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ ρ : ι→ℕ}
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000
section
theorem low_pole (hu : U.natDegree=1) (hv : V.natDegree=r+1)
    (hU : weighted U N (1*N+z)) (hP : weighted P N H)
    (ha : P.natDegree≤r+5) (hh : (r+5)*N≤H)
    (hr : IsRelPrime U P) (hi : Set.InjOn site ↑I)
    (hw : ∀i∈I, ρ i≤1 ∧ Koala29.Contact.Syl.ordinary (moved (site i) (value i) U) (ρ i))
    (hc : ∀i∈I, Koala29.Contact.Syl.ordinary (moved (site i) (value i) P) (μ i-1) ∧
      (0<μ i → Koala29.Contact.Syl.ordinary (C «X»*moved (site i) (value i) P -
       «X»*(moved (site i) (value i) U^2*moved (site i) (value i) V)) (μ i-1+2))) :
    (∑ i∈I,floorPole 1 (μ i) (ρ i) 0)≤H+(r+5)*z := by
  have hn := Koala29.Contact.resultant_ne_of_isRelPrime (by omega : 0<U.natDegree) ha hr
  obtain ⟨v,hv'⟩ := Nat.exists_eq_add_of_le hh
  rw [hv'] at hP ⊢
  have hx := degree_resultant hU hP
  rw [one_mul] at hx
  refine (charge_length hn hi ?_).trans (by rwa [hu])
  intro i h
  have hd := floor_pole (by rw [moved_natDegree,hu]) (by rw [moved_natDegree,hv])
    (show 2*1+(r+1)+1≤r+5 by omega) (hw i h).1 (hc i h).1 (hw i h).2 (hc i h).2
    (show C («X»^0)∣moved (site i) (value i) V by simp)
  rw [←xd_taylor,←moved_resultant (site i) (value i) ha,hu,resultant_comm]
  exact dvd_mul_of_dvd_right hd _

theorem low_gate (hu : U.natDegree=1) (hv : V.natDegree=r+1)
    (hprim : U.IsPrimitive) (hU : weighted U N (1*N+z))
    (hP : weighted P N H) (ha : P.natDegree≤(r+5))
    (hh : (r+5)*N≤H) (hrel : IsRelPrime U P) (hi : Set.InjOn site ↑I)
    (hc : gates I site value μ P (U^2*V)) :
    ∃w : ι→ℕ,(∀i∈I,w i≤1) ∧ (∀i∈I,ExactAt (moved (site i) (value i) U) (w i)) ∧
      (∀i∈I, Koala29.Contact.Syl.ordinary (moved (site i) (value i) V) (floorOrd (μ i) (w i)) ∧
       vertical_order (moved (site i) (value i) V) (floorVert (μ i) 1 (w i))) ∧
      (∑ i∈I,floorPole 1 (μ i) (w i) 0)≤H+(r+5)*z := by
  choose w hw hw' using fun i : ι => pick_exact (moved_full (site i) (value i) hprim)
  simp only [moved_natDegree,hu] at hw'
  simp only [gates,_root_.map_mul,_root_.map_pow] at hc
  refine ⟨w,fun i _ => hw' i,fun i _ => hw i,?_,?_⟩
  · exact fun i h => floor_orders (by rw [moved_natDegree,hu])
      (moved_full (site i) (value i) hprim) (hw i) (hc i h).2.1
      (vertical_contact (hc i h).2.2)
  exact low_pole hu hv hU hP ha hh hrel hi (value:=value)
    (fun i _ => ⟨hw' i,(hw i).low⟩) (fun i h => ⟨(hc i h).1,(hc i h).2.2⟩)


def bill6 : ℕ → ℕ := fun u => [0,0,1,3,5,8,11].getD u 0
def bill7 : ℕ → ℕ := fun u => [0,0,1,5,9,15,21,29].getD u 0
def stamp6 : ℕ → ℕ := fun u => [0,4,6,12,16,20,24].getD u 0
def stamp7 : ℕ → ℕ := fun u => [0,0,7,7,14,20,24,28].getD u 0

theorem cost6 (hu:u≤6) (hw:w≤1) :
    bill6 u ≤ floorPole 1 u w 0 + floorDisc 2 (floorOrd u w) (floorVert u 1 w) + share 2 u w := by
  interval_cases u <;> interval_cases w <;> decide +kernel

theorem cost7 (hu:u≤7) (hw:w≤1) :
    bill7 u ≤ 2*floorPole 1 u w 0 + floorDisc 3 (floorOrd u w) (floorVert u 1 w) + share 3 u w + 2*share 2 u w := by
  interval_cases u <;> interval_cases w <;> decide +kernel

theorem forth6 (hu:u≤6) (hw:w≤1) :
    stamp6 u ≤ 4*floorPole 1 u w 0 + 6*(if w=0 then share 0 u w else 0) := by
  interval_cases u <;> interval_cases w <;> decide +kernel

theorem forth7 (hu:u≤7) (hw:w≤1) :
    stamp7 u ≤ 4*floorPole 1 u w 0 + 7*(if w=0 then share 1 u w else 0) := by
  interval_cases u <;> interval_cases w <;> decide +kernel
end
section
theorem pearl6 (hu : U.natDegree=1) (hv : V.natDegree=2)
    (hprim : U.IsPrimitive) (hU : weighted U N (1*N+z))
    (hV : weighted V N (2*N+v))
    (hd : polarDisc 2 V≠0) (he : ((1+1:ℕ):K)≠0)
    (hP : weighted P N H) (ha : P.natDegree≤6)
    (hh : 5*N+2*z+v≤H) (hmin:6*N≤H) (hrel : IsRelPrime U P) (hi : Set.InjOn site ↑I)
    (hc : gates I site value μ P (U^2*V)) (hμ : ∀i∈I,μ i≤6) (hsamp:samples I site value N) (hsize:I.card≤262144) :
    (∑ i∈I,bill6 (μ i)) + 4*(6*N) ≤ 11*N+4*H := by
  obtain ⟨w,hw,_,hwV,hp⟩ := low_gate (r:=1) hu hv hprim hU hP ha (by omega) hrel hi hc
  obtain ⟨g,hg,hg',hit⟩ := hsamp _ (center_line (e:=1) hv he)
  obtain ⟨hs,hs'⟩ := share_budget (r:=1) hv he hV hi hwV hg hg' hit hsize
  norm_num only at hs
  have hdisc : (∑ i∈I,floorDisc 2 (floorOrd (μ i) (w i)) (floorVert (μ i) 1 (w i)))≤1*(2*N+2*v) := by
    refine (charge_length hd hi ?_).trans (polarDisc_height (e:=1) hV)
    intro i h
    rw [←xd_taylor]
    have hm := polarDisc_moved (e:=1) (site i) (value i) hv he
    norm_num only at hm
    rw [←hm]
    exact floor_disc (e:=1) (hwV i h).1 (hwV i h).2
  have h₄ := sum_le_sum (s:=I) (fun i h => cost6 (hμ i h) (hw i h))
  simp only [sum_add_distrib,←mul_sum] at h₄
  omega

theorem pearl7 (hu : U.natDegree=1) (hv : V.natDegree=3)
    (hprim : U.IsPrimitive) (hU : weighted U N (1*N+z))
    (hV : weighted V N (3*N+v))
    (hd : polarDisc 3 V≠0) (he : ((2+1:ℕ):K)≠0)
    (hP : weighted P N H) (ha : P.natDegree≤7)
    (hh : 6*N+2*z+v≤H) (hmin:7*N≤H) (hrel : IsRelPrime U P) (hi : Set.InjOn site ↑I)
    (hc : gates I site value μ P (U^2*V)) (hμ : ∀i∈I,μ i≤7) (hsamp:samples I site value N) (hsize:I.card≤262144) :
    (∑ i∈I,bill7 (μ i)) + 9*(7*N) ≤ 29*N+2*83839+9*H := by
  obtain ⟨w,hw,_,hwV,hp⟩ := low_gate (r:=2) hu hv hprim hU hP ha (by omega) hrel hi hc
  obtain ⟨g,hg,hg',hit⟩ := hsamp _ (center_line (e:=2) hv he)
  obtain ⟨hs,hs'⟩ := share_budget (r:=2) hv he hV hi hwV hg hg' hit hsize
  norm_num only at hs
  have hdisc : (∑ i∈I,floorDisc 3 (floorOrd (μ i) (w i)) (floorVert (μ i) 1 (w i)))≤2*(3*N+2*v) := by
    refine (charge_length hd hi ?_).trans (polarDisc_height (e:=2) hV)
    intro i h
    rw [←xd_taylor]
    have hm := polarDisc_moved (e:=2) (site i) (value i) hv he
    norm_num only at hm
    rw [←hm]
    exact floor_disc (e:=2) (hwV i h).1 (hwV i h).2
  have h₄ := sum_le_sum (s:=I) (fun i h => cost7 (hμ i h) (hw i h))
  simp only [sum_add_distrib,←mul_sum] at h₄
  omega

end
section
theorem column_budget6 (hu : U.natDegree=1) (hv : V.natDegree=0)
    (hprim : U.IsPrimitive) (hU : weighted U N (1*N+z))
    (hV : weighted V N (0*N+v))
    (hP : weighted P N H) (ha : P.natDegree≤6)
    (hV₀:V≠0) (hmin:6*N≤H)
    (hh : 5*N+4*z+v≤H) (hrel : IsRelPrime U P) (hi : Set.InjOn site ↑I)
    (hc : gates I site value μ P (U^2*(U^2*V))) (hμ : ∀i∈I,μ i≤6) :
    (∑ i∈I,stamp6 (μ i)) + 10*(6*N) ≤ 30*N+10*H := by
  have hU₀ := ne_zero_of_natDegree_gt (by omega : 0<U.natDegree)
  have hx : (U^2*V).natDegree=2 := by rw [natDegree_mul (pow_ne_zero 2 hU₀) hV₀,natDegree_pow,hu,hv]
  obtain ⟨w,hw,hwU,hwV,hp⟩ := low_gate (r:=1) hu hx hprim hU hP ha (by omega) hrel hi hc
  have hs : (∑ i∈I,if w i=0 then share 0 (μ i) (w i) else 0)≤v := by
    have hn := leadingCoeff_ne_zero.mpr hV₀
    have hu' := hV V.natDegree (by rwa [coeff_natDegree])
    rw [coeff_natDegree,hv] at hu'
    refine (charge_length hn hi ?_).trans (by omega)
    intro i h
    split
    · rename_i hz
      have h₁ := hwV i h
      have h₂ := hwU i h
      rw [hz] at h₁ h₂ ⊢
      simp only [_root_.map_mul,_root_.map_pow,floorOrd,floorVert,mul_zero,Nat.sub_zero,
        if_true] at h₁
      have ho := floor_orders (m:=μ i) (by rw [moved_natDegree,hu])
        (moved_full (site i) (value i) hprim) h₂ h₁.1 h₁.2
      have h' := share_order ho.1 ho.2 0
      rwa [top_shift hv,xd_taylor] at h'
    exact by simp
  have h₄ := sum_le_sum (s:=I) (fun i h => forth6 (hμ i h) (hw i h))
  rw [sum_add_distrib,←mul_sum,←mul_sum] at h₄
  omega

theorem column_from6 (ha : P.natDegree≤6) (hb : Q.natDegree=4) (hrel : IsRelPrime P Q)
    (hP : weighted P N H) (hQ : weighted Q N (H-N)) (hh : 6*N≤H)
    (hu : U.natDegree=1) (hprim : U.IsPrimitive) (hD : U^4∣Q)
    (hi : Set.InjOn site ↑I)
    (hc : gates I site value μ P Q) (hμ : ∀i∈I,μ i≤6) :
    (∑ i∈I,stamp6 (μ i)) + 10*(6*N) ≤ 30*N+10*H := by
  have hn := ne_zero_of_natDegree_gt (by omega : 0<Q.natDegree)
  have hn' := ne_zero_of_natDegree_gt (by omega : 0<U.natDegree)
  have hrel' := hrel.symm.of_dvd_left ((dvd_pow_self _ (by decide : 4≠0)).trans hD)
  obtain ⟨V,he⟩ := hD
  rw [show 4=2+2 from rfl,pow_add,mul_assoc] at he
  subst Q
  have hV := right_ne_zero_of_mul (right_ne_zero_of_mul hn)
  rw [natDegree_mul (pow_ne_zero _ hn') (right_ne_zero_of_mul hn),
    natDegree_mul (pow_ne_zero _ hn') hV,natDegree_pow,hu] at hb
  have hv : V.natDegree=0 := by omega
  have hw := crest_weighted_iff.mpr hQ
  rw [pow_two,crest_mul (mul_ne_zero hn' hn') (mul_ne_zero (mul_ne_zero hn' hn') hV),
    crest_mul (mul_ne_zero hn' hn') hV,crest_mul hn' hn'] at hw
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hn')
  obtain ⟨v,hv'⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hV)
  rw [hu] at hz
  rw [hv] at hv'
  rw [hz,hv'] at hw
  exact column_budget6 hu hv hprim (crest_weighted_iff.mp hz.le) (crest_weighted_iff.mp hv'.le)
    hP ha hV hh (by omega) hrel' hi hc hμ

theorem column_budget7 (hu : U.natDegree=1) (hv : V.natDegree=1)
    (hprim : U.IsPrimitive) (hU : weighted U N (1*N+z))
    (hV : weighted V N (1*N+v))
    (hP : weighted P N H) (ha : P.natDegree≤7)
    (hV₀:V≠0) (hmin:7*N≤H)
    (hh : 6*N+4*z+v≤H) (hrel : IsRelPrime U P) (hi : Set.InjOn site ↑I)
    (hc : gates I site value μ P (U^2*(U^2*V))) (hμ : ∀i∈I,μ i≤7) :
    (∑ i∈I,stamp7 (μ i)) + 11*(7*N) ≤ 35*N+11*H := by
  have hU₀ := ne_zero_of_natDegree_gt (by omega : 0<U.natDegree)
  have hx : (U^2*V).natDegree=3 := by rw [natDegree_mul (pow_ne_zero 2 hU₀) hV₀,natDegree_pow,hu,hv]
  obtain ⟨w,hw,hwU,hwV,hp⟩ := low_gate (r:=2) hu hx hprim hU hP ha (by omega) hrel hi hc
  have hs : (∑ i∈I,if w i=0 then share 1 (μ i) (w i) else 0)≤v := by
    have hn := leadingCoeff_ne_zero.mpr hV₀
    have hu' := hV V.natDegree (by rwa [coeff_natDegree])
    rw [coeff_natDegree,hv] at hu'
    refine (charge_length hn hi ?_).trans (by omega)
    intro i h
    split
    · rename_i hz
      have h₁ := hwV i h
      have h₂ := hwU i h
      rw [hz] at h₁ h₂ ⊢
      simp only [_root_.map_mul,_root_.map_pow,floorOrd,floorVert,mul_zero,Nat.sub_zero,
        if_true] at h₁
      have ho := floor_orders (m:=μ i) (by rw [moved_natDegree,hu])
        (moved_full (site i) (value i) hprim) h₂ h₁.1 h₁.2
      have h' := share_order ho.1 ho.2 1
      rwa [top_shift hv,xd_taylor] at h'
    exact by simp
  have h₄ := sum_le_sum (s:=I) (fun i h => forth7 (hμ i h) (hw i h))
  rw [sum_add_distrib,←mul_sum,←mul_sum] at h₄
  omega

theorem column_from7 (ha : P.natDegree≤7) (hb : Q.natDegree=5) (hrel : IsRelPrime P Q)
    (hP : weighted P N H) (hQ : weighted Q N (H-N)) (hh : 7*N≤H)
    (hu : U.natDegree=1) (hprim : U.IsPrimitive) (hD : U^4∣Q)
    (hi : Set.InjOn site ↑I)
    (hc : gates I site value μ P Q) (hμ : ∀i∈I,μ i≤7) :
    (∑ i∈I,stamp7 (μ i)) + 11*(7*N) ≤ 35*N+11*H := by
  have hn := ne_zero_of_natDegree_gt (by omega : 0<Q.natDegree)
  have hn' := ne_zero_of_natDegree_gt (by omega : 0<U.natDegree)
  have hrel' := hrel.symm.of_dvd_left ((dvd_pow_self _ (by decide : 4≠0)).trans hD)
  obtain ⟨V,he⟩ := hD
  rw [show 4=2+2 from rfl,pow_add,mul_assoc] at he
  subst Q
  have hV := right_ne_zero_of_mul (right_ne_zero_of_mul hn)
  rw [natDegree_mul (pow_ne_zero _ hn') (right_ne_zero_of_mul hn),
    natDegree_mul (pow_ne_zero _ hn') hV,natDegree_pow,hu] at hb
  have hv : V.natDegree=1 := by omega
  have hw := crest_weighted_iff.mpr hQ
  rw [pow_two,crest_mul (mul_ne_zero hn' hn') (mul_ne_zero (mul_ne_zero hn' hn') hV),
    crest_mul (mul_ne_zero hn' hn') hV,crest_mul hn' hn'] at hw
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hn')
  obtain ⟨v,hv'⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hV)
  rw [hu] at hz
  rw [hv] at hv'
  rw [hz,hv'] at hw
  exact column_budget7 hu hv hprim (crest_weighted_iff.mp hz.le) (crest_weighted_iff.mp hv'.le)
    hP ha hV hh (by omega) hrel' hi hc hμ

end
section
theorem recast6 (ha : P.natDegree≤6) (hb : Q.natDegree=4)
    (hp : IsRelPrime P Q) (hw : weighted P N H) (hw' : weighted Q N (H-N))
    (hh : 6*N≤H) (hcast : ∀j:ℕ, 0<j → j≤6 → (j:K)≠0)
    (hu : 0<U.natDegree) (hsq : U^2∣Q)
    (hi : Set.InjOn site ↑I) (hc : gates I site value μ P Q)
    (hμ : ∀i∈I,μ i≤6) (hs : samples I site value N) (hsize : I.card≤262144) :
    ((∑i∈I,bill6 (μ i)) + 4*(6*N) ≤ 11*N+4*H) ∨
    ((∑i∈I,(μ i-2))+2*(5*N)≤2*N+2*H) ∨
    ((∑i∈I,stamp6 (μ i))+10*(6*N) ≤ 30*N+10*H) := by
  have hn := ne_zero_of_natDegree_gt (by omega : 0<Q.natDegree)
  obtain ⟨R,V,hQ,hR,hV⟩ := peel_square hn
  have h₀ : R^2*V ≠ 0 := hQ ▸ hn
  have h₁ := left_ne_zero_of_mul h₀
  have h₂ := right_ne_zero_of_mul h₀
  have hr : R≠0 := fun hz => h₁ (by rw [hz,zero_pow Dp])
  have hd := hb
  rw [hQ,natDegree_mul h₁ h₂,natDegree_pow] at hd
  have hpos : 0<R.natDegree := by
    by_contra! hx
    have hy : IsUnit R := by
      have he := eq_C_of_natDegree_eq_zero (show R.natDegree=0 by omega)
      rw [he]
      exact isUnit_C.mpr (hR _ (by rw [←he]))
    have hv : Q∣V := by
      rw [hQ]
      exact (mul_dvd_mul_right ((hy.pow 2).dvd : R^2∣1) V).trans (by rw [one_mul])
    exact (ne_of_gt hu) (hV U (hsq.trans hv))
  by_cases hfree : IsRelPrime R R.derivative
  · have hrel := hp.symm.of_dvd_left
      (show R ∣ Q by rw [hQ];exact (dvd_pow_self _ (by decide : 2≠0)).trans (dvd_mul_right ..))
    rw [hQ] at hw' hc
    obtain ⟨z,v,hU,hV',hz⟩ := crest_split hr h₂ hw'
    rw [hd] at hz
    have h₃ : 5*N+2*z+v≤H := by omega
    have h₅ : ∀i∈I, Koala29.Contact.Syl.ordinary (moved (site i) (value i) (R^2*V)) (μ i-1) ∧
      vertical_order (moved (site i) (value i) (R^2*V)) (μ i) :=
      fun i h => ⟨(hc i h).2.1,vertical_contact (hc i h).2.2⟩
    by_cases h₆ : R.natDegree=1
    · left
      have hv : V.natDegree=2 := by omega
      rw [h₆] at hU
      rw [hv] at hV'
      have ht := polarDisc_free (e:=1) hv Dp
        (fun j hj hj' => hcast j hj (by omega)) hV
      exact pearl6 h₆ hv hR hU hV' ht (hcast _ Dp Dp) hw ha h₃ hh hrel hi hc hμ hs hsize
    right;left
    have h₇ : R.natDegree=2 := by omega
    have hv : V.natDegree=0 := by omega
    rw [h₇] at hU
    rw [hv] at hV'
    exact twin_budget h₇ hv (hcast _ Dp Dp) hfree h₂ hU hV' h₃ hi h₅ hμ
  right;right
  obtain ⟨L,hL,hL',_,hl⟩ := double_divisor hr dvd_rfl hR
    (fun j hj hj' => hcast j hj (by omega)) hfree
  have hl' := natDegree_le_of_dvd hl hr
  rw [natDegree_pow] at hl'
  have hx : L^4∣Q := by
    rw [hQ,show 4=2*2 by decide,pow_mul]
    exact (pow_dvd_pow_of_dvd hl 2).trans (dvd_mul_right ..)
  exact column_from6 ha hb hp hw hw' hh (by omega) hL' hx hi hc hμ

theorem recast7 (ha : P.natDegree≤7) (hb : Q.natDegree=5)
    (hp : IsRelPrime P Q) (hw : weighted P N H) (hw' : weighted Q N (H-N))
    (hh : 7*N≤H) (hcast : ∀j:ℕ, 0<j → j≤7 → (j:K)≠0)
    (hu : 0<U.natDegree) (hsq : U^2∣Q)
    (hi : Set.InjOn site ↑I) (hc : gates I site value μ P Q)
    (hμ : ∀i∈I,μ i≤7) (hs : samples I site value N) (hsize : I.card≤262144) :
    ((∑i∈I,bill7 (μ i)) + 9*(7*N) ≤ 29*N+2*83839+9*H) ∨
    ((∑i∈I,(μ i-3))+2*(6*N)≤2*N+2*H) ∨
    ((∑i∈I,stamp7 (μ i))+11*(7*N) ≤ 35*N+11*H) := by
  have hn := ne_zero_of_natDegree_gt (by omega : 0<Q.natDegree)
  obtain ⟨R,V,hQ,hR,hV⟩ := peel_square hn
  have h₀ : R^2*V ≠ 0 := hQ ▸ hn
  have h₁ := left_ne_zero_of_mul h₀
  have h₂ := right_ne_zero_of_mul h₀
  have hr : R≠0 := fun hz => h₁ (by rw [hz,zero_pow Dp])
  have hd := hb
  rw [hQ,natDegree_mul h₁ h₂,natDegree_pow] at hd
  have hpos : 0<R.natDegree := by
    by_contra! hx
    have hy : IsUnit R := by
      have he := eq_C_of_natDegree_eq_zero (show R.natDegree=0 by omega)
      rw [he]
      exact isUnit_C.mpr (hR _ (by rw [←he]))
    have hv : Q∣V := by
      rw [hQ]
      exact (mul_dvd_mul_right ((hy.pow 2).dvd : R^2∣1) V).trans (by rw [one_mul])
    exact (ne_of_gt hu) (hV U (hsq.trans hv))
  by_cases hfree : IsRelPrime R R.derivative
  · have hrel := hp.symm.of_dvd_left
      (show R ∣ Q by rw [hQ];exact (dvd_pow_self _ (by decide : 2≠0)).trans (dvd_mul_right ..))
    rw [hQ] at hw' hc
    obtain ⟨z,v,hU,hV',hz⟩ := crest_split hr h₂ hw'
    rw [hd] at hz
    have h₃ : 6*N+2*z+v≤H := by omega
    have h₅ : ∀i∈I, Koala29.Contact.Syl.ordinary (moved (site i) (value i) (R^2*V)) (μ i-1) ∧
      vertical_order (moved (site i) (value i) (R^2*V)) (μ i) :=
      fun i h => ⟨(hc i h).2.1,vertical_contact (hc i h).2.2⟩
    by_cases h₆ : R.natDegree=1
    · left
      have hv : V.natDegree=3 := by omega
      rw [h₆] at hU
      rw [hv] at hV'
      have ht := polarDisc_free (e:=2) hv Dp
        (fun j hj hj' => hcast j hj (by omega)) hV
      exact pearl7 h₆ hv hR hU hV' ht (hcast _ Dp Dp) hw ha h₃ hh hrel hi hc hμ hs hsize
    right;left
    have h₇ : R.natDegree=2 := by omega
    have hv : V.natDegree=1 := by omega
    rw [h₇] at hU
    rw [hv] at hV'
    exact twin_budget h₇ hv (hcast _ Dp Dp) hfree h₂ hU hV' h₃ hi h₅ hμ
  right;right
  obtain ⟨L,hL,hL',_,hl⟩ := double_divisor hr dvd_rfl hR
    (fun j hj hj' => hcast j hj (by omega)) hfree
  have hl' := natDegree_le_of_dvd hl hr
  rw [natDegree_pow] at hl'
  have hx : L^4∣Q := by
    rw [hQ,show 4=2*2 by decide,pow_mul]
    exact (pow_dvd_pow_of_dvd hl 2).trans (dvd_mul_right ..)
  exact column_from7 ha hb hp hw hw' hh (by omega) hL' hx hi hc hμ

end
end Aster71.Plane.Cramer.Tensor
end
noncomputable section
namespace Aster71.Plane.Cramer.Flux
section
set_option linter.all false
open Polynomial Filter
open scoped Classical
section
variable {R : Type*} [CommRing R] [IsDomain R]
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
abbrev LiftField (R : Type*) [CommRing R] [IsDomain R] := FractionRing (Polynomial R)
def up (R : Type*) [CommRing R] [IsDomain R] : Polynomial R →+* LiftField R :=
  algebraMap _ _
theorem up_injective (R : Type*) [CommRing R] [IsDomain R] :
    Function.Injective (up R) := IsFractionRing.injective .. 

def Lift (a : R) (x : LiftField R) : Prop :=
  ∃ U V : R[X], U.eval 0 = a ∧ V.eval 0 = 1 ∧ x * up R V = up R U

variable {a b : R} {x y : LiftField R}
namespace Lift

theorem fixed (a : R) : Lift a (up R (C a)) :=
  ⟨C a, 1, by simp, by simp, by simp⟩

theorem one : Lift (1:R) 1 := by simpa using fixed (1:R)

theorem mul (hx : Lift a x) (hy : Lift b y) : Lift (a*b) (x*y) := by
  obtain ⟨u,v,hu,hv,h⟩ := hx
  obtain ⟨w,z,hw,hz,h'⟩ := hy
  refine ⟨u*w,v*z,by simp [hu,hw],by simp [hv,hz],?_⟩
  rw [map_mul,map_mul,mul_mul_mul_comm,h,h']

theorem add (hx : Lift a x) (hy : Lift b y) : Lift (a+b) (x+y) := by
  obtain ⟨u,v,hu,hv,h⟩ := hx
  obtain ⟨w,z,hw,hz,h'⟩ := hy
  refine ⟨u*z+w*v,v*z,by simp [hu,hw,hv,hz],by simp [hv,hz],?_⟩
  rw [map_add,map_mul,map_mul,map_mul,←h,←h']
  ring

theorem smul (hx : Lift a x) (hy : Lift 1 y) : Lift a (x*y) :=
  (mul_one a) ▸ hx.mul hy

theorem unit_inv (hx : Lift a x) (h : IsUnit a) : Lift (↑h.unit⁻¹ : R) x⁻¹ := by
  obtain ⟨u,v,hu,hv,hx⟩ := hx
  let c : R := ↑h.unit⁻¹
  have he : up R u ≠ 0 := by
    rw [map_ne_zero_iff _ (up_injective R)]
    intro hn
    simp [hn] at hu
    exact h.ne_zero hu.symm
  have hz : x ≠ 0 := left_ne_zero_of_mul (hx.symm ▸ he)
  refine ⟨C c*v,C c*u,by simp [c,hv],?_,?_⟩
  · simp [hu,c]
  rw [map_mul,map_mul,←hx]
  field_simp

theorem inv (hx : Lift (1:R) x) : Lift 1 x⁻¹ := by
  simpa using hx.unit_inv isUnit_one

end Lift
end
section
variable {R : Type*} [CommRing R] [IsDomain R] [NormalizedGCDMonoid R]
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
section
def Pure (σ : R →+* LiftField R) (a : R) : Prop :=
  ∃ x : LiftField R, Lift 1 x ∧ σ a = up R (C a) * x

variable {a b : R} {x y : LiftField R} {σ : R →+* LiftField R}

theorem Pure.fixed (h : σ a = up R (C a)) : Pure σ a :=
  ⟨1,Lift.one,by rw [h,mul_one]⟩
theorem Pure.mul (ha : Pure σ a) (hb : Pure σ b) : Pure σ (a*b) := by
  obtain ⟨u,hu,he⟩ := ha
  obtain ⟨v,hv,hf⟩ := hb
  exact ⟨u*v,hu.smul hv,by rw [map_mul,he,hf,map_mul,map_mul,mul_mul_mul_comm]⟩

theorem Pure.pow (ha : Pure σ a) (n : ℕ) : Pure σ (a^n) := by
  induction n with
  | zero => rw [pow_zero]; exact Pure.fixed (by simp)
  | succ n ih => rw [pow_succ]; exact ih.mul ha

private theorem peel {P Q : R[X]} (ha : P.eval 0 = a) (hb : Q.eval 0 = b)
    (hl : b ≠ 0) (hd : C (a*b) ∣ P*Q) : C a ∣ P := by
  have hg : Q.content ∣ b := by
    rw [←hb,←coeff_zero_eq_eval_zero]
    exact content_dvd_coeff ..
  have hs := (dvd_content_iff_C_dvd.mpr hd).trans (associated_content_mul P Q).dvd
  obtain ⟨z,hz⟩ := hs.trans (mul_dvd_mul_left P.content hg)
  refine dvd_content_iff_C_dvd.mp ⟨z,mul_right_cancel₀ hl ?_⟩
  rw [hz];ring

theorem Pure.left (hs : ∀ r, Lift r (σ r)) (hb : b ≠ 0) (h : Pure σ (a*b)) : Pure σ a := by
  obtain ⟨u,hu,he⟩ := h
  obtain ⟨P,V,hP,hV,h₁⟩ := hs a
  obtain ⟨Q,W,hQ,hW,h₂⟩ := hs b
  obtain ⟨L,M,hL,hM,h₃⟩ := hu
  have hd : C (a*b) ∣ P * (Q*M) := by
    refine ⟨V*W*L,up_injective R ?_⟩
    simp only [map_mul] at he ⊢
    rw [←h₁,←h₂,←h₃]
    linear_combination up R V * up R W * up R M * he
  obtain ⟨T,hT⟩ := peel hP (show (Q*M).eval 0 = b by simp [hQ,hM]) hb hd
  by_cases ha : a = 0
  · rw [ha]; exact Pure.fixed (by simp)
  have hv : up R V ≠ 0 := (map_ne_zero_iff _ (up_injective R)).mpr (by
    intro h; simp [h] at hV)
  have ht : T.eval 0 = 1 := by
    rw [hT,eval_mul,eval_C] at hP
    exact mul_left_cancel₀ ha (hP.trans (mul_one a).symm)
  refine ⟨up R T/up R V,⟨T,V,ht,hV,div_mul_cancel₀ _ hv⟩,?_⟩
  rwa [←mul_div_assoc,eq_div_iff hv,←map_mul,←hT]

theorem Pure.of_dvd (hs : ∀ r, Lift r (σ r)) (hb : b ≠ 0) (h : Pure σ b)
    (hd : a ∣ b) : Pure σ a := by
  obtain ⟨b,rfl⟩ := hd
  exact Pure.left hs (right_ne_zero_of_mul hb) h

theorem Pure.retained (hs : ∀ r, Lift r (σ r)) (ha : Pure σ a)
    (hd : a ∣ b) {P : R[X]} {u : LiftField R} (hu : Lift 1 u) (hp : up R P = σ b * u) :
    C a ∣ P := by
  obtain ⟨x,hx,h₁⟩ := ha
  obtain ⟨b,rfl⟩ := hd
  obtain ⟨L,M,hL,hM,h₂⟩ := ((hs b).smul hx).smul hu
  have hw : C (a*1) ∣ P*M := by
    refine ⟨L,up_injective R ?_⟩
    rw [mul_one,map_mul,map_mul,hp,map_mul,h₁,←h₂]
    ring
  rw [mul_one] at hw
  have ht := (dvd_content_iff_C_dvd.mpr hw).trans (associated_content_mul P M).dvd
  have hv : M.content ∣ (1:R) := by rw [←hM,←coeff_zero_eq_eval_zero]; exact content_dvd_coeff ..
  exact dvd_content_iff_C_dvd.mp (ht.trans (by simpa using mul_dvd_mul_left P.content hv))
end
section
def stay (R : Type*) [CommRing R] [IsDomain R] : R →+* LiftField R := (up R).comp C

def Glide (σ : R →+* LiftField R) (P : R[X]) : Prop :=
  ∃ x : LiftField R, Lift 1 x ∧ P.map σ = C x * P.map (stay R)

variable {a b : R} {x y : LiftField R} {σ : R →+* LiftField R} {P Q : R[X]}

theorem Lift.ne (hx : Lift (1:R) x) : x ≠ 0 := by
  obtain ⟨u,v,hu,_,he⟩ := hx
  intro hn
  rw [hn,zero_mul] at he
  have h : u = 0 := up_injective R (by rw [←he,map_zero])
  simp [h] at hu

theorem Glide.coeff (hp : Glide σ P) (i : ℕ) : Pure σ (P.coeff i) := by
  obtain ⟨x,hx,he⟩ := hp
  refine ⟨x,hx,?_⟩
  have h := congrArg (fun «Z» : (LiftField R)[X] => «Z».coeff i) he
  simp only [coeff_map,coeff_C_mul,stay,RingHom.comp_apply] at h
  rw [h,mul_comm]

theorem Glide.leading (hp : Glide σ P) : Pure σ P.leadingCoeff :=
  hp.coeff _

theorem Glide.deriv (hp : Glide σ P) : Glide σ (derivative P) := by
  obtain ⟨x,hx,he⟩ := hp
  refine ⟨x,hx,?_⟩
  rw [←derivative_map,←derivative_map,he,derivative_C_mul]

theorem Glide.result (hp : Glide σ P) (hq : Glide σ Q) (e d : ℕ) :
    Pure σ (resultant P Q e d) := by
  obtain ⟨x,hx,he⟩ := hp
  obtain ⟨y,hy,hf⟩ := hq
  have hm {z : LiftField R} (hz : Lift 1 z) (n : ℕ) : Lift 1 (z^n) := by
    induction n with
    | zero => simp [Lift.one]
    | succ n ih => rw [pow_succ]; exact ih.smul hz
  refine ⟨x^d*y^e,(hm hx d).smul (hm hy e),?_⟩
  change σ _ = stay R _ * _
  rw [←resultant_map_map,he,hf,resultant_C_mul_left,resultant_C_mul_right,resultant_map_map]
  ring

theorem Glide.split (hs : ∀ r, Lift r (σ r)) (hp : Glide σ (C a * P))
    (h : C a * P ≠ 0) : Pure σ a ∧ Glide σ P := by
  have hm := hp.leading
  rw [leadingCoeff_mul,leadingCoeff_C] at hm
  have ha : a ≠ 0 := by intro hz; simp [hz] at h
  have hw : Pure σ a := Pure.left hs
    (leadingCoeff_ne_zero.mpr (right_ne_zero_of_mul h)) hm
  refine ⟨hw,?_⟩
  obtain ⟨x,hx,he⟩ := hp
  obtain ⟨y,hy,hf⟩ := hw
  have hh : stay R a ≠ 0 :=
    (map_ne_zero_iff (stay R) ((up_injective R).comp C_injective)).mpr ha
  have hz : σ a ≠ 0 := hf.symm ▸ mul_ne_zero hh hy.ne
  refine ⟨x*y⁻¹,hx.smul hy.inv,?_⟩
  refine mul_left_cancel₀ (show C (σ a) ≠ 0 by simpa using hz) ?_
  rw [Polynomial.map_mul,Polynomial.map_mul,map_C,map_C] at he
  rw [he,←mul_assoc,←map_mul]
  change σ a = stay R a * y at hf
  rw [hf]
  have ht : stay R a*y*(x*y⁻¹)=x*stay R a := by
    have hn := hy.ne
    field_simp
  rw [←ht,map_mul,mul_assoc]
end
end
section
local notation "mc" => MvPolynomial.C
local notation "mx" => MvPolynomial.X
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
abbrev R (k : Type) [Field k] := Polynomial (Frozen k)
abbrev L (k : Type) [Field k] := LiftField (R k)
variable {k : Type} [Field k]

def atom (k : Type) [Field k] (i : Fin 2) : R k :=
  C (algebraMap (Salt k) (Frozen k) (mx i))

theorem act («Y» : Fin 2 → L k) (hy : ∀i, Lift (atom k i) («Y» i)) :
    ∃ σ : R k →+* L k, (∀r, Lift r (σ r)) ∧
      (∀x : k, σ (C (Aster71.Plane.Cramer.incl k x)) = stay (R k) (C (Aster71.Plane.Cramer.incl k x))) ∧
      σ «X» = stay (R k) «X» ∧ ∀i, σ (atom k i) = «Y» i := by
  let γ := (stay (R k)).comp (C.comp (Aster71.Plane.Cramer.incl k))
  let f : Salt k →+* L k := MvPolynomial.eval₂Hom γ «Y»
  let ι := algebraMap (Salt k) (Frozen k)
  have hi := IsFractionRing.injective (Salt k) (Frozen k)
  have hf (r : Salt k) : Lift (C (ι r)) (f r) := by
    induction r using MvPolynomial.induction_on with
    | C a =>
      have h : f (mc a) = γ a := by simp [f]
      rw [h];exact Lift.fixed _
    | add p q hp hq => rw [map_add,map_add,map_add];exact hp.add hq
    | mul_X p i hp =>
      have h : f (mx i) = «Y» i := by simp [f]
      rw [map_mul,map_mul,map_mul,h]
      exact hp.mul (hy i)
  have hinj : Function.Injective f := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro r hr
    obtain ⟨u,v,hu,_,he⟩ := hf r
    rw [hr,zero_mul] at he
    have hz : u=0 := up_injective _ (by rw [←he,map_zero])
    apply hi
    apply C_injective
    change C (ι r) = C (ι 0)
    rw [←hu,hz,map_zero,map_zero,eval_zero]
  let g : Frozen k →+* L k := IsFractionRing.lift hinj
  have hg (r : Salt k) : g (ι r) = f r := IsFractionRing.lift_algebraMap hinj r
  have hc (a : Frozen k) : Lift (C a) (g a) := by
    obtain ⟨r,s,hs,h⟩ := IsFractionRing.div_surjective (Salt k) a
    have hn : ι s ≠ 0 := (map_ne_zero_iff _ hi).mpr (nonZeroDivisors.ne_zero hs)
    have hv := ((isUnit_iff_ne_zero.mpr hn).map (C : Frozen k →+* R k))
    have ht := (hf s).unit_inv hv
    have hq : C ((ι s)⁻¹) = (↑hv.unit⁻¹ : R k) := by
      apply mul_left_cancel₀ (show C (ι s) ≠ 0 by simpa using hn)
      rw [←map_mul,mul_inv_cancel₀ hn,map_one]
      exact (IsUnit.mul_val_inv hv).symm
    change ι r / ι s = a at h
    rw [←h,div_eq_mul_inv,map_mul,map_mul,map_inv₀ g,hg,hg,hq]
    exact (hf r).mul ht
  let σ := eval₂RingHom g (stay (R k) «X»)
  have hm (a : Frozen k) : σ (C a) = g a := by simp [σ]
  have hx : σ «X» = stay (R k) «X» := by simp [σ]
  refine ⟨σ,?_,?_,hx,?_⟩
  · intro r
    induction r using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add];exact hp.add hq
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,hm,hx]
      have hh : Lift («X»^n : R k) (stay (R k) «X» ^ n) := by
        rw [←map_pow];exact Lift.fixed _
      exact (hc a).mul hh
  · intro x
    change σ (C (ι (mc x))) = _
    rw [hm,hg]
    simp [f,γ]
  · intro i
    change σ (C (ι (mx i))) = _
    rw [hm,hg]
    simp [f]
end
section
variable {k : Type} [Field k]
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
abbrev Form4 (k : Type) [Field k] := MvPolynomial (Fin 4) k

def plane (s t : k) : Form4 k →+* k[X][X] :=
  MvPolynomial.eval₂Hom (C.comp C) ![C «X»,«X»,C (C s),C (C t)]

def liftPlane (Q : k[X][X]) : (R k)[X] := Q.map (mapRingHom (Aster71.Plane.Cramer.incl k))

def tile (F : Form4 k) (a b c d : R k) : (R k)[X] :=
  C (a*c) * liftPlane (plane 0 0 F) +
  C (b*c) * liftPlane (plane 1 0 F - plane 0 0 F) +
  C (a*d) * liftPlane (plane 0 1 F - plane 0 0 F) +
  C (b*d) * liftPlane (plane 1 1 F - plane 1 0 F - plane 0 1 F + plane 0 0 F)

def step (F : Form4 k) (l m n p : R k) : (R k)[X] :=
  tile F l m 1 (atom k 1) + tile F 1 (atom k 0) n p

structure Track (A B : Form4 k) (E : (R k)[X]) (w : ℕ) where
  l : R k
  m : R k
  n : R k
  p : R k
  hl : l.natDegree ≤ w
  hm : m.natDegree ≤ w
  hn : n.natDegree ≤ w
  hp : p.natDegree ≤ w
  firstA : step A l m n p = E
  firstB : step B l m n p = 0
  secondA : tile A l m n p = 0
  secondB : tile B l m n p = 0
end
end
section
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Polynomial Finset
open scoped Classical
variable {k : Type} [Field k]
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
def panel (B : Form4 k) (i : ℕ) : Fin 4 → k[X] :=
  ![(plane 0 0 B).coeff i, (plane 1 0 B-plane 0 0 B).coeff i,
    (plane 0 1 B-plane 0 0 B).coeff i,
    (plane 1 1 B-plane 1 0 B-plane 0 1 B+plane 0 0 B).coeff i]

def blade (B : Form4 k) (i j : ℕ) (r s : Fin 4) : k[X] :=
  panel B i r * panel B j s - panel B i s * panel B j r

structure Plucker (B : Form4 k) (T : Fin 4 → Fin 4 → k[X]) (w : ℕ) : Prop where
  bound : ∀r s,(T r s).natDegree ≤ w
  peak : ∃r s,T r s ≠ 0 ∧ (T r s).natDegree = w
  multiple : ∀i j,∃u:k[X],∀r s,blade B i j r s=u*T r s
  source : ∃i j,∃u:k[X],u≠0 ∧ ∀r s,blade B i j r s=u*T r s
  primitive : ∀u:k[X], (∀r s,u∣T r s) → IsUnit u

end
end Aster71.Plane.Cramer.Flux
end
noncomputable section
namespace Aster71.Plane.FreezeCross
set_option linter.all false
open Polynomial
abbrev Col := Fin 178 × Fin 1 × Fin 3 × Fin 3
def mon {k : Type} [Field k] (g : k[X]) (s t : k) (i : Col) : k[X] :=
  g ^ (i.1.val) * g.derivative ^ (i.2.1.val) *
    C s ^ (i.2.2.1.val) * C t ^ (i.2.2.2.val)
end Aster71.Plane.FreezeCross
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Polynomial Finset FreezeCross
open MvPolynomial (degreeOf)
open scoped Classical
variable {k K : Type} [Field k] [Field K]
variable {A B A₀ B₀ : Form k} {ξ : k} {U V R W : k[X]}
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
theorem cross_segment (F : Form k) (h : First.Sized 177 2 2 F)
    (a b : k) (e : Fin 1) :
    ∃ p : Aster71.Plane.FreezeCross.Col → k[X], ∀ (g : k[X]) (s t : k),
      ∑ i, p i * Aster71.Plane.FreezeCross.mon g s t i = First.sample (a*s) (b*t) g F * g.derivative^e.val := by
  have atom (m : Fin 4 →₀ ℕ) (hm : m ∈ F.support) :
      ∃ p : Aster71.Plane.FreezeCross.Col → k[X], ∀ (g : k[X]) (s t : k),
        ∑ i, p i * Aster71.Plane.FreezeCross.mon g s t i =
          First.sample (a*s) (b*t) g (MvPolynomial.monomial m (F.coeff m)) * g.derivative^e.val := by
    have h₁ := (MvPolynomial.monomial_le_degreeOf 1 hm).trans h.1
    have h₂ := (MvPolynomial.monomial_le_degreeOf 2 hm).trans h.2.1
    have h₃ := (MvPolynomial.monomial_le_degreeOf 3 hm).trans h.2.2
    let j : Aster71.Plane.FreezeCross.Col := (⟨m 1,by omega⟩, e, ⟨m 2,by omega⟩, ⟨m 3,by omega⟩)
    let c := C (F.coeff m) * «X»^(m 0) * C a^(m 2) * C b^(m 3)
    refine ⟨fun i => if i=j then c else 0, ?_⟩
    intro g s t
    rw [Finset.sum_eq_single j]
    · simp [Aster71.Plane.FreezeCross.mon,c,j,First.sample,MvPolynomial.eval₂Hom_monomial,Finsupp.prod_pow,
        Fin.prod_univ_four,mul_pow]
      <;> ring
    · intro i _ hi
      simp [hi]
    · simp
  choose! p hp using atom
  refine ⟨fun i => ∑ m ∈ F.support, p m i, ?_⟩
  intro g s t
  conv_rhs => rw [MvPolynomial.as_sum F,map_sum,Finset.sum_mul]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m hm => hp m hm g s t

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.FreezeCross
set_option linter.all false
section
open MvPolynomial Finset QuadTaylor.Euler.Simple
open scoped Classical
variable {k ι : Type} [Field k]
set_option maxHeartbeats 850000
set_option maxRecDepth 7000
private def powers (i:Col) (n:ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![n,i.1.val,i.2.2.1.val,i.2.2.2.val]

private def piece (Q:Col→Polynomial k) (b:Fin 1) : Four k :=
  ∑ i:Col, if i.2.1=b then
    ∑ n∈(Q i).support, monomial (powers i n) ((Q i).coeff n)
    else 0

private theorem piece_degree (Q:Col→Polynomial k) (b:Fin 1) (j:Fin 4) (d:ℕ)
    (h:∀ i n, powers i n j ≤ d) : degreeOf j (piece Q b)≤d := by
  unfold piece
  refine (degreeOf_sum_le ..).trans (Finset.sup_le fun i hi => ?_)
  split
  · refine (degreeOf_sum_le ..).trans (Finset.sup_le fun n hn => ?_)
    rw [degreeOf_monomial_eq _ _ (Polynomial.mem_support_iff.mp hn)]
    exact h i n
  simp

private theorem piece_size (Q:Col→Polynomial k) (b:Fin 1) :
    degreeOf 1 (piece Q b)≤177 ∧ degreeOf 2 (piece Q b)≤2 ∧ degreeOf 3 (piece Q b)≤2 :=
  ⟨piece_degree Q b 1 177 (fun i n => Nat.le_of_lt_succ i.1.isLt),
    piece_degree Q b 2 2 (fun i n => Nat.le_of_lt_succ i.2.2.1.isLt),
    piece_degree Q b 3 2 (fun i n => Nat.le_of_lt_succ i.2.2.2.isLt)⟩

private theorem powers_inj {i j:Col} {n m:ℕ} (hb:i.2.1=j.2.1) (he:powers i n=powers j m) :
    i=j ∧ n=m := by
  have h (a:Fin 4) : powers i n a=powers j m a := congrArg (fun u:Fin 4 →₀ ℕ => u a) he
  exact ⟨Prod.ext (Fin.ext (h 1)) (Prod.ext hb (Prod.ext (Fin.ext (h 2)) (Fin.ext (h 3)))),h 0⟩

private theorem piece_coeff (Q:Col→Polynomial k) (i:Col) (n:ℕ)
    (hn:n∈(Q i).support) :
    (piece Q i.2.1).coeff (powers i n) = (Q i).coeff n := by
  rw [piece,coeff_sum,Finset.sum_eq_single_of_mem i (mem_univ _)]
  · rw [if_pos rfl,coeff_sum,Finset.sum_eq_single_of_mem n hn,coeff_monomial,if_pos rfl]
    intro m hm hne
    rw [coeff_monomial,if_neg (fun h => hne (powers_inj rfl h).2)]
  intro j _ hj
  split
  · next hb =>
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [coeff_monomial,if_neg (fun h => hj (powers_inj hb h).1)]
  simp

private theorem piece_apply (Q:Col→Polynomial k) (g:Polynomial k) (s t:k) (b:Fin 1) :
    applyTo g s t (piece Q b) =
      ∑ i:Col, if i.2.1=b then
        Q i * g^i.1.val * Polynomial.C s ^ i.2.2.1.val * Polynomial.C t ^ i.2.2.2.val
        else 0 := by
  rw [piece,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · rw [map_sum]
    conv_rhs => rw [Polynomial.as_sum_support_C_mul_X_pow (Q i),
      Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [applyTo,eval₂Hom_monomial,Finsupp.prod_fintype]
    · simp [powers,Fin.prod_univ_succ]
      ring
    intro i
    exact pow_zero _
  exact map_zero _

theorem recover {Γ:Finset ι} {g:ι→Polynomial k} {S T:ι→k} {Q:Col→Polynomial k}
    (hQ:Q≠0) (h:∀ z∈Γ, ∑ i,Q i * mon (g z) (S z) (T z) i=0) :
    ∃ A:Four k,A≠0 ∧ degreeOf 1 A≤177 ∧ degreeOf 2 A≤2 ∧ degreeOf 3 A≤2 ∧
      ∀ z∈Γ, applyTo (g z) (S z) (T z) A = 0 := by
  obtain ⟨ha,hb,hc⟩ := piece_size Q 0
  refine ⟨piece Q 0,?_,ha,hb,hc,?_⟩
  · intro hh
    apply hQ
    funext i
    apply Polynomial.ext
    intro n
    rw [Pi.zero_apply,Polynomial.coeff_zero]
    by_contra hn
    have hx := piece_coeff Q i n (Polynomial.mem_support_iff.mpr hn)
    rw [Subsingleton.elim i.2.1 0,hh] at hx
    simp at hx
    exact hn hx.symm
  intro z hz
  rw [piece_apply]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (h z hz)
  rcases i with ⟨i,b,j,l⟩
  fin_cases b <;> simp [mon] <;> ring

end
section
open Polynomial Finset
open scoped Classical
variable {k : Type} [Field k]
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
theorem col_count : Fintype.card Col = 1602 := by
  simp [Col,Fintype.card_prod]

theorem tariff : (∑ i : Col, (121-i.1.val)) = 66429 := by
  have h : (∑ i : Fin 178, (121-i.val)) = 7381 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => 121-i)]
    rw [← sum_range_add_sum_Ico _ (show 121 ≤ 178 by decide)]
    have h₁ : ∑ i ∈ Ico 121 178, (121-i) = 0 := sum_eq_zero fun i hi =>
      Nat.sub_eq_zero_of_le (mem_Ico.mp hi).1
    rw [h₁, add_zero]
    have hu : (∑ i ∈ range 121, (121-i)) + (∑ i ∈ range 121, i) = 121*121 := by
      rw [← sum_add_distrib]
      exact sum_const_nat (fun i hi => Nat.sub_add_cancel (mem_range.mp hi).le)
    rw [sum_range_id] at hu
    exact Nat.add_right_cancel (show (∑ i ∈ range 121, (121-i)) + 7260 = 7381 + 7260 from hu)
  change ∑ i : Fin 178 × Fin 1 × Fin 3 × Fin 3, (121-i.1.val) = _
  rw [Fintype.sum_prod_type]
  simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
  rw [← mul_sum, h]
  decide

theorem sum_weight : (∑ i : Col, (i.1.val+i.2.1.val)) = 141777 := by
  change ∑ i : Fin 178 × Fin 1 × Fin 3 × Fin 3, (i.1.val+i.2.1.val) = _
  rw [sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  simp only [← mul_sum, Fin.sum_univ_eq_sum_range (fun i => i), sum_range_id]
  norm_num

def block (g : Col → k[X]) (s t : Col → k) : Matrix Col Col k[X] :=
  Matrix.of fun i j => mon (g i) (s i) (t i) j

theorem block_bound (g : Col → k[X]) (s t : Col → k)
    (hg : ∀ i,(g i).natDegree ≤ 132162) :
    (block g s t).det.natDegree ≤ 18737531874 := by
  have h (i j : Col) : ((block g s t) i j).natDegree ≤ (j.1.val + j.2.1.val)*132162 := by
    change (mon (g i) (s i) (t i) j).natDegree ≤ _
    unfold mon
    have hd := (natDegree_derivative_le (g i)).trans ((Nat.sub_le ..).trans (hg i))
    refine (natDegree_mul_le ..).trans ?_
    refine (add_le_add (natDegree_mul_le ..) natDegree_pow_le).trans ?_
    rw [natDegree_C,mul_zero,add_zero]
    refine (add_le_add (natDegree_mul_le ..) natDegree_pow_le).trans ?_
    rw [natDegree_C,mul_zero,add_zero,add_mul]
    exact add_le_add (natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hg i)))
      (natDegree_pow_le.trans (Nat.mul_le_mul_left _ hd))
  rw [Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  have hh := (Polynomial.natDegree_prod_le univ (fun i => block g s t (σ i) i)).trans
    (sum_le_sum fun i _ => h (σ i) i)
  rw [← sum_mul,sum_weight] at hh
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs <;>
    simpa [hs,Units.smul_def] using hh

private def translated (g : Col → k[X]) (s t : Col → k) (r : k) : Matrix Col Col k[X] :=
  Matrix.of fun i j => (g i-C r)^j.1.val * (g i).derivative^j.2.1.val *
    C (s i)^j.2.2.1.val*C (t i)^j.2.2.2.val

private theorem shift (g : Col → k[X]) (s t : Col → k) (r : k) :
    (translated g s t r).det ∣ (block g s t).det := by
  let v (j : Col) (m : ℕ) : Col := (⟨m % 178, Nat.mod_lt _ Dp⟩, j.2)
  let B : Matrix Col Col k[X] := Matrix.of fun l j =>
    ∑ m ∈ range (j.1.val+1), if l=v j m then C r ^ (j.1.val-m) * (↑(j.1.val.choose m) : k[X]) else 0
  have he : block g s t = translated g s t r * B := by
    ext i j : 1
    rw [Matrix.mul_apply]
    change mon (g i) (s i) (t i) j = _
    simp only [B, Matrix.of_apply, mul_sum]
    rw [sum_comm]
    unfold mon
    rw [show g i ^ j.1.val = ((g i-C r) + C r) ^ j.1.val by rw [sub_add_cancel],add_pow]
    simp only [sum_mul]
    refine sum_congr rfl fun m hm => ?_
    rw [sum_eq_single (v j m)]
    · have h : m<178 := by have hj := j.1.isLt; have := mem_range.mp hm; omega
      simp only [translated,Matrix.of_apply,v,Nat.mod_eq_of_lt h,if_true]
      ring
    · intro b _ hb
      simp [hb]
    · simp
  rw [he, Matrix.det_mul]
  exact dvd_mul_right _ _

theorem block_order (g : Col → k[X]) (s t : Col → k) (a r : k)
    (hn : (block g s t).det ≠ 0) :
    (∑ i : Col, if (g i).eval a = r then 121 else 0) ≤
      rootMultiplicity a (block g s t).det + 66429 := by
  rw [← Nat.sub_le_iff_le_add,le_rootMultiplicity_iff hn]
  refine dvd_trans ?_ (shift g s t r)
  rw [Matrix.det_apply']
  apply dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  let cost (i : Col) : ℕ := if (g (σ i)).eval a = r then i.1.val else 0
  have he : (∑ i : Col, if (g i).eval a=r then 121 else 0) ≤ ∑ i : Col, (cost i + (121-i.1.val)) := by
    rw [← Equiv.sum_comp σ (fun i => if (g i).eval a = r then 121 else 0)]
    exact sum_le_sum fun i _ => by dsimp only [cost]; split <;> omega
  rw [sum_add_distrib,tariff] at he
  refine dvd_trans (pow_dvd_pow («X»-C a) (Nat.sub_le_iff_le_add.mpr he)) ?_
  rw [← prod_pow_eq_pow_sum]
  refine prod_dvd_prod_of_dvd _ _ fun i _ => ?_
  unfold cost
  split
  · next h =>
      have hdiv : «X»-C a ∣ g (σ i)-C r := by
        rw [dvd_iff_isRoot,IsRoot,eval_sub,eval_C,h,sub_self]
      simp only [translated,Matrix.of_apply]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (pow_dvd_pow_of_dvd hdiv _) _) _) _
  · simp
end
section
open Polynomial Finset Matrix
open scoped Classical
variable {k ι : Type} [Field k]
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
private theorem order_sum (P : k[X]) (I : Finset ι) (s : ι → k) (hs : Set.InjOn s (I : Set ι))
    (ξ : k) (hx : ∀ i ∈ I,s i ≠ ξ) :
    rootMultiplicity ξ P + ∑ i ∈ I, rootMultiplicity (s i) P ≤ P.natDegree := by
  have he : ξ ∉ I.image s := by
    intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact hx i hi rfl
  rw [← sum_image (f:=fun z => rootMultiplicity z P) hs, ← sum_insert (f:=fun z => rootMultiplicity z P) he]
  let W := insert ξ (I.image s)
  have hw : ∑ z ∈ W, rootMultiplicity z P = ∑ z ∈ W ∩ P.roots.toFinset, rootMultiplicity z P := by
    symm
    apply sum_subset inter_subset_left
    intro z hz h
    have hv : z ∉ P.roots := fun e => h (mem_inter.mpr ⟨hz,Multiset.mem_toFinset.mpr e⟩)
    rw [← count_roots, Multiset.count_eq_zero_of_notMem hv]
  rw [hw]
  refine (sum_le_sum_of_subset inter_subset_right).trans ?_
  simpa only [← count_roots,Multiset.toFinset_sum_count_eq] using
    (show ∑ z ∈ P.roots.toFinset, Multiset.count z P.roots ≤ P.natDegree by
      rw [Multiset.toFinset_sum_count_eq]; exact card_roots' _)

private theorem erase_site (I : Finset ι) (s : ι → k) (hs : Set.InjOn s (I : Set ι))
    (ξ : k) (P : ι → Prop) :
    (I.filter P).card ≤ ((I.filter fun i => s i ≠ ξ).filter P).card + 1 := by
  let J := (I.filter P).filter fun i => s i = ξ
  have bound : J.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    obtain ⟨hj,hf⟩ := mem_filter.mp hj
    exact hs (mem_filter.mp hi).1 (mem_filter.mp hj).1 (he.trans hf.symm)
  rw [← card_filter_add_card_filter_not (s:=I.filter P) (fun i => s i = ξ)]
  rw [add_comm]
  apply Nat.add_le_add _ bound
  apply card_le_card
  intro i hi
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  obtain ⟨hi,hp⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hi,he⟩, hp⟩

theorem cost (I : Finset ι) (g : Col → k[X]) (s t : Col → k)
    (site value : ι → k) (hN : I.card ≤ 262144)
    (hI : Set.InjOn site (I : Set ι))
    (hA : ∀ j,178305 ≤ (I.filter fun i => (g j).eval (site i)=value i).card)
    (hg : ∀ j,(g j).natDegree ≤ 132162) (ξ : k) (hn : (block g s t).det ≠ 0) : rootMultiplicity ξ (block g s t).det ≤ 1588691682 := by
  let J := I.filter fun i => site i ≠ ξ
  have hJ : J ⊆ I := filter_subset _ _
  have hJ₁ : J.card ≤ 262144 := (card_le_card hJ).trans hN
  have hJ₂ (j : Col) : 178304 ≤ (J.filter fun i => (g j).eval (site i)=value i).card :=
    Nat.le_of_succ_le_succ ((hA j).trans
      (erase_site I site hI ξ (fun i => (g j).eval (site i)=value i)))
  have hs := order_sum (block g s t).det J site (hI.mono hJ) ξ (fun i hi => (mem_filter.mp hi).2)
  have lower : 1602 * (178304*121) ≤
      ∑ i ∈ J, ∑ j : Col, if (g j).eval (site i) = value i then 121 else 0 := by
    rw [sum_comm]
    rw [← col_count,← card_univ,← smul_eq_mul,← sum_const]
    refine sum_le_sum fun j _ => ?_
    rw [← sum_filter, sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (hJ₂ j)
  have hb := lower.trans (sum_le_sum (fun i _ => block_order g s t (site i) (value i) hn))
  rw [sum_add_distrib,sum_const,smul_eq_mul] at hb
  have hx := block_bound g s t hg
  omega

theorem margin (M : Matrix Col Col k[X]) (hn : M.det ≠ 0)
    (ξ : k) (hc : rootMultiplicity ξ M.det ≤ 1588691682)
    (P : Col → k[X]) (hm : ∀ i,(«X»-C ξ)^2130706433 ∣ ∑ j, P j * M i j) :
    ∀ i,(«X»-C ξ)^542014751 ∣ P i := by
  intro i
  by_cases hp₀ : P i=0
  · rw [hp₀];exact dvd_zero _
  have hd : («X»-C ξ)^2130706433 ∣ (M.adjugate *ᵥ (M *ᵥ P)) i := by
    change («X»-C ξ)^2130706433 ∣ ∑ j, M.adjugate i j * (∑ l, M j l * P l)
    apply dvd_sum
    intro j _
    apply dvd_mul_of_dvd_right
    simpa only [mul_comm] using hm j
  rw [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec,
    Pi.smul_apply,smul_eq_mul] at hd
  rw [← le_rootMultiplicity_iff (mul_ne_zero hn hp₀),rootMultiplicity_mul (mul_ne_zero hn hp₀)] at hd
  rw [← le_rootMultiplicity_iff hp₀]
  omega

end
end Aster71.Plane.FreezeCross
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Polynomial Finset Cramer Euler.Simple
open MvPolynomial (degreeOf)
open scoped Classical
variable {k K : Type} [Field k] [Field K]
variable {A B P Q β R : Form k}
variable {α : Type} {Γ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k} {δ d e H N : ℕ} {μ : α → ℕ}
local notation "mc" => MvPolynomial.C
section
variable [Infinite k] [CharP k 2130706433]
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
theorem Firm.cross_block (h : Firm Γ g S T I site value A B) :
    ∃ a : FreezeCross.Col → k, (∀ i,a i ∈ Γ) ∧
      (FreezeCross.block (g ∘ a) (S ∘ a) (T ∘ a)).det ≠ 0 := by
  by_contra! hzero
  obtain ⟨M,hM,hm⟩ := Freeze.exists_kernel Γ
    (fun z => FreezeCross.mon (g z) (S z) (T z)) hzero
  obtain ⟨J,hJ,hy,hs,ht,hz⟩ := FreezeCross.recover hM hm
  have hb := Cubic.Grid.Generic.mixed_transfer (value:=value) h.size
    (fun z hz => le_trans (by decide : 178304≤178305) (h.hits z hz)) h.sites h.inj
    h.degrees S T A B 171 Dp h.num.2 h.den.2 h.num.1 h.den.1 h.equation
    h.reg 2 177 J hJ hy hs ht hz
  have h₀ := h.large
  omega

theorem Firm.cross_extend (h : Firm Γ g S T I site value A B)
    (ξ : k) {F : Form k} (hf : First.Sized 177 2 2 F)
    (hh : ∀ z∈Γ,(«X»-C ξ)^2130706433 ∣ applyTo (g z) (S z) (T z) F) :
    ∀ (y : k[X]) (s t : k), («X»-C ξ)^542014751 ∣ applyTo y s t F := by
  obtain ⟨a,ha,hb⟩ := h.cross_block
  obtain ⟨P,hP⟩ := cross_segment F hf 1 1 0
  have hp (y : k[X]) (s t : k) :
      ∑ i,P i * FreezeCross.mon y s t i = applyTo y s t F := by
    change ∑ i,P i * FreezeCross.mon y s t i = First.sample s t y F
    simpa only [one_mul,Fin.val_zero,pow_zero,mul_one] using hP y s t
  have hc := FreezeCross.cost I (g ∘ a) (S ∘ a) (T ∘ a) site value h.size h.sites
    (fun i => h.hits (a i) (ha i)) (fun i => h.degrees (a i) (ha i)) ξ hb
  have hd := FreezeCross.margin _ hb ξ hc P
    (fun i => by
      change («X»-C ξ)^2130706433 ∣ ∑ j,P j * FreezeCross.mon (g (a i)) (S (a i)) (T (a i)) j
      rw [hp]
      exact hh _ (ha i))
  intro y s t
  rw [←hp]
  exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (hd i) _

end
section
variable {ξ : k}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
structure Crossed (ξ : k) (A B P Q : Form k) : Prop where
  width : Aster71.Plane.QuadTaylor.Euler.Simple.narrow P
  span : Aster71.Plane.QuadTaylor.Euler.Simple.narrow Q
  regular : ∃ (y : k[X]) (s t : k), (applyTo y s t Q).eval ξ ≠ 0
  meet : ∀ (y : k[X]) (s t : k), («X»-C ξ)^542014751 ∣
    applyTo y s t A * applyTo y s t Q - applyTo y s t B * applyTo y s t P

theorem Firm.relay (h : Firm Γ g S T I site value A B)
    (ha : degreeOf 1 A ≤ 7) (hb : degreeOf 1 B ≤ 7)
    (hp : First.Sized 170 1 1 P) (hq : First.Sized 170 1 1 Q)
    (hr : ∀z∈Γ,(applyTo (g z) (S z) (T z) Q).eval ξ ≠ 0)
    (he : ∀z∈Γ,(«X»-C ξ)^2130706433 ∣ applyTo (g z) (S z) (T z) Q * (g z).derivative -
      applyTo (g z) (S z) (T z) P) : Crossed ξ A B P Q := by
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0<Γ.card by have := h.large;omega)
  refine ⟨hp.2,hq.2,⟨_,_,_,hr z hz⟩,?_⟩
  have hF : First.Sized 177 2 2 (A*Q-B*P) := by
    have step (i : Fin 4) (a b : ℕ) (h₁ : degreeOf i A≤a) (h₂ : degreeOf i B≤a)
        (h₃ : degreeOf i P≤b) (h₄ : degreeOf i Q≤b) : degreeOf i (A*Q-B*P) ≤ a+b :=
      (MvPolynomial.degreeOf_sub_le ..).trans (max_le
        ((MvPolynomial.degreeOf_mul_le ..).trans (Nat.add_le_add h₁ h₄))
        ((MvPolynomial.degreeOf_mul_le ..).trans (Nat.add_le_add h₂ h₃)))
    exact ⟨step _ _ _ ha hb hp.1 hq.1,step _ _ _ h.num.2.1 h.den.2.1 hp.2.1 hq.2.1,
      step _ _ _ h.num.2.2 h.den.2.2 hp.2.2 hq.2.2⟩
  have hZ (w) (hw : w∈Γ) :
      («X»-C ξ)^2130706433 ∣ applyTo (g w) (S w) (T w) (A*Q-B*P) := by
    rw [map_sub,map_mul,map_mul,h.equation _ hw]
    convert dvd_mul_of_dvd_right (he _ hw) (applyTo (g w) (S w) (T w) B) using 1
    ring
  simpa only [map_sub,map_mul] using h.cross_extend ξ hF hZ

end
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
section
namespace Cross
local notation "mx" => MvPolynomial.X
def spot (r : Bool) (y : k[X]) (s t : k) : Form k →+* k[X] :=
  if r then applyTo y t s else applyTo y s t

def bend (r : Bool) (y : k[X]) (t : k) (A B : Form k) : k[X] :=
  spot r y 0 t A * spot r y 1 t B - spot r y 1 t A * spot r y 0 t B

theorem line (r : Bool) (y : k[X]) (s t : k) (h : Aster71.Plane.QuadTaylor.Euler.Simple.narrow A) :
    spot r y s t A = spot r y 0 t A + C s*(spot r y 1 t A-spot r y 0 t A) := by
  cases r
  · simpa [spot] using Origin.affine y 0 t s h
  · simp only [spot,if_true]
    rw [MvPolynomial.as_sum A,map_sum,map_sum,map_sum,←sum_sub_distrib,mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun m hm => ?_
    have hk := (MvPolynomial.monomial_le_degreeOf 3 hm).trans h.2
    rcases (by omega : m 3=0 ∨ m 3=1) with hh|hh <;>
      simp [applyTo,MvPolynomial.eval₂Hom_monomial,Finsupp.prod_pow,Fin.prod_univ_four,hh] <;> ring

theorem free [Infinite k] [CharP k 2130706433] (h : Firm Γ g S T I site value A B)
    (r : Bool) : ∃ (y : k[X]) (t : k), bend r y t A B ≠ 0 := by
  by_contra! h0
  let a := if r then T else S
  let b := if r then S else T
  let c := fun z => if spot r (g z) 0 (b z) B = 0 then (1:k) else 0
  let U := if r then S else c
  let V := if r then c else T
  let j : Fin 4 := if r then 3 else 2
  have h₀ (z) : applyTo (g z) (S z) (T z)=spot r (g z) (a z) (b z) := by
    cases r <;> rfl
  have h₁ (z) : applyTo (g z) (U z) (V z)=spot r (g z) (c z) (b z) := by
    cases r <;> rfl
  have hr (z) (hz : z∈Γ) : applyTo (g z) (U z) (V z) B ≠ 0 := by
    rw [h₁]
    have hn := h.reg z hz
    rw [h₀,line _ _ _ _ h.den.2] at hn
    unfold c
    split
    · rename_i he
      intro h'
      simp [he,h'] at hn
    assumption
  have he (z) (hz : z∈Γ) : applyTo (g z) (U z) (V z) A =
      applyTo (g z) (U z) (V z) B * (g z).derivative := by
    apply mul_left_cancel₀ (h.reg z hz)
    rw [←mul_assoc,mul_comm _ (applyTo _ _ _ B),mul_assoc,←h.equation _ hz,h₀,h₁]
    have hh := h0 (g z) (b z)
    unfold bend at hh
    rw [line _ _ (a z) _ h.den.2,line _ _ (c z) _ h.num.2,
      line _ _ (c z) _ h.den.2,line _ _ (a z) _ h.num.2]
    linear_combination (C (a z)-C (c z)) * hh
  let J : Form k := mx j * (mx j - 1)
  have hn : J ≠ 0 := by
    refine mul_ne_zero (MvPolynomial.X_ne_zero _) (sub_ne_zero.mpr ?_)
    intro h'
    have := congrArg (MvPolynomial.eval (fun _ : Fin 4 => (0:k))) h'
    simp at this
  have hd (i : Fin 4) : degreeOf i J ≤ 2 := by
    refine (MvPolynomial.degreeOf_mul_le ..).trans
      ((Nat.add_le_add le_rfl (MvPolynomial.degreeOf_sub_le ..)).trans ?_)
    simp [MvPolynomial.degreeOf_X];split <;> decide
  have hj (z) (_ : z∈Γ) : applyTo (g z) (U z) (V z) J = 0 := by
    have hx : applyTo (g z) (U z) (V z) (mx j)=C (c z) := by
      cases r <;> simp [applyTo,U,V,j]
    unfold J
    rw [map_mul,map_sub,map_one,hx]
    unfold c
    split <;> simp
  have pay := Cubic.Grid.Generic.transfer_raw h.size
    (fun z hz => le_trans (by decide : 178304≤178305) (h.hits z hz)) h.sites h.inj h.degrees U V
    A B 171 Dp h.num.2 h.den.2 h.num.1 h.den.1 he hr 2 Dp
    J hn ((hd 1).trans Dp) (hd 2) (hd 3) hj
  have := h.large
  omega
end Cross
end
section
namespace Cross
open Filter

def sample (x : k) (y s t : k[X]) : Form k →+* k[X] :=
  MvPolynomial.eval₂Hom C ![C x,y,s,t]

theorem sample_at (x z : k) (y s t : k[X]) (P : Form k) :
    (sample x y s t P).eval z =
      (applyTo (C (y.eval z)) (s.eval z) (t.eval z) P).eval x := by
  suffices (evalRingHom z).comp (sample x y s t) =
      (evalRingHom x).comp (applyTo (C (y.eval z)) (s.eval z) (t.eval z)) from
    DFunLike.congr_fun this P
  refine MvPolynomial.ringHom_ext (fun _ => ?_) (fun i => ?_)
  · simp [sample,applyTo]
  · fin_cases i <;> simp [sample,applyTo]

theorem restrict_at (x s t : k) («Y» : k[X]) (P : Form k) :
    (applyTo (C («Y».eval x)) s t P).eval x = (applyTo «Y» s t P).eval x := by
  suffices (evalRingHom x).comp (applyTo (C («Y».eval x)) s t) =
      (evalRingHom x).comp (applyTo «Y» s t) from DFunLike.congr_fun this P
  refine MvPolynomial.ringHom_ext (fun _ => ?_) (fun i => ?_)
  · simp [applyTo]
  · fin_cases i <;> simp [applyTo]

theorem typical {p : k[X]} {a : k} (h : p.eval a ≠ 0) :
    ∀ᶠ i in cofinite, p.eval i ≠ 0 := by
  have hn : p ≠ 0 := by intro he;rw [he,eval_zero] at h;contradiction
  rw [eventually_cofinite]
  exact p.roots.toFinset.finite_toSet.subset (fun z hz =>
    Multiset.mem_toFinset.mpr ((mem_roots hn).mpr (not_not.mp hz)))

theorem usual_at (x : k) (y s t : k[X]) (a : k)
    (h : (applyTo (C (y.eval a)) (s.eval a) (t.eval a) P).eval x ≠ 0) :
    ∀ᶠ z in cofinite, (applyTo (C (y.eval z)) (s.eval z) (t.eval z) P).eval x ≠ 0 := by
  simp only [←sample_at] at h ⊢
  exact typical h

theorem usually [Infinite k] (y s t : k[X]) (a : k)
    (h : applyTo (C (y.eval a)) (s.eval a) (t.eval a) P ≠ 0) :
    ∀ᶠ z in cofinite, applyTo (C (y.eval z)) (s.eval z) (t.eval z) P ≠ 0 := by
  obtain ⟨x,hx⟩ : ∃ x : k, (applyTo (C (y.eval a)) (s.eval a) (t.eval a) P).eval x ≠ 0 := by
    by_contra! hh
    exact h (Polynomial.funext fun x => by rw [hh,eval_zero])
  filter_upwards [usual_at x y s t a hx] with z hz
  intro he
  rw [he,eval_zero] at hz
  contradiction

def wind (r : Bool) (x : k) (y t : k[X]) (s : k) : Form k →+* k[X] :=
  if r then sample x y t (C s) else sample x y (C s) t

theorem wind_at (r : Bool) (x z : k) (y t : k[X]) (s : k) (P : Form k) :
    (wind r x y t s P).eval z = (spot r (C (y.eval z)) s (t.eval z) P).eval x := by
  cases r <;> simp [wind,sample_at,spot]

theorem usual_bend [Infinite k] (r : Bool) (y t : k[X]) (a : k)
    (h : bend r (C (y.eval a)) (t.eval a) A B ≠ 0) :
    ∀ᶠ z in cofinite, bend r (C (y.eval z)) (t.eval z) A B ≠ 0 := by
  obtain ⟨x,hx⟩ : ∃ x : k, (bend r (C (y.eval a)) (t.eval a) A B).eval x ≠ 0 := by
    by_contra! hh
    exact h (Polynomial.funext fun x => by rw [hh,eval_zero])
  let p := wind r x y t 0 A * wind r x y t 1 B - wind r x y t 1 A * wind r x y t 0 B
  have he (z : k) : p.eval z = (bend r (C (y.eval z)) (t.eval z) A B).eval x := by
    simp only [p,bend,eval_sub,eval_mul,wind_at]
  filter_upwards [typical (show p.eval a ≠ 0 by rwa [he])] with z hz
  intro hh
  rw [he,hh,eval_zero] at hz
  contradiction
end Cross
end
section
namespace Cross
open Filter
variable [Infinite k] {ξ : k}

theorem pick_bend [CharP k 2130706433] (h : Firm Γ g S T I site value A B)
    (r : Bool) : ∀ᶠ y : k in cofinite, ∀ᶠ s : k in cofinite, bend r (C y) s A B ≠ 0 := by
  obtain ⟨«Y»,t,hY⟩ := free h r
  obtain ⟨x,hx⟩ : ∃ x : k, (bend r «Y» t A B).eval x ≠ 0 := by
    by_contra! hh
    exact hY (Polynomial.funext fun x => by rw [hh,eval_zero])
  have hy : bend r (C («Y».eval x)) t A B ≠ 0 := by
    intro he
    apply hx
    rw [←eval_zero (x:=x),←he]
    cases r <;> simp only [bend,spot,if_true,Bool.false_eq_true,if_false,eval_mul,eval_sub,restrict_at]
  have ht : ∀ᶠ y : k in cofinite, bend r (C y) t A B ≠ 0 := by
    simpa only [eval_X,eval_C] using usual_bend (A:=A) (B:=B) r «X» (C t) («Y».eval x)
      (by simpa only [eval_X,eval_C] using hy)
  filter_upwards [ht] with y hh
  simpa only [eval_X,eval_C] using usual_bend (A:=A) (B:=B) r (C y) «X» t
    (by simpa only [eval_X,eval_C] using hh)

theorem pick_box {«Y» : k[X]} {s t : k} (hn : (applyTo «Y» s t B).eval ξ ≠ 0) :
    ∀ᶠ y : k in cofinite, ∀ᶠ u : k in cofinite, ∀ᶠ v : k in cofinite,
      (applyTo (C y) u v B).eval ξ ≠ 0 := by
  have ht : ∀ᶠ y : k in cofinite, (applyTo (C y) s t B).eval ξ ≠ 0 := by
    simpa only [eval_X,eval_C] using usual_at (P:=B) ξ «X» (C s) (C t) («Y».eval ξ)
      (by simpa only [eval_X,eval_C,restrict_at] using hn)
  filter_upwards [ht] with y hy
  have hu : ∀ᶠ u : k in cofinite, (applyTo (C y) u t B).eval ξ ≠ 0 := by
    simpa only [eval_X,eval_C] using usual_at (P:=B) ξ (C y) «X» (C t) s
      (by simpa only [eval_X,eval_C] using hy)
  filter_upwards [hu] with u he
  simpa only [eval_X,eval_C] using usual_at (P:=B) ξ (C y) (C u) «X» t
    (by simpa only [eval_X,eval_C] using he)

structure Hub (ξ y s t : k) (A B Q : Form k) : Prop where
  «Y» : bend true (C y) s A B ≠ 0
  Xs : ∀ᶠ u : k in cofinite, bend false (C y) u A B ≠ 0
  good : applyTo (C y) s t B ≠ 0
  raw : (applyTo (C y) s t Q).eval ξ ≠ 0

theorem hub [CharP k 2130706433] (h : Firm Γ g S T I site value A B) (hc : Crossed ξ A B P Q) :
    ∀ᶠ y : k in cofinite, ∃ s t, Hub ξ y s t A B Q := by
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0<Γ.card by have := h.large;omega)
  obtain ⟨«Y»,s,t,hQ⟩ := hc.regular
  obtain ⟨x,hx⟩ : ∃ x : k, (applyTo (g z) (S z) (T z) B).eval x ≠ 0 := by
    by_contra! hh
    exact h.reg z hz (Polynomial.funext fun x => by rw [hh,eval_zero])
  filter_upwards [pick_box hx,pick_box hQ,pick_bend h true,pick_bend h false]
    with y hb hq h₁ h₂
  obtain ⟨u,⟨hu,hv⟩,hr⟩ := ((hb.and hq).and h₁).exists
  obtain ⟨v,hh,hv'⟩ := (hu.and hv).exists
  exact ⟨u,v,hr,h₂,by intro he;rw [he,eval_zero] at hh;contradiction,hv'⟩
end Cross
end
section
namespace Cross
open Cubic.Fuss Koala29.Contact.Syl

private theorem attach_low (F : Salt k) : degreeOf 0 (attach k F)≤0 := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [Cubic.Fuss.attach]
  | add F G hf hg =>
    rw [map_add]
    exact (MvPolynomial.degreeOf_add_le ..).trans (max_le hf hg)
  | mul_X F i hf =>
    rw [map_mul]
    refine (MvPolynomial.degreeOf_mul_le ..).trans ((Nat.add_le_add hf le_rfl).trans ?_)
    fin_cases i <;> simp [Cubic.Fuss.attach,MvPolynomial.degreeOf_X]


theorem small_x (hw : weighted (polar k β) N H) :
    degreeOf 0 β≤H := by
  conv_lhs => rw [reassemble β]
  refine (MvPolynomial.degreeOf_sum_le ..).trans (Finset.sup_le fun p hp => ?_)
  by_cases h : H<p.1
  · have he : Euler.Simple.pick β p.1 p.2=0 := by
      apply IsFractionRing.injective (Salt k) (Frozen k)
      rw [← Origin.polar_pick,map_zero]
      by_cases ht : (polar k β).coeff p.2=0
      · rw [ht,coeff_zero]
      have := hw p.2 ht
      exact coeff_eq_zero_of_natDegree_lt (by omega)
    simp [he]
  refine (MvPolynomial.degreeOf_mul_le ..).trans ((Nat.add_le_add
    ((MvPolynomial.degreeOf_mul_le ..).trans ((Nat.add_le_add (attach_low _) (MvPolynomial.degreeOf_pow_le ..))))
    (MvPolynomial.degreeOf_pow_le ..)).trans ?_)
  simpa [MvPolynomial.degreeOf_X] using le_of_not_gt h

structure Small (A B : Form k) : Prop where
  num : ∀ y s t : k, (applyTo (C y) s t A).natDegree≤1057296
  den : ∀ y s t : k, (applyTo (C y) s t B).natDegree≤1057296

theorem compact [Infinite k] [CharP k 2130706433] (h : Firm Γ g S T I site value A B)
    (hd : d=max (degreeOf 1 A) (degreeOf 1 B+1)) (hd₁ : 5≤d) (hd₂ : d≤7) : Small A B := by
  have hb := h.roof hd hd₁ hd₂
  obtain ⟨hp,hq⟩ := polar_weights A B 132162
  constructor
  · intro y s t
    exact (Sieve.River.apply_bound s t (small_x hp) h.num.1
      (natDegree_C (R:=k) (a:=y)).le).trans (by omega)
  · intro y s t
    exact (Sieve.River.apply_bound s t (small_x hq) h.den.1
      (natDegree_C (R:=k) (a:=y)).le).trans (by omega)

theorem Small.bounded (h : Small A B) (r : Bool) (y t : k) :
    (bend r (C y) t A B).natDegree≤2114592 := by
  unfold bend
  cases r <;> simp only [spot,if_true,Bool.false_eq_true,if_false] <;>
    exact natDegree_sub_le _ _ |>.trans (max_le
      ((natDegree_mul_le ..).trans (Nat.add_le_add (h.num ..) (h.den ..)))
      ((natDegree_mul_le ..).trans (Nat.add_le_add (h.num ..) (h.den ..))))

theorem save {u v : k[X]} {x : k} {D E F : ℕ} (h : («X»-C x)^D ∣ u*v) (hu : u≠0)
    (hd : u.natDegree ≤ E) (hh : E+F≤D) : («X»-C x)^F ∣ v := by
  by_cases hv : v=0
  · rw [hv];exact dvd_zero _
  rw [← le_rootMultiplicity_iff (mul_ne_zero hu hv),rootMultiplicity_mul (mul_ne_zero hu hv)] at h
  rw [← le_rootMultiplicity_iff hv]
  have hh' := natDegree_le_of_dvd ((le_rootMultiplicity_iff hu).mp (le_refl (rootMultiplicity x u))) hu
  rw [natDegree_pow,natDegree_X_sub_C,mul_one] at hh'
  omega

end Cross
end
section
namespace Cross
variable {ξ : k}

private theorem spline {R : Type} [CommRing R] {w a b c d e f g h : R}
    (h₀ : w ∣ a*g-c*e) (h₁ : w ∣ b*h-d*f)
    (h₂ : w ∣ (a+2*(b-a))*(g+2*(h-g)) - (c+2*(d-c))*(e+2*(f-e))) :
    w ∣ 2*((a*d-b*c)*(c*h-d*g)) := by
  have hh := dvd_sub (dvd_add h₀ (dvd_mul_of_dvd_right h₁ 4)) h₂
  convert dvd_sub (dvd_sub (dvd_mul_of_dvd_right hh (c*d))
    (dvd_mul_of_dvd_right h₀ (2*d^2))) (dvd_mul_of_dvd_right h₁ (2*c^2)) using 1
  ring

theorem joint [CharP k 2130706433] (h : Firm Γ g S T I site value A B)
    (hc : Crossed ξ A B P Q) (hs : Small A B)
    (r : Bool) (y t : k) (hb : bend r (C y) t A B ≠ 0) :
    («X»-C ξ)^539900159 ∣ bend r (C y) t B Q := by
  have he (s : k) : («X»-C ξ)^542014751 ∣ spot r (C y) s t A * spot r (C y) s t Q -
      spot r (C y) s t B * spot r (C y) s t P := by
    cases r <;> apply hc.meet
  have h₂ := he 2
  rw [line _ _ 2 _ h.num.2,line _ _ 2 _ hc.span,line _ _ 2 _ h.den.2,
    line _ _ 2 _ hc.width,map_ofNat] at h₂
  have hp := spline (he 0) (he 1) h₂
  have hn : (2:k)≠0 := by
    have hne : ((2:ℕ):k) ≠ 0 := by rw [Ne,CharP.cast_eq_zero_iff k 2130706433];decide
    simpa using hne
  have ht := dvd_mul_of_dvd_right hp (C ((2:k)⁻¹))
  rw [←mul_assoc,← show C (2:k) = (2:k[X]) by rw [map_ofNat],←map_mul,inv_mul_cancel₀ hn,map_one,one_mul] at ht
  exact save ht hb (hs.bounded r y t) Dp

theorem turn [CharP k 2130706433] (h : Firm Γ g S T I site value A B)
    (hc : Crossed ξ A B P Q) (hs : Small A B)
    (r : Bool) (y t : k) (hb : bend r (C y) t A B ≠ 0) (s u : k) :
    («X»-C ξ)^539900159 ∣ spot r (C y) s t B * spot r (C y) u t Q -
      spot r (C y) u t B * spot r (C y) s t Q := by
  have hv := dvd_mul_of_dvd_right (joint h hc hs r y t hb) (C u-C s)
  unfold bend at hv
  rw [line _ _ s _ h.den.2,line _ _ u _ hc.span,line _ _ u _ h.den.2,line _ _ s _ hc.span]
  convert hv using 1
  ring
end Cross
end
section
namespace Cross
open Filter
variable [Infinite k] {ξ y s t : k}

theorem extend_line {z a b : k[X]} {F : k → k[X]} (hl : ∀ u, F u = a+C u*b)
    (hf : ∀ᶠ u in cofinite, z ∣ F u) (v : k) : z ∣ F v := by
  obtain ⟨u,hu⟩ := hf.exists
  have hne : ∀ᶠ w in cofinite, w ≠ u := by
    rw [eventually_cofinite]
    simpa using (Set.finite_singleton u)
  obtain ⟨w,hw,hn⟩ := (hf.and hne).exists
  rw [hl] at hu hw ⊢
  have hb : z ∣ b := by
    have h := dvd_sub hw hu
    rw [add_sub_add_left_eq_sub,←sub_mul,←map_sub] at h
    have hh := dvd_mul_of_dvd_right h (C (w-u)⁻¹)
    rwa [←mul_assoc,←map_mul,inv_mul_cancel₀ (sub_ne_zero.mpr hn),map_one,one_mul] at hh
  have ha := dvd_sub hu (dvd_mul_of_dvd_right hb (C u))
  rw [add_sub_cancel_right] at ha
  exact dvd_add ha (dvd_mul_of_dvd_right hb _)

theorem extend_spot {z a b : k[X]} (ha : Aster71.Plane.QuadTaylor.Euler.Simple.narrow A) (hb : Aster71.Plane.QuadTaylor.Euler.Simple.narrow B) (r : Bool)
    (hf : ∀ᶠ u : k in cofinite, z ∣ a*spot r (C y) u t A-b*spot r (C y) u t B)
    (v : k) : z ∣ a*spot r (C y) v t A-b*spot r (C y) v t B := by
  refine extend_line (a:=a*spot r (C y) 0 t A - b*spot r (C y) 0 t B)
    (b:=a*(spot r (C y) 1 t A-spot r (C y) 0 t A) -
      b*(spot r (C y) 1 t B-spot r (C y) 0 t B)) ?_ hf v
  intro u
  rw [line r _ u _ ha,line r _ u _ hb]
  ring

theorem extend_box {z a b : k[X]} (ha : Aster71.Plane.QuadTaylor.Euler.Simple.narrow A) (hb : Aster71.Plane.QuadTaylor.Euler.Simple.narrow B)
    (hf : ∀ᶠ u : k in cofinite, ∀ᶠ v : k in cofinite,
      z ∣ a*applyTo (C y) v u A-b*applyTo (C y) v u B)
    (s t : k) : z ∣ a*applyTo (C y) s t A-b*applyTo (C y) s t B := by
  apply extend_spot (a:=a) (b:=b) (t:=s) ha hb true _ t
  filter_upwards [hf] with u hu
  exact extend_spot (a:=a) (b:=b) (y:=y) (t:=u) ha hb false hu s

private theorem climb {a b c d e f z : k[X]} (h : z ∣ a*d-c*b) (h' : z ∣ c*f-e*d) :
    z ∣ c*(a*f-b*e) := by
  convert dvd_add (dvd_mul_of_dvd_right h e) (dvd_mul_of_dvd_right h' a) using 1
  ring

private theorem crosslink {a b c d p q z : k[X]} (h : z ∣ a*d-b*c) (h' : z ∣ p*d-c*q) :
    z ∣ c*(a*q-b*p) := by
  convert dvd_sub (dvd_mul_of_dvd_right h p) (dvd_mul_of_dvd_right h' a) using 1
  ring

structure Aligned (ξ y : k) (U V : k[X]) (A B P Q : Form k) : Prop where
  unit : V.eval ξ ≠ 0
  num : ∀ u v, («X»-C ξ)^537785567 ∣ U*applyTo (C y) u v P - V*applyTo (C y) u v A
  den : ∀ u v, («X»-C ξ)^537785567 ∣ U*applyTo (C y) u v Q - V*applyTo (C y) u v B

theorem Hub.align [CharP k 2130706433] (hh : Hub ξ y s t A B Q)
    (h : Firm Γ g S T I site value A B) (hc : Crossed ξ A B P Q) (hs : Small A B) :
    Aligned ξ y (applyTo (C y) s t B) (applyTo (C y) s t Q) A B P Q := by
  let U := applyTo (C y) s t B
  let V := applyTo (C y) s t Q
  have hg : ∀ᶠ u : k in cofinite, applyTo (C y) s u B ≠ 0 := by
    simpa only [eval_X,eval_C] using usually (P:=B) (C y) (C s) «X» t
      (by simpa only [eval_X,eval_C] using hh.good)
  have hl : ∀ᶠ u : k in cofinite, ∀ᶠ v : k in cofinite,
      ((«X»-C ξ)^537785567 ∣ U*applyTo (C y) v u P-V*applyTo (C y) v u A) ∧
      ((«X»-C ξ)^537785567 ∣ U*applyTo (C y) v u Q-V*applyTo (C y) v u B) := by
    filter_upwards [hg,hh.Xs] with u hu h₁
    have hv : ∀ᶠ v : k in cofinite, applyTo (C y) v u B ≠ 0 := by
      simpa only [eval_X,eval_C] using usually (P:=B) (C y) «X» (C u) s
        (by simpa only [eval_X,eval_C] using hu)
    filter_upwards [hv] with v hv'
    have h₂ := climb (turn h hc hs true y s hh.Y t u) (turn h hc hs false y u h₁ s v)
    have h₃ : («X»-C ξ)^538842863 ∣ U*applyTo (C y) v u Q-V*applyTo (C y) v u B :=
      save h₂ hu (hs.den y s u) Dp
    have h₄ := crosslink h₃ ((pow_dvd_pow («X»-C ξ) (by decide : 538842863 ≤ 542014751)).trans
      (hc.meet (C y) v u))
    exact ⟨save h₄ hv' (hs.den y v u) Dp,
      (pow_dvd_pow _ (by decide : 537785567 ≤ 538842863)).trans h₃⟩
  exact ⟨hh.raw,extend_box hc.width h.num.2 (hl.mono fun _ hu => hu.mono fun _ hv => hv.1),
    extend_box hc.span h.den.2 (hl.mono fun _ hu => hu.mono fun _ hv => hv.2)⟩

theorem align [CharP k 2130706433] (h : Firm Γ g S T I site value A B)
    (hc : Crossed ξ A B P Q) (hs : Small A B) :
    ∀ᶠ y : k in cofinite, ∃ U V, Aligned ξ y U V A B P Q := by
  filter_upwards [hub h hc] with y hy
  obtain ⟨s,t,hh⟩ := hy
  exact ⟨_,_,hh.align h hc hs⟩
end Cross
end
end
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow.Meet.Deep
set_option backward.isDefEq.respectTransparency false
open Polynomial
variable {k : Type} [Field k] {P Q R S : k[X]} {F H : Form k} {ξ : k}
set_option maxHeartbeats 750000
set_option maxRecDepth 7500
def Meets (ξ : k) (a b c d : k[X]) (H : Form k) : Prop :=
  ∀ «Y» : k[X], («X»-C ξ)^2130706433 ∣ polar a b c d H «Y»

private theorem affine_eval (h : First.Sized 170 1 1 H) (z w : k) («Y» : k[X]) :
    First.sample z w «Y» H = polar 1 (C z) 1 (C w) H «Y» := by
  unfold polar
  rw [H.as_sum]
  simp only [map_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  have h₁ := (MvPolynomial.monomial_le_degreeOf 2 he).trans h.2.1
  have h₂ := (MvPolynomial.monomial_le_degreeOf 3 he).trans h.2.2
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h₁ with h₁|h₁ <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h₂ with h₂|h₂ <;>
    simp [First.sample,MvPolynomial.eval₂Hom_monomial,Finsupp.prod_pow,Fin.prod_univ_four,h₁,h₂] <;>
    ring

private theorem polar_scale (a b c d : k[X]) (H : Form k) («Y» : k[X]) :
    a*c*polar 1 b 1 d H «Y» = polar a (a*b) c (c*d) H «Y» := by
  unfold polar
  ring

theorem tested (h : First.Sized 170 1 1 H)
    (hfi : BilinearFull ξ P Q R S F H)
    {z w : k} (hz : P.eval z≠0) (hw : R.eval w≠0) («Y» : k[X]) :
    («X»-C ξ)^2130706433 ∣ First.sample z w «Y» F -
      polar (C (P.eval z)) (C (Q.eval z)) (C (R.eval w)) (C (S.eval w)) H «Y» := by
  have hx := hfi z w «Y» hz hw
  rw [affine_eval h,map_mul,polar_scale,←map_mul,←map_mul,
    mul_div_cancel₀ _ hz,mul_div_cancel₀ _ hw] at hx
  exact hx

theorem transfer {s t p q : k} {a b c d : k[X]}
    (h₁ : Spots P Q s t) (h₂ : Spots R S p q)
    (h : First.Sized 170 1 1 H) (hfi : BilinearFull ξ P Q R S F H)
    (he : Square s t p q a b c d F) :
    Meets ξ (resp P s t a b) (resp Q s t a b) (resp R p q c d) (resp S p q c d) H := by
  intro «Y»
  have ha := dvd_mul_of_dvd_right (tested h hfi h₁.right h₂.right «Y») (a*c)
  have hb := dvd_mul_of_dvd_right (tested h hfi h₁.left h₂.left «Y») (b*d)
  have hc := dvd_mul_of_dvd_right (tested h hfi h₁.left h₂.right «Y») (b*c)
  have hd := dvd_mul_of_dvd_right (tested h hfi h₁.right h₂.left «Y») (a*d)
  have hw := dvd_sub (dvd_add hc hd) (dvd_add ha hb)
  unfold resp
  rw [polar_mix]
  convert hw using 1
  linear_combination he «Y»


def Transverse (ξ : k) (a b c d e f g h : k[X]) (H : Form k) : Prop :=
  ∀ y : k, («X»-C ξ)^2130706433 ∣ polar e f c d H (C y) + polar a b g h H (C y)


end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow.Meet.Deep
end
set_option linter.all false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
noncomputable section
namespace Aster71.Plane.Cramer.Flux
open Polynomial Filter
open scoped Classical
section
variable {K : Type} [Field K] {P Q D : K[X][X]} {W : K[X]} {q : ℕ}
def Wedge (P Q : K[X][X]) (W : K[X]) : Prop :=
  ∀ i j, W ∣ P.coeff i * Q.coeff j - Q.coeff i * P.coeff j

private theorem wedge_span (h : Wedge P Q W)
    (u : K[X]) (hu : u ∈ P.primPart.contentIdeal) :
    ∃ v : K[X], C W ∣ C u * (C P.content * Q) + P.primPart * C v := by
  rw [contentIdeal_def] at hu
  induction hu using Submodule.span_induction with
  | mem a ha =>
    rw [Finset.mem_coe,mem_coeffs_iff] at ha
    obtain ⟨i,_,rfl⟩ := ha
    refine ⟨-(Q.coeff i * P.content), (C_dvd_iff_dvd_coeff _ _).mpr ?_⟩
    intro j
    rw [coeff_add,coeff_C_mul,coeff_C_mul,coeff_mul_C]
    have hc (i : ℕ) : P.coeff i = P.content * P.primPart.coeff i := by
      conv_lhs => rw [P.eq_C_content_mul_primPart,coeff_C_mul]
    convert h i j using 1
    rw [hc i,hc j]
    ring
  | zero => exact ⟨0, by simp⟩
  | add a b _ _ h₁ h₂ =>
    obtain ⟨v,hv⟩ := h₁
    obtain ⟨w,hw⟩ := h₂
    exact ⟨v+w,by rw [map_add,map_add,add_mul,mul_add,add_add_add_comm]; exact dvd_add hv hw⟩
  | smul c a _ h₁ =>
    obtain ⟨v,hv⟩ := h₁
    refine ⟨c*v,?_⟩
    rw [smul_eq_mul,map_mul,map_mul,mul_assoc,mul_left_comm _ (C c),← mul_add]
    exact dvd_mul_of_dvd_right hv _

theorem Wedge.result (h : Wedge P Q W) (hd : P.natDegree ≤ q) :
    W^q ∣ resultant P Q q q := by
  have hu : (1 : K[X]) ∈ P.primPart.contentIdeal := by
    rw [(isPrimitive_iff_contentIdeal_eq_top _).mp P.isPrimitive_primPart]
    trivial
  obtain ⟨v,hv⟩ := wedge_span h 1 hu
  rw [map_one,one_mul] at hv
  obtain ⟨U,hU⟩ := hv
  rw [P.eq_C_content_mul_primPart,resultant_C_mul_left,← resultant_C_mul_right,
    ← resultant_add_mul_right _ _ (C v) q q (by simp) (by rwa [natDegree_primPart]),
    hU,resultant_C_mul_right]
  exact dvd_mul_right _ _

theorem Wedge.strip (h : Wedge (D*P) (D*Q) W) (hD : D.IsPrimitive) (hw : W ≠ 0) :
    Wedge P Q W := by
  have hd := (Tensor.prim_relConst hD hw).symm
  have hi (i : ℕ) : C W ∣ C ((D*P).coeff i) * Q - C ((D*Q).coeff i) * P := by
    apply hd.dvd_of_dvd_mul_left
    rw [mul_sub,mul_left_comm D,mul_left_comm D, C_dvd_iff_dvd_coeff]
    intro j
    rw [coeff_sub,coeff_C_mul,coeff_C_mul]
    exact h i j
  intro i j
  have hh : C W ∣ C (Q.coeff j) * P - C (P.coeff j) * Q := by
    apply hd.dvd_of_dvd_mul_left
    rw [mul_sub,mul_left_comm D,mul_left_comm D, C_dvd_iff_dvd_coeff]
    intro l
    rw [coeff_sub,coeff_C_mul,coeff_C_mul,mul_comm (Q.coeff j),mul_comm (P.coeff j)]
    have h' := (C_dvd_iff_dvd_coeff _ _).mp (hi l) j
    rwa [coeff_sub,coeff_C_mul,coeff_C_mul] at h'
  have h' := (C_dvd_iff_dvd_coeff _ _).mp hh i
  rwa [coeff_sub,coeff_C_mul,coeff_C_mul,mul_comm (Q.coeff j),mul_comm (P.coeff j)] at h'
end
section
variable {K : Type} [Field K] {P Q H D : K[X][X]} {u v : K[X]} {V : ℕ → ℕ → K[X]}
def Pins (P Q : K[X][X]) (V : ℕ → ℕ → K[X]) (u : K[X]) : Prop :=
  ∀ i j, P.coeff i * Q.coeff j - Q.coeff i * P.coeff j = V i j * u

theorem Pins.transfer (h : Pins P Q V u) (hu : u ≠ 0) (hp : P ≠ 0)
    (g : Pins P D V v) (hf : H.IsPrimitive) (h₁ : H ∣ P) (h₂ : H ∣ Q) :
    H ∣ D := by
  let i := P.natDegree
  have hi : P.coeff i ≠ 0 := leadingCoeff_ne_zero.mpr hp
  apply (Tensor.prim_relConst hf (mul_ne_zero hu hi)).dvd_of_dvd_mul_left
  have hs : C (u * P.coeff i) * D =
      C (u * D.coeff i - v * Q.coeff i) * P + C (v * P.coeff i) * Q := by
    apply Polynomial.ext
    intro j
    rw [coeff_C_mul,coeff_add,coeff_C_mul,coeff_C_mul]
    apply sub_eq_zero.mp
    calc
      _ = u * (P.coeff i * D.coeff j - D.coeff i * P.coeff j) -
          v * (P.coeff i * Q.coeff j - Q.coeff i * P.coeff j) := by ring
      _ = 0 := by rw [g i j,h i j];ring
  rw [hs]
  exact dvd_add (dvd_mul_of_dvd_right h₁ _) (dvd_mul_of_dvd_right h₂ _)

theorem primitive_map (hf : H.IsPrimitive) {L : Type} [Field L] (σ : K →+* L) :
    (H.map (mapRingHom σ)).IsPrimitive := by
  rw [isPrimitive_iff_contentIdeal_eq_top,
    contentIdeal_map_eq_map_contentIdeal,(isPrimitive_iff_contentIdeal_eq_top _).mp hf,Ideal.map_top]

theorem split_common (hp : P ≠ 0) :
    ∃ (H A D : K[X][X]) (c : K[X]), H.IsPrimitive ∧ H ∣ P ∧ H ∣ Q ∧ c ≠ 0 ∧
      P*A + Q*D = C c * H := by
  obtain ⟨a,b,g,h,h₁,h₂⟩ := UniqueFactorizationMonoid.exists_reduced_factors P hp Q
  have hg : g≠0 := left_ne_zero_of_mul (h₁ ▸ hp)
  have ha : a≠0 := right_ne_zero_of_mul (h₁ ▸ hp)
  obtain ⟨r,s,t,ht,he⟩ : ∃ (r s : K[X][X]) (t : K[X]), t ≠ 0 ∧ a*r + b*s = C t := by
    by_cases hz : a.natDegree = 0
    · refine ⟨1,0,a.coeff 0,?_,?_⟩
      · intro he
        exact ha ((eq_C_of_natDegree_eq_zero hz).trans (by rw [he,map_zero]))
      · simpa using eq_C_of_natDegree_eq_zero hz
    obtain ⟨r,s,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant a b le_rfl le_rfl (.inl hz)
    exact ⟨r,s,_,Koala29.Contact.resultant_ne_of_relPrime ha h le_rfl,he⟩
  rw [←h₁,←h₂]
  refine ⟨g.primPart,r,s,t*g.content,g.isPrimitive_primPart,
    g.primPart_dvd.trans (dvd_mul_right _ _),g.primPart_dvd.trans (dvd_mul_right _ _),
    mul_ne_zero ht (mt content_eq_zero_iff.mp hg),?_⟩
  rw [mul_assoc,mul_assoc,←mul_add,he,map_mul,mul_assoc,←g.eq_C_content_mul_primPart,mul_comm]
end
section
variable {K : Type} [Field K] {P Q H D D' : K[X][X]} {u v v' : K[X]} {V : ℕ → ℕ → K[X]}
theorem Pins.left_ne (h : Pins P Q V u) (hu : u≠0) (hv : ∃i j, V i j ≠ 0) : P ≠ 0 := by
  intro h'
  obtain ⟨i,j,hv⟩ := hv
  exact mul_ne_zero hv hu (by rw [←h i j,h'];simp)

theorem Pins.flip (h : Pins P Q V u) : Pins Q P V (-u) := by
  intro i j
  rw [mul_neg,←h i j,neg_sub]

theorem Pins.clean (h : Pins (H*D) (H*D') V u) (hu : u ≠ 0) (hv : ∃i j,V i j≠0)
    (h₁ : Pins (H*D) P V v) (h₂ : Pins (H*D) Q V v') (hf : H.IsPrimitive)
    {A B : K[X][X]} {c : K[X]} (hc : c ≠ 0) (he : P*A + Q*B = C c * H)
    (hd : D'.natDegree = D.natDegree) :
    D.natDegree ≠ 0 ∧ resultant D D' D.natDegree D.natDegree ≠ 0 := by
  have hP := h.left_ne hu hv
  have hQ := h.flip.left_ne (neg_ne_zero.mpr hu) hv
  have hD := right_ne_zero_of_mul hP
  have hD' := right_ne_zero_of_mul hQ
  constructor
  · intro hz
    obtain ⟨i,j,hv⟩ := hv
    have he₁ := eq_C_of_natDegree_eq_zero hz
    have he₂ := eq_C_of_natDegree_eq_zero (hd.trans hz)
    apply mul_ne_zero hv hu
    rw [← h i j,he₁,he₂]
    simp only [coeff_mul_C]
    ring
  have hr : IsRelPrime D.primPart D'.primPart := by
    intro U hU hU'
    have hp := isPrimitive_of_dvd D.isPrimitive_primPart hU
    have hl : H * U ∣ H * D := mul_dvd_mul_left H (hU.trans D.primPart_dvd)
    have hm : H * U ∣ H * D' := mul_dvd_mul_left H (hU'.trans D'.primPart_dvd)
    have ht : H * U ∣ H * C c := by
      rw [mul_comm H (C c),←he]
      exact dvd_add (dvd_mul_of_dvd_left (h.transfer hu hP h₁ (hf.mul hp) hl hm) _)
        (dvd_mul_of_dvd_left (h.transfer hu hP h₂ (hf.mul hp) hl hm) _)
    exact (Tensor.prim_relConst hp hc) (dvd_refl U)
      ((mul_dvd_mul_iff_left hf.ne_zero).mp ht)
  have hne := Koala29.Contact.resultant_ne_of_relPrime D.primPart_ne_zero hr
    (show D'.primPart.natDegree ≤ D.natDegree by rw [natDegree_primPart,hd])
  rw [natDegree_primPart] at hne
  nth_rw 1 [D.eq_C_content_mul_primPart]
  rw [D'.eq_C_content_mul_primPart,resultant_C_mul_left,resultant_C_mul_right]
  exact mul_ne_zero (pow_ne_zero _ (mt content_eq_zero_iff.mp hD))
    (mul_ne_zero (pow_ne_zero _ (mt content_eq_zero_iff.mp hD')) hne)
end
section
open MvPolynomial (degreeOf)
variable {k : Type} [Field k] {F : Form4 k}
local notation "mc" => MvPolynomial.C
local notation "mx" => MvPolynomial.X
theorem tile_as (F : Form4 k) (a b c d : R k) :
    tile F a b c d =
      C ((a-b)*(c-d))*liftPlane (plane 0 0 F)
      + C (b*(c-d))*liftPlane (plane 1 0 F)
      + C ((a-b)*d)*liftPlane (plane 0 1 F)
      + C (b*d)*liftPlane (plane 1 1 F) := by
  simp only [tile,liftPlane,Polynomial.map_sub,Polynomial.map_add,map_mul,map_sub]
  ring

theorem tile_full (h : degreeOf 2 F ≤ 1 ∧ degreeOf 3 F ≤ 1) :
    polar k F = tile F 1 (atom k 0) 1 (atom k 1) := by
  rw [tile_as,F.as_sum]
  let g := (mapRingHom (Aster71.Plane.Cramer.incl k))
  simp only [liftPlane,map_sum,Polynomial.map_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  have h₁ := (MvPolynomial.monomial_le_degreeOf 2 he).trans h.1
  have h₂ := (MvPolynomial.monomial_le_degreeOf 3 he).trans h.2
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h₁ with h₁|h₁ <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h₂ with h₂|h₂ <;>
    simp [polar,plane,atom,MvPolynomial.eval₂Hom_monomial,Finsupp.prod_pow,Fin.prod_univ_four,h₁,h₂] <;>
    ring

theorem tile_natural (σ : R k →+* L k)
    (hc : ∀x : k, σ (C (Aster71.Plane.Cramer.incl k x)) = stay (R k) (C (Aster71.Plane.Cramer.incl k x)))
    (hz : σ «X» = stay (R k) «X») (P : k[X][X]) :
    (liftPlane P).map σ = (liftPlane P).map (stay (R k)) := by
  have he : σ.comp (mapRingHom (Aster71.Plane.Cramer.incl k)) =
      (stay (R k)).comp (mapRingHom (Aster71.Plane.Cramer.incl k)) := by
    apply Polynomial.ringHom_ext
    · intro x
      change σ ((C x).map (Aster71.Plane.Cramer.incl k)) = stay (R k) ((C x).map (Aster71.Plane.Cramer.incl k))
      rw [map_C]
      exact hc x
    change σ («X».map (Aster71.Plane.Cramer.incl k)) = stay (R k) («X».map (Aster71.Plane.Cramer.incl k))
    rw [map_X,hz]
  rw [liftPlane,Polynomial.map_map,Polynomial.map_map,he]
end
section
local notation "mc" => MvPolynomial.C
local notation "mx" => MvPolynomial.X
variable {k : Type} [Field k]
def tag (k : Type) [Field k] (i : Fin 2) : Frozen k := algebraMap (Salt k) (Frozen k) (mx i)

def vector {K : Type} [Field K] (s t : K) : Fin 4 → K := ![1,s,t,s*t]

def here (k : Type) [Field k] : Fin 4 → Frozen k := vector (tag k 0) (tag k 1)

def there (a b : k) : Fin 4 → Frozen k :=
  vector (tag k 0 + Aster71.Plane.Cramer.incl k a) (tag k 1 + Aster71.Plane.Cramer.incl k b)

theorem relocate (a b : k) :
    ∃ σ : Frozen k →+* Frozen k, (∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) ∧
      ∀ i, σ (here k i) = there a b i := by
  let move : Salt k →+* Salt k := MvPolynomial.eval₂Hom mc ![mx 0+mc a,mx 1+mc b]
  let undo' : Salt k →+* Salt k := MvPolynomial.eval₂Hom mc ![mx 0+mc (-a),mx 1+mc (-b)]
  have h : undo'.comp move = RingHom.id _ := by
    refine MvPolynomial.ringHom_ext (fun x => ?_) (fun i => ?_)
    · simp [move,undo']
    · fin_cases i <;> simp [move,undo']
  have hi : Function.Injective move := Function.LeftInverse.injective
    (show Function.LeftInverse undo' move from fun f => DFunLike.congr_fun h f)
  let φ := algebraMap (Salt k) (Frozen k)
  have hi' : Function.Injective (φ.comp move) :=
    (IsFractionRing.injective (Salt k) (Frozen k)).comp hi
  let σ : Frozen k →+* Frozen k := IsFractionRing.lift hi'
  have hm (f : Salt k) : σ (φ f)=φ (move f) := IsFractionRing.lift_algebraMap hi' f
  have hx (x : k) : σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x := by
    change σ (φ (mc x)) = φ (mc x)
    rw [hm];simp [move]
  have h₀ : σ (tag k 0) = tag k 0 + Aster71.Plane.Cramer.incl k a := by
    change σ (φ (mx 0)) = _
    rw [hm];simp [move,tag,φ,incl]
  have h₁ : σ (tag k 1) = tag k 1 + Aster71.Plane.Cramer.incl k b := by
    change σ (φ (mx 1)) = _
    rw [hm];simp [move,tag,φ,incl]
  refine ⟨σ,hx,?_⟩
  intro i
  fin_cases i <;> simp [here,there,vector,h₀,h₁]

theorem here_independent (u : Fin 4 → k) (h : ∑ r, here k r * Aster71.Plane.Cramer.incl k (u r) = 0) :
    ∀ i, u i = 0 := by
  let φ := algebraMap (Salt k) (Frozen k)
  let f : Salt k := mc (u 0) + mx 0 * mc (u 1) + mx 1 * mc (u 2) +
    mx 0 * mx 1 * mc (u 3)
  have hz : f = 0 := by
    apply IsFractionRing.injective (Salt k) (Frozen k)
    simpa [f,here,vector,tag,incl,Fin.sum_univ_four] using h
  have he (a b : k) : u 0 + a * u 1 + b * u 2 + a * b * u 3 = 0 := by
    simpa [f] using congrArg (MvPolynomial.eval ![a,b]) hz
  intro i
  fin_cases i
  · simpa using he 0 0
  · change u 1=0
    linear_combination he 1 0 - he 0 0
  · change u 2=0
    linear_combination he 0 1 - he 0 0
  · change u 3=0
    linear_combination he 1 1 - he 1 0 - he 0 1 + he 0 0

theorem here_expand (B : Form4 k)
    (hb : MvPolynomial.degreeOf 2 B ≤ 1 ∧ MvPolynomial.degreeOf 3 B ≤ 1) (i : ℕ) :
    (polar k B).coeff i = ∑ r, C (here k r) * (panel B i r).map (Aster71.Plane.Cramer.incl k) := by
  rw [tile_full hb]
  simp only [tile,coeff_add,coeff_C_mul]
  simp [here,vector,tag,panel,tile,liftPlane,Fin.sum_univ_four,atom,coeff_C_mul]
end
section
variable {k : Type} [Field k]
section
private theorem gen (A B t : Frozen k) (h : A ≠ 0 ∨ B ≠ 0) :
    ∀ᶠ x : k in cofinite, A + (t+Aster71.Plane.Cramer.incl k x)*B ≠ 0 := by
  by_cases hb : B=0
  · have ha := h.resolve_right (not_not.mpr hb)
    simp [hb,ha]
  by_cases he : ∃ x : k, A + (t+Aster71.Plane.Cramer.incl k x)*B = 0
  · obtain ⟨x,hx⟩ := he
    filter_upwards [eventually_cofinite_ne x] with y hy
    intro h'
    exact hy ((Aster71.Plane.Cramer.incl k).injective (add_left_cancel (mul_right_cancel₀ hb
      (add_left_cancel (h'.trans hx.symm)))))
  exact Eventually.of_forall (not_exists.mp he)

def project (M : Fin 4 → Fin 4 → k) (a b : k) : Frozen k :=
  ∑ s, (there a b s) * ∑ r, here k r * Aster71.Plane.Cramer.incl k (M r s)

theorem project_nonzero (M : Fin 4 → Fin 4 → k) (h : ∃ i j, M i j ≠ 0) :
    ∀ᶠ a : k in cofinite, ∀ᶠ b : k in cofinite, project M a b ≠ 0 := by
  let u := fun s => ∑ r, here k r * Aster71.Plane.Cramer.incl k (M r s)
  have h' : u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 2 ≠ 0 ∨ u 3 ≠ 0 := by
    by_contra! hh
    obtain ⟨i,j,hij⟩ := h
    apply hij
    apply here_independent (fun r => M r j)
    change u j=0
    fin_cases j
    · exact hh.1
    · exact hh.2.1
    · exact hh.2.2.1
    · exact hh.2.2.2
  let g (s t : Fin 4) (a : k) := u s + (tag k 0+Aster71.Plane.Cramer.incl k a) * u t
  have hg : ∀ᶠ a : k in cofinite, g 0 1 a ≠ 0 ∨ g 2 3 a ≠ 0 := by
    rcases or_assoc.mpr h' with he|he
    · exact (gen _ _ _ he).mono (fun _ hp => .inl hp)
    · exact (gen _ _ _ he).mono (fun _ hp => .inr hp)
  filter_upwards [hg] with a ha
  filter_upwards [gen _ _ (tag k 1) ha] with b hb
  intro hh
  apply hb
  unfold project at hh
  change ∑ s, there a b s * u s = 0 at hh
  simp [there,vector,Fin.sum_univ_four] at hh
  unfold g
  linear_combination hh
end
section
open Finset
section
def shot (T : Fin 4 → Fin 4 → k[X]) (a b : k) : R k :=
  ∑ s, C (there a b s) * ∑ r, C (here k r) * (T r s).map (Aster71.Plane.Cramer.incl k)

theorem shot_coeff (T : Fin 4 → Fin 4 → k[X]) (a b : k) (i : ℕ) :
    (shot T a b).coeff i = project (fun r s => (T r s).coeff i) a b := by
  simp only [shot,project,finsetSum_coeff,coeff_C_mul,coeff_map]

theorem shot_eval (T : Fin 4 → Fin 4 → k[X]) (a b x : k) :
    (shot T a b).eval (Aster71.Plane.Cramer.incl k x) = project (fun r s => (T r s).eval x) a b := by
  simp only [shot,project,eval_finsetSum,eval_mul,eval_C,eval_map_apply]

theorem shot_mul (T U : Fin 4 → Fin 4 → k[X]) (a b : k) (u : k[X]) (h : ∀r s,T r s=u*U r s) :
    shot T a b = u.map (Aster71.Plane.Cramer.incl k) * shot U a b := by
  rw [shot,shot,mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [mul_left_comm]
  apply congrArg (C (there a b s) * ·)
  rw [mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [h,Polynomial.map_mul,mul_left_comm]

theorem Plucker.aim [Infinite k] {B : Form4 k} {T : Fin 4 → Fin 4 → k[X]} {w : ℕ}
    (h : Plucker B T w) (I : Finset k) :
    ∃ a b : k, shot T a b ≠ 0 ∧ w ≤ (shot T a b).natDegree ∧
      ∀ x ∈ I, (shot T a b).eval (Aster71.Plane.Cramer.incl k x) ≠ 0 := by
  have hl : ∃r s, (T r s).coeff w ≠ 0 := by
    obtain ⟨r,s,hr,hs⟩ := h.peak
    exact ⟨r,s,by rw [←hs,←leadingCoeff];exact leadingCoeff_ne_zero.mpr hr⟩
  have he (x : k) : ∃ r s, (T r s).eval x ≠ 0 := by
    by_contra! hh
    apply not_isUnit_X_sub_C x
    exact h.primitive _ fun r s => dvd_iff_isRoot.mpr (hh r s)
  have ha := project_nonzero (fun r s => (T r s).coeff w) hl
  have hb : ∀ᶠ a : k in cofinite, ∀ x ∈ I, ∀ᶠ b : k in cofinite,
      project (fun r s => (T r s).eval x) a b ≠ 0 := by
    apply (eventually_all_finite I.finite_toSet).mpr
    exact fun x _ => project_nonzero _ (he x)
  obtain ⟨a,ha,hb⟩ := (ha.and hb).exists
  have hc : ∀ᶠ b : k in cofinite, ∀ x ∈ I,
      project (fun r s => (T r s).eval x) a b ≠ 0 :=
    (eventually_all_finite I.finite_toSet).mpr hb
  obtain ⟨b,hb,hc⟩ := (ha.and hc).exists
  rw [←shot_coeff] at hb
  exact ⟨a,b,fun e => hb (by simp [e]),le_natDegree_of_ne_zero hb,fun x hx => by
    rw [shot_eval];exact hc x hx⟩
end
section
private theorem shot_cross (B : Form4 k)
    (hb : MvPolynomial.degreeOf 2 B ≤ 1 ∧ MvPolynomial.degreeOf 3 B ≤ 1)
    (a b : k) (σ : Frozen k →+* Frozen k) (hs : ∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x)
    (hv : ∀i, σ (here k i)=there a b i) (i j : ℕ) :
    (polar k B).coeff i * ((polar k B).map (mapRingHom σ)).coeff j -
    ((polar k B).map (mapRingHom σ)).coeff i * (polar k B).coeff j =
      shot (blade B i j) a b := by
  have he : σ.comp (Aster71.Plane.Cramer.incl k) = Aster71.Plane.Cramer.incl k := RingHom.ext hs
  have hf (l : ℕ) : ((polar k B).map (mapRingHom σ)).coeff l =
      ∑ s, C (there a b s) * (panel B l s).map (Aster71.Plane.Cramer.incl k) := by
    rw [coeff_map,here_expand B hb]
    change (∑ r, C (here k r) * (panel B l r).map (Aster71.Plane.Cramer.incl k)).map σ = _
    simp only [Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,
      Polynomial.map_map,he,hv]
  rw [hf i,hf j,here_expand B hb i,here_expand B hb j,mul_comm (∑ r, C (here k r) * _),
    sum_mul,sum_mul,←sum_sub_distrib,shot]
  refine sum_congr rfl fun s _ => ?_
  rw [mul_sum,mul_sum,←sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  simp only [blade,Polynomial.map_sub,Polynomial.map_mul]
  ring

theorem Plucker.pair [Infinite k] {B : Form4 k} {T : Fin 4 → Fin 4 → k[X]} {w : ℕ}
    (h : Plucker B T w) (I : Finset k)
    (hb : MvPolynomial.degreeOf 2 B ≤ 1 ∧ MvPolynomial.degreeOf 3 B ≤ 1) :
    ∃ (W : R k) (σ : Frozen k →+* Frozen k),
      (∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) ∧ W ≠ 0 ∧ w ≤ W.natDegree ∧
      (∀x ∈ I,W.eval (Aster71.Plane.Cramer.incl k x) ≠ 0) ∧
      Wedge (polar k B) ((polar k B).map (mapRingHom σ)) W ∧
      ∃i j, (polar k B).coeff i * ((polar k B).map (mapRingHom σ)).coeff j -
        ((polar k B).map (mapRingHom σ)).coeff i * (polar k B).coeff j ≠ 0 := by
  obtain ⟨a,b,hw,hd,hn⟩ := h.aim I
  obtain ⟨σ,hs,hv⟩ := relocate a b
  refine ⟨shot T a b,σ,hs,hw,hd,hn,?_,?_⟩
  · intro i j
    obtain ⟨u,hu⟩ := h.multiple i j
    rw [shot_cross B hb a b σ hs hv,shot_mul _ T _ _ u hu]
    exact dvd_mul_left _ _
  · obtain ⟨i,j,u,hn',hu⟩ := h.source
    refine ⟨i,j,?_⟩
    rw [shot_cross B hb a b σ hs hv,shot_mul _ T _ _ u hu]
    exact mul_ne_zero (Polynomial.map_ne_zero hn') hw
end
end
end
end Aster71.Plane.Cramer.Flux
end
