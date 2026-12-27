-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceNorth052
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzCaps -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
def strip (B w S : ℕ) : Submodule L Panel :=
  restrictSupport L {d | d 0+d 1 ≤ B ∧ d 1 ≤ w ∧ d 3 < S}
def box (B w S h : ℕ) : Submodule L Panel :=
  restrictSupport L (Set.range (Slot.jet : Global B w S h → Exp))
def globalBasis (B w S h : ℕ) : Basis (Global B w S h) L (box B w S h) :=
  (basisRestrictSupport L (Set.range (Slot.jet : Global B w S h → Exp))).reindex
    (Equiv.ofInjective _ Slot.jet_inj).symm
instance (B w S h : ℕ) : Module.Finite L (box B w S h) := .of_basis (globalBasis B w S h)
theorem box_rank (B w S h : ℕ) : finrank L (box B w S h) = S*layers B w h :=
  (finrank_eq_card_basis (globalBasis B w S h)).trans (Slot.global_card ..)
variable {B w S h : ℕ} {P Q : Panel} {d : Exp}
theorem mem_strip :
    P ∈ strip B w S ↔ ∀ d ∈ P.support, d 0+d 1 ≤ B ∧ d 1 ≤ w ∧ d 3 < S := by
  rw [strip,mem_restrictSupport_iff]
  rfl
theorem mem_box :
    P ∈ box B w S h ↔ ∀ d ∈ P.support, d 0+d 1 ≤ B ∧ d 1 ≤ w ∧ d 3 < S ∧ grade d < h := by
  rw [box,mem_restrictSupport_iff]
  exact ⟨fun hp d hd => Slot.mem_global.mp (hp hd),fun hp d hd => Slot.mem_global.mpr (hp d hd)⟩
theorem box_strip : box B w S h ≤ strip B w S := by
  intro P hp
  exact mem_strip.mpr fun d hd =>
    let ⟨hu,hv,hz,_⟩ := mem_box.mp hp d hd
    ⟨hu,hv,hz⟩
theorem strip_of (hu : jdeg P ≤ B) (hv : degreeOf 1 P ≤ w) (hz : degreeOf 3 P < S) :
    P ∈ strip B w S :=
  mem_strip.mpr fun d hd => ⟨jdeg_le.mp hu d hd,degreeOf_le_iff.mp hv d hd,
    (le_degreeOf_of_mem_support 3 hd).trans_lt hz⟩
theorem box_of (hu : jdeg P ≤ B) (hv : degreeOf 1 P ≤ w) (hz : degreeOf 3 P < S)
    (hx : ht P < h) : P ∈ box B w S h :=
  mem_box.mpr fun d hd => ⟨jdeg_le.mp hu d hd,degreeOf_le_iff.mp hv d hd,
    (le_degreeOf_of_mem_support 3 hd).trans_lt hz,(height_index hd).trans_lt hx⟩
theorem strip_caps (hp : P ∈ strip B w S) (hn : P ≠ 0) :
    jdeg P ≤ B ∧ degreeOf 1 P ≤ w ∧ degreeOf 3 P < S := by
  obtain ⟨d,hd⟩ := support_nonempty.mpr hn
  have hs := (mem_strip.mp hp d hd).2.2
  exact ⟨jdeg_le.mpr (fun e he => (mem_strip.mp hp e he).1),
    degreeOf_le_iff.mpr (fun e he => (mem_strip.mp hp e he).2.1),
    (degreeOf_lt_iff (Nat.zero_lt_of_lt hs)).mpr (fun e he => (mem_strip.mp hp e he).2.2)⟩
theorem box_caps (hp : P ∈ box B w S h) (hn : P ≠ 0) :
    jdeg P ≤ B ∧ degreeOf 1 P ≤ w ∧ degreeOf 3 P < S ∧ ht P < h := by
  obtain ⟨hu,hv,hz⟩ := strip_caps (box_strip hp) hn
  refine ⟨hu,hv,hz,?_⟩
  obtain ⟨d,hd⟩ := support_nonempty.mpr hn
  have hh := (mem_box.mp hp d hd).2.2.2
  have he : ht P ≤ h - 1 :=
    ht_le.mpr fun e he => (Nat.le_sub_one_of_lt (mem_box.mp hp e he).2.2.2)
  omega
theorem Frame.move_strip (A : Frame) (hp : P ∈ strip B w S) : A.move P ∈ strip B w (S+B) := by
  by_cases hn : P = 0
  · rw [hn,map_zero]; exact Submodule.zero_mem _
  obtain ⟨hu,hv,hz⟩ := strip_caps hp hn
  exact strip_of ((A.move_jdeg P).trans hu) ((A.move_slope P).trans hv)
    ((A.move_seed P).trans_lt (Nat.add_lt_add_of_lt_of_le hz hu))
theorem box_factor (hp : P*Q ∈ box B w S h) (hn : P ≠ 0) :
    Q ∈ box (B-jdeg P) (w-degreeOf 1 P) (S-degreeOf 3 P) (h-ht P) := by
  by_cases hm : Q = 0
  · rw [hm]; exact Submodule.zero_mem _
  obtain ⟨hu,hv,hz,hx⟩ := box_caps hp (mul_ne_zero hn hm)
  have hj : jdeg (P*Q) = jdeg P + jdeg Q := weightedTotalDegree_mul _ P Q hn hm
  have ht' : ht (P*Q) = ht P + ht Q := weightedTotalDegree_mul _ P Q hn hm
  rw [degreeOf_mul_eq hn hm] at hv hz
  rw [hj] at hu
  rw [ht'] at hx
  exact box_of (by omega) (by omega) (by omega) (by omega)
theorem box_multiples {W : Submodule L Panel} (hw : W ≤ box B w S h)
    (hn : P ≠ 0) (hd : ∀ Q ∈ W, P ∣ Q) :
    finrank L W ≤ (S-degreeOf 3 P)*layers (B-jdeg P) (w-degreeOf 1 P) (h-ht P) := by
  rw [← box_rank]
  refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_map_le (LinearMap.mulLeft L P) _)
  intro Q hQ
  obtain ⟨R,rfl⟩ := hd Q hQ
  exact ⟨R,box_factor (hw hQ) hn,rfl⟩
end Pressure
end Quartz71
end
end

/- QuartzWave -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
def origin (l r j a k : ℕ) : Panel :=
  xVar^a * zVar^k * (xVar*vVar-uVar)^j * uVar^(l-r) * vVar^(r-j)
def wave (l r j a k : ℕ) : Panel :=
  xVar^(a+(l-r)+2*j) * zVar^k * vVar^j * uVar^(l-r) * (uVar+xVar*vVar)^(r-j)
theorem scale_origin (l r j a k : ℕ) : scale (origin l r j a k) = wave l r j a k := by
  have he : xVar*(uVar+xVar*vVar)-xVar*uVar = xVar^2*vVar := by ring
  rw [origin,wave,map_mul,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,map_pow,
    map_sub,map_mul,scale_x,scale_u,scale_v,scale_z,he,pow_add,pow_add,pow_mul,mul_pow,mul_pow]
  ring
theorem wt_sub (w : Fin 4 → ℕ) (P Q : Panel) :
    weightedTotalDegree w (P-Q) ≤ max (weightedTotalDegree w P) (weightedTotalDegree w Q) := by
  refine Finset.sup_le_iff.mpr fun d hd => ?_
  by_cases h : d ∈ P.support
  · exact le_max_of_le_left (Finset.le_sup h)
  have he : d ∈ Q.support := by
    rw [mem_support_iff] at *
    intro hz
    rw [coeff_sub,not_not.mp h,hz,sub_zero] at hd
    exact hd rfl
  exact le_max_of_le_right (Finset.le_sup he)
theorem origin_wt (w : Fin 4 → ℕ) (l r j a k : ℕ) :
    weightedTotalDegree w (origin l r j a k) ≤
      a*w 2+k*w 3+j*(max (w 2+w 1) (w 0))+(l-r)*w 0+(r-j)*w 1 := by
  have hm (i : Fin 4) (n : ℕ) : weightedTotalDegree w (MvPolynomial.X i ^ n : Panel) ≤ n*w i := by
    refine (weightedTotalDegree_pow_le ..).trans ?_
    rw [wt_var]
  have hs : weightedTotalDegree w ((xVar*vVar-uVar)^j) ≤ j*max (w 2+w 1) (w 0) := by
    refine (weightedTotalDegree_pow_le ..).trans (Nat.mul_le_mul_left _ ((wt_sub ..).trans
      (max_le_max ((weightedTotalDegree_mul_le ..).trans ?_) ?_)))
    · rw [wt_var,wt_var]
    · rw [wt_var]
  exact (weightedTotalDegree_mul_le ..).trans (Nat.add_le_add
    ((weightedTotalDegree_mul_le ..).trans (Nat.add_le_add
      ((weightedTotalDegree_mul_le ..).trans (Nat.add_le_add
        ((weightedTotalDegree_mul_le ..).trans (Nat.add_le_add (hm ..) (hm ..))) hs))
      (hm ..))) (hm ..))
namespace Slot
variable {B w S m : ℕ} (i : Local B w S m)
def r := min i.l w
def ord := i.a+(i.l-i.r)+2*i.j
def base := origin i.l i.r i.j i.a i.k
def out := wave i.l i.r i.j i.a i.k
theorem scale_base : scale i.base = i.out := scale_origin ..
theorem ord_lt : i.ord < m := by
  have hh := i.ha
  unfold spanAt at hh
  unfold ord r
  omega
theorem base_mem : i.base ∈ strip B w S := by
  have hr : i.j ≤ i.r := i.hj
  have hl : i.r ≤ i.l := min_le_left ..
  have hw : i.r ≤ w := min_le_right ..
  apply strip_of
  · refine (origin_wt ..).trans ?_
    simp
    have := i.hl
    omega
  · rw [← weightedTotalDegree_piSingle]
    refine (origin_wt ..).trans ?_
    simp
    omega
  · rw [← weightedTotalDegree_piSingle]
    refine (origin_wt ..).trans_lt ?_
    simpa using i.hk
end Slot
end Pressure
end Quartz71
end
end

/- QuartzCrest -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Slot
variable {B w S m : ℕ} (i : Local B w S m)
def peak := vector (i.l-i.j) i.j i.ord i.k
theorem peak_inj : Function.Injective (peak (B := B) (w := w) (S := S) (m := m)) := by
  intro i j he
  have h₀ := DFunLike.congr_fun he 0
  have h₁ := DFunLike.congr_fun he 1
  have h₂ := DFunLike.congr_fun he 2
  simp only [peak,vector₀,vector₁,vector₂,ord,r] at h₀ h₁ h₂
  have := i.jl
  have := j.jl
  exact Slot.ext (by omega) h₁ (by omega) (DFunLike.congr_fun he 3)
def crest := monomial i.peak (1 : L)
theorem crest_order : xVar^(i.ord+1) ∣ i.out-i.crest := by
  have hd : i.l-i.j = i.l-i.r+(i.r-i.j) := by
    have : i.r ≤ i.l := min_le_left ..
    have : i.j ≤ i.r := i.hj
    omega
  have he : xVar ∣ (uVar+xVar*vVar)^(i.r-i.j)-uVar^(i.r-i.j) := by
    refine dvd_trans ?_ (sub_dvd_pow_sub_pow ..)
    rw [add_sub_cancel_left]
    exact dvd_mul_right ..
  have hf : i.out-i.crest =
      xVar^i.ord * ((zVar^i.k*vVar^i.j*uVar^(i.l-i.r)) *
        ((uVar+xVar*vVar)^(i.r-i.j)-uVar^(i.r-i.j))) := by
    rw [out,wave,crest,monomial4,peak,vector₀,vector₁,vector₂,vector₃,hd,map_one]
    rw [pow_add uVar]
    unfold ord
    ring
  rw [hf,pow_succ]
  exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right he _)
theorem crest_coeff (f : Local B w S m → L) :
    (∑ j, f j • j.crest).coeff i.peak = f i := by
  rw [coeff_sum,sum_eq_single_of_mem i (mem_univ _),coeff_smul,crest,coeff_monomial,
    ite_eq_left rfl,smul_eq_mul,mul_one]
  intro j _ hji
  rw [coeff_smul,crest,coeff_monomial,ite_eq_right (peak_inj.ne hji),smul_zero]
theorem out_test {f : Local B w S m → L} (h : xVar^m ∣ (∑ j, f j • j.out)) :
    ∀ i, f i = 0 := by
  intro i
  by_contra hi
  let s := univ.filter fun j => f j ≠ 0
  have hs : s.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨j,hj,hmin⟩ := s.exists_min_image Slot.ord hs
  have he : xVar^(j.ord+1) ∣ (∑ k, f k • k.out)-(∑ k, f k • k.crest) := by
    rw [← sum_sub_distrib]
    refine Finset.dvd_sum fun k _ => ?_
    rw [← smul_sub]
    by_cases hk : f k = 0
    · rw [hk,zero_smul]; exact dvd_zero _
    have hle := hmin k (mem_filter.mpr ⟨mem_univ _,hk⟩)
    rw [smul_eq_C_mul]
    exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (Nat.succ_le_succ hle)).trans k.crest_order) _
  have hb : xVar^(j.ord+1) ∣ (∑ k, f k • k.crest) := by
    have hd := dvd_sub ((pow_dvd_pow _ j.ord_lt).trans h) he
    rwa [sub_sub_cancel] at hd
  have hz := coeff_zero_of_divide (d := j.peak) hb (Nat.lt_succ_self j.ord)
  rw [j.crest_coeff] at hz
  exact (mem_filter.mp hj).2 hz
end Slot
end Pressure
end Quartz71
end
end

/- QuartzHub -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
def mix {M ι : Type} [AddCommGroup M] [Module L M] [Fintype ι]
    (b : ι → M) : (ι → L) →ₗ[L] M where
  toFun f := ∑ i, f i • b i
  map_add' f g := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' c f := by simp only [Pi.smul_apply,smul_smul,smul_eq_mul,RingHom.id_apply,Finset.smul_sum]
theorem mix_apply {M ι : Type} [AddCommGroup M] [Module L M] [Fintype ι]
    (b : ι → M) (f : ι → L) : mix b f = ∑ i, f i • b i := rfl
theorem in_mix {M ι : Type} [AddCommGroup M] [Module L M] [Fintype ι]
    (b : ι → M) (i : ι) : b i ∈ LinearMap.range (mix b) := by
  refine ⟨fun j => if j = i then 1 else 0,?_⟩
  rw [mix_apply,sum_eq_single_of_mem i (mem_univ _),ite_eq_left rfl,one_smul]
  intro j _ hji
  rw [ite_eq_right hji,zero_smul]
def hub (B w S m : ℕ) : Submodule L (Panel ⧸ curtain m) :=
  LinearMap.range (mix fun i : Local B w S m => trim m i.out)
instance (B w S m : ℕ) : Module.Finite L (hub B w S m) := by
  unfold hub
  infer_instance
theorem hub_rank (B w S m : ℕ) : finrank L (hub B w S m) ≤ S*area B w m := by
  refine (LinearMap.finrank_range_le _).trans ?_
  rw [finrank_pi,Slot.local_card]
theorem wave_step {l r j : ℕ} (hj : j ≤ r) (hr : r < l) (a k : ℕ) :
    wave l r j a k = wave l (r+1) j (a+1) k - wave l (r+1) (j+1) a k := by
  have h₁ : a+1+(l-(r+1))+2*j = a+(l-r)+2*j := by omega
  have h₂ : a+(l-(r+1))+2*(j+1) = a+(l-r)+2*j+1 := by omega
  have h₃ : uVar^(l-r) = uVar^(l-(r+1))*uVar := by rw [← pow_succ]; congr 1; omega
  unfold wave
  rw [h₁,h₂,h₃,pow_succ vVar,pow_succ xVar,show r+1-j=r-j+1 by omega,
    show r+1-(j+1)=r-j by omega,pow_succ (uVar+xVar*vVar)]
  ring
variable {B w S m l r j a k : ℕ}
theorem wave_mem (hl : l ≤ B) (hj : j ≤ min l w) (hk : k < S) (a : ℕ) :
    trim m (wave l (min l w) j a k) ∈ hub B w S m := by
  by_cases ha : a < spanAt w m l j
  · exact in_mix _ (⟨l,j,a,k,hl,hj,ha,hk⟩ : Local B w S m)
  · have hx : m ≤ a+(l-min l w)+2*j := by unfold spanAt at ha; omega
    have he : xVar^m ∣ wave l (min l w) j a k :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (pow_dvd_pow _ hx) _) _) _) _
    rw [trim_zero.mpr he]
    exact Submodule.zero_mem _
theorem wave_hub (hl : l ≤ B) (hj : j ≤ r) (hr : r ≤ min l w) (hk : k < S) (a : ℕ) :
    trim m (wave l r j a k) ∈ hub B w S m := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hr
  clear hr
  induction n generalizing j r a with
  | zero =>
    simp only [add_zero] at hn
    subst r
    exact wave_mem hl hj hk a
  | succ n ih =>
    have hb : r < l := by omega
    rw [wave_step hj hb,map_sub]
    exact Submodule.sub_mem _ (ih (by omega : j ≤ r+1) _ (by omega))
      (ih (by omega : j+1 ≤ r+1) _ (by omega))
end Pressure
end Quartz71
end
end

/- QuartzRoom -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
variable {B w S h m n : ℕ} {P Q : Panel}
theorem scale_unit (d : Exp) (c : L) :
    scale (monomial d c) = c • wave (d 0+d 1) (d 1) 0 (d 2) (d 3) := by
  rw [monomial4,map_mul,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,
    scale_C,scale_x,scale_z,scale_v,scale_u,smul_eq_C_mul,wave,Nat.add_sub_cancel,
    Nat.sub_zero,mul_zero,add_zero,pow_zero,pow_add,mul_pow]
  ring
theorem scale_room (hp : P ∈ strip B w S) (m : ℕ) :
    trim m (scale P) ∈ hub B w S m := by
  rw [P.as_sum,map_sum,map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  obtain ⟨hu,hv,hz⟩ := mem_strip.mp hp d hd
  rw [scale_unit,map_smul]
  exact Submodule.smul_mem _ _
    (wave_hub hu (Nat.zero_le _) (le_min (Nat.le_add_left ..) hv) hz _)
theorem Frame.shift_room (A : Frame) (hp : P ∈ strip B w S) (m : ℕ) :
    trim m (A.shift P) ∈ hub B w (S+B) m := by
  rw [A.shift_scale]
  exact scale_room (A.move_strip hp) _
theorem strip_product (hu : jdeg P ≤ 3) (hv : degreeOf 1 P ≤ 1) (hl : 3 ≤ B)
    (hw : 1 ≤ w) (hq : Q ∈ strip (B-3) (w-1) (S-degreeOf 3 P-B+(B-3)))
    (hs : degreeOf 3 P + B ≤ S) : P*Q ∈ strip B w S := by
  by_cases hn : Q = 0
  · rw [hn,mul_zero]; exact Submodule.zero_mem _
  obtain ⟨h₀,h₁,h₃⟩ := strip_caps hq hn
  exact strip_of ((weightedTotalDegree_mul_le ..).trans
      (show jdeg P+jdeg Q ≤ B by omega))
    ((degreeOf_mul_le ..).trans (by omega)) ((degreeOf_mul_le ..).trans_lt (by omega))
namespace Frame
variable (A : Frame)
def restore (i : Local B w S m) := A.reverse.move i.base
theorem shift_restore (i : Local B w S m) : A.shift (A.restore i) = i.out := by
  have he : A.move (A.reverse.move i.base) = i.base := by
    simpa only [reverse_reverse] using A.reverse.move_back i.base
  rw [A.shift_scale,restore,he,i.scale_base]
abbrev Small (P : Panel) (B w S m n : ℕ) :=
  Local (B-3) (w-1) (S-degreeOf 3 P-B) (m-n)
def multiplier (P : Panel) (B w S m n : ℕ) : (Small P B w S m n → L) →ₗ[L] Panel :=
  mix A.restore
theorem multiplier_room (hu : jdeg P ≤ 3) (hv : degreeOf 1 P ≤ 1) (hl : 3 ≤ B)
    (hw : 1 ≤ w) (f : Small P B w S m n → L) :
    P*A.multiplier P B w S m n f ∈ strip B w S := by
  rw [multiplier,mix_apply,Finset.mul_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [mul_smul_comm]
  have hi := i.hk
  exact Submodule.smul_mem _ _ (strip_product hu hv hl hw
    (A.reverse.move_strip i.base_mem) (by omega))
theorem multiplier_test (h : xVar^n ∣ A.shift P) (hn : ¬xVar^(n+1) ∣ A.shift P)
    {f : Small P B w S m n → L}
    (hz : trim m (A.shift (P*A.multiplier P B w S m n f)) = 0) : f = 0 := by
  rw [map_mul,trim_zero] at hz
  have hd := divide_product h hn hz
  simp only [multiplier,mix_apply,map_sum,map_smul,A.shift_restore] at hd
  exact funext (Slot.out_test hd)
end Frame
end Pressure
end Quartz71
end
end

/- QuartzEscape -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
theorem escape {B w S h : ℕ} {P : Panel} {M N : Type} [AddCommGroup M] [Module L M]
    [Module.Finite L M] [AddCommGroup N] [Module L N] [Module.Finite L N]
    (T : (box B w S h) × M →ₗ[L] N) (hn : P ≠ 0)
    (htest : ∀ f : M, T (0,f) = 0 → f = 0)
    (hc : (S-degreeOf 3 P)*layers (B-jdeg P) (w-degreeOf 1 P) (h-ht P) +
      finrank L N < S*layers B w h + finrank L M) :
    ∃ Q : box B w S h, ∃ f : M, T (Q,f) = 0 ∧ ¬P ∣ Q.val := by
  by_contra! he
  let pick : T.ker →ₗ[L] Panel :=
    ((box B w S h).subtype.comp (LinearMap.fst L _ M)).domRestrict T.ker
  have h₀ (x : T.ker) : pick x = x.val.1.val := rfl
  have h₁ (x : T.ker) : T (x.val.1,x.val.2) = 0 := x.property
  have hk (x : T.ker) (hx : pick x = 0) : x = 0 := by
    have hx₁ : x.val.1 = 0 := Subtype.ext ((h₀ x).symm.trans hx)
    have hz := h₁ x
    rw [hx₁] at hz
    exact Subtype.ext (Prod.ext hx₁ (htest _ hz))
  have hi : Function.Injective pick := by
    intro x y he
    exact sub_eq_zero.mp (hk (x-y) (show pick x - pick y = 0 from sub_eq_zero.mpr he))
  have hsub : pick.range ≤ box B w S h := by
    rintro _ ⟨x,rfl⟩
    exact x.val.1.property
  have hd : ∀ Q ∈ pick.range, P ∣ Q := by
    rintro _ ⟨x,rfl⟩
    exact he x.val.1 x.val.2 (h₁ x)
  have hb := box_multiples hsub hn hd
  rw [LinearMap.finrank_range_of_inj hi] at hb
  have hr := T.finrank_range_add_finrank_ker
  rw [finrank_prod,box_rank] at hr
  have hu := T.range.finrank_le
  omega
namespace Plan
variable (p : Plan) (P : Panel) (A : I → Frame) (q : I → ℕ) (S : ℕ)
abbrev Extra := (i : I) → Frame.Small P p.B p.w S (p.need (q i)) (q i) → L
abbrev Report := (i : I) → hub p.B p.w (S+p.B) (p.need (q i))
theorem extra_rank : finrank L (p.Extra P q S) = (S-degreeOf 3 P-p.B)*p.subFee q := by
  rw [finrank_pi_fintype,subFee,mul_sum]
  exact sum_congr rfl fun i _ => (finrank_pi L).trans (Slot.local_card ..)
theorem report_rank : finrank L (p.Report q S) ≤ (S+p.B)*p.fullFee q := by
  let _ : ∀ i : I, Module.Free L (hub p.B p.w (S+p.B) (p.need (q i))) := fun _ => by infer_instance
  rw [finrank_pi_fintype,fullFee,mul_sum]
  exact sum_le_sum fun i _ => hub_rank ..
end Plan
end Pressure
end Quartz71
end
end

/- QuartzGate -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Plan
variable (p : Plan) (P : Panel) (A : I → Frame) (q : I → ℕ) (S h : ℕ)
abbrev Grid := (box p.B p.w S h) × (p.Extra P q S)
def adjust (i : I) : p.Grid P q S h →ₗ[L] Panel :=
  ((box p.B p.w S h).subtype.comp (LinearMap.fst L _ _)) -
    (LinearMap.mulLeft L P).comp
      (((A i).multiplier P p.B p.w S (p.need (q i)) (q i)).comp
        ((LinearMap.proj i).comp (LinearMap.snd L _ _)))
def gate (i : I) : p.Grid P q S h →ₗ[L] Panel ⧸ curtain (p.need (q i)) :=
  (trim _).comp ((A i).shift.toLinearMap.comp (p.adjust P A q S h i))
theorem gate_value (i : I) (x : p.Grid P q S h) :
    p.gate P A q S h i x =
      trim (p.need (q i)) ((A i).shift
        (x.1.val-P*(A i).multiplier P p.B p.w S (p.need (q i)) (q i) (x.2 i))) := rfl
variable {p P q A S h}
theorem gate_room (hp : p.regular) (hu : jdeg P ≤ 3) (hv : degreeOf 1 P ≤ 1)
    (i : I) (x : p.Grid P q S h) :
    p.gate P A q S h i x ∈ hub p.B p.w (S+p.B) (p.need (q i)) := by
  rw [gate_value]
  exact (A i).shift_room (Submodule.sub_mem _ (box_strip x.1.property)
    ((A i).multiplier_room hu hv hp.1 hp.2.2.1 (x.2 i))) _
def gridMap (hp : p.regular) (hu : jdeg P ≤ 3) (hv : degreeOf 1 P ≤ 1) (A : I → Frame)
    (q : I → ℕ) (S h : ℕ) : p.Grid P q S h →ₗ[L] p.Report q S :=
  LinearMap.pi fun i => (p.gate P A q S h i).codRestrict _ (gate_room hp hu hv i)
theorem gate_zero {hp : p.regular} {hu : jdeg P ≤ 3} {hv : degreeOf 1 P ≤ 1}
    {x : p.Grid P q S h} (hx : gridMap hp hu hv A q S h x = 0) (i : I) :
    p.gate P A q S h i x = 0 := congrArg Subtype.val (congrFun hx i)
theorem gate_test (hh : Profile A P q) {hp : p.regular} {hu : jdeg P ≤ 3}
    {hv : degreeOf 1 P ≤ 1} (f : p.Extra P q S)
    (hx : gridMap hp hu hv A q S h (0,f) = 0) : f = 0 := by
  funext i
  have he := gate_zero hx i
  rw [gate_value] at he
  apply (A i).multiplier_test (hh.vanish i) (hh.exactOrder i)
  simpa only [Submodule.coe_zero,zero_sub,map_neg,neg_eq_zero] using he
end Plan
end Pressure
end Quartz71
end
end

/- QuartzFit -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
variable {P Q : Panel} {B w S h E : ℕ} {p : Plan} {A : I → Frame} {q : I → ℕ}
instance (p : Plan) (q : I → ℕ) (S : ℕ) : Module.Finite L (p.Report q S) := by
  unfold Plan.Report
  infer_instance
instance (P : Panel) (p : Plan) (q : I → ℕ) (S : ℕ) : Module.Finite L (p.Extra P q S) := by
  unfold Plan.Extra
  infer_instance
theorem fit_rank (hu : jdeg P = 3) (hv : degreeOf 1 P = 1)
    (hc : (S-degreeOf 3 P)*layers (p.B-3) (p.w-1) (h-ht P) + (S+p.B)*p.fullFee q <
      S*layers p.B p.w h + (S-degreeOf 3 P-p.B)*p.subFee q) :
    (S-degreeOf 3 P)*layers (p.B-jdeg P) (p.w-degreeOf 1 P) (h-ht P) +
      finrank L (p.Report q S) < S*layers p.B p.w h + finrank L (p.Extra P q S) := by
  rw [hu,hv,p.extra_rank]
  exact lt_of_le_of_lt (Nat.add_le_add_left (p.report_rank q S) _) hc
theorem fit_grid (hp : p.regular) (hn : P ≠ 0) (hu : jdeg P = 3) (hv : degreeOf 1 P = 1)
    (hh : Profile A P q)
    (hc : (S-degreeOf 3 P)*layers (p.B-3) (p.w-1) (h-ht P) + (S+p.B)*p.fullFee q <
      S*layers p.B p.w h + (S-degreeOf 3 P-p.B)*p.subFee q) :
    ∃ Q : box p.B p.w S h, ∃ f : p.Extra P q S,
      Plan.gridMap hp hu.le hv.le A q S h (Q,f) = 0 ∧ ¬P ∣ Q.val :=
  escape (B := p.B) (w := p.w) (S := S) (h := h)
    (M := p.Extra P q S) (N := p.Report q S) (Plan.gridMap hp hu.le hv.le A q S h) hn
    (Plan.gate_test hh (hp := hp) (hu := hu.le) (hv := hv.le)) (fit_rank hu hv hc)
end Pressure
end Quartz71
end
end

/- QuartzInterpolate -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
variable {P Q : Panel} {B w S h E : ℕ} {p : Plan} {A : I → Frame} {q : I → ℕ}
theorem cubic_ht (hu : jdeg P = 3) : 3*d₀ ≤ ht P := by
  by_contra! he
  have hx : jdeg P ≤ 2 := by
    refine jdeg_le.mpr fun d hd => ?_
    have hm := height_index hd
    unfold grade at hm
    unfold d₀ at *
    omega
  omega
def trained (A : I → Frame) (q : I → ℕ) (p : Plan) (P Q : Panel) : Prop :=
  ∀ i, ∃ M : Panel, xVar^(p.need (q i)) ∣ (A i).shift (Q-P*M)
theorem train (hp : p.regular) (hn : P ≠ 0) (hu : jdeg P = 3) (hv : degreeOf 1 P = 1)
    (hh : Profile A P q)
    (hc : (S-degreeOf 3 P)*layers (p.B-3) (p.w-1) (h-ht P) + (S+p.B)*p.fullFee q <
      S*layers p.B p.w h + (S-degreeOf 3 P-p.B)*p.subFee q) :
    ∃ Q ∈ box p.B p.w S h, ¬P ∣ Q ∧ trained A q p P Q := by
  obtain ⟨Q,f,hf,hnd⟩ := fit_grid hp hn hu hv hh hc
  refine ⟨Q,Q.property,hnd,fun i => ?_⟩
  have hz := Plan.gate_zero (x := (Q,f)) (hp := hp) (hu := hu.le) (hv := hv.le) hf i
  rw [Plan.gate_value,trim_zero] at hz
  exact ⟨(A i).multiplier P p.B p.w S (p.need (q i)) (q i) (f i),hz⟩
theorem trained.zero (ht : trained A q p P Q)
    (ha : Function.Injective fun i => (A i).α) (hx : Pressure.ht Q < p.timeNat (cnt q 4))
    {f : Polynomial L} {z : L} (hf : f.natDegree ≤ d₀) (hs : target ≤ score A f z)
    (hl : lost A f z q ≤ misses) (he : sample f z P = 0) : sample f z Q = 0 := by
  by_contra hn
  apply hx.not_ge
  refine (need_floor hs hl p).trans (degree_floor ha hf hn _ ?_)
  intro i
  split
  · rename_i hh
    obtain ⟨M,hM⟩ := ht i
    have hh' := (A i).contact_at hh hM
    rwa [map_sub,map_mul,he,zero_mul,sub_zero] at hh'
  · rw [pow_zero]; exact one_dvd _
theorem auxiliary (hE : 42614129160 ≤ E) (he : degreeOf 3 P ≤ E)
    (hn : P ≠ 0) (hu : jdeg P = 3) (hv : degreeOf 1 P = 1)
    (hh : Profile A P q) (ha : Function.Injective fun i => (A i).α)
    (h₂ : cnt q 2 + cnt q 4 ≤ far + (ht P - 3*d₀)) (h₃ : cnt q 3 ≤ ht P - 3*d₀) :
    ∃ (p : Plan) (Q : Panel), p.regular ∧ ¬P ∣ Q ∧ jdeg Q ≤ p.B ∧ degreeOf 1 Q ≤ p.w ∧
      degreeOf 3 Q < p.k*E ∧
      ∀ (f : Polynomial L) (z : L), f.natDegree ≤ d₀ → target ≤ score A f z →
        lost A f z q ≤ misses → sample f z P = 0 → sample f z Q = 0 := by
  obtain ⟨p,hp,hc⟩ := admissible_plan hE he hh.cap h₂ h₃
  dsimp only at hc
  rw [Nat.add_sub_of_le (cubic_ht hu)] at hc
  obtain ⟨Q,hQ,hnd,hq⟩ := train hp hn hu hv hh hc
  have hne : Q ≠ 0 := fun hz => hnd (hz ▸ dvd_zero _)
  obtain ⟨h₀,h₁,hz,hx⟩ := box_caps hQ hne
  exact ⟨p,Q,hp,hnd,h₀,h₁,hz,fun _ _ => hq.zero ha hx⟩
end Pressure
end Quartz71
end
end

/- QuartzCancel -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
variable {P Q : Panel} {d : Exp} {i : Fin 4} {n w : ℕ}
def slope (P : Panel) := pderiv 1 P
def negBias (P : Panel) := vVar * slope P - P
theorem slope_low (hv : degreeOf 1 P ≤ 1) : degreeOf 1 (slope P) = 0 :=
  Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le_sub_one 1 P).trans (by omega))
theorem slope_deg (P : Panel) : degreeOf 0 (slope P) ≤ jdeg P - 1 :=
  (degree0 _).trans (jdeg_partial 1 (.inr rfl) P)
theorem slope_seed (P : Panel) : degreeOf 3 (slope P) ≤ degreeOf 3 P :=
  degreeOf_pderiv_le ..
theorem slope_ne (hv : degreeOf 1 P = 1) : slope P ≠ 0 := by
  apply pderiv_ne_zero_of_natCast_ne_zero
  rw [hv,Nat.cast_one]
  exact one_ne_zero
theorem bias_low (hv : degreeOf 1 P ≤ 1) : degreeOf 1 (negBias P) = 0 := by
  have he : degreeOf 1 (negBias P) ≤ 1 := by
    refine (degreeOf_sub_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_) hv)
    rw [slope_low hv,vVar,degreeOf_X_self]
  by_contra hn
  apply slope_ne (show degreeOf 1 (negBias P) = 1 by omega)
  rw [slope,negBias,map_sub,pderiv_mul,pderiv_eq_zero_of_degreeOf_eq_zero (slope_low hv)]
  simp [slope,vVar]
theorem bias_degree (hi : i ≠ 1) (P : Panel) : degreeOf i (negBias P) ≤ degreeOf i P := by
  refine (degreeOf_sub_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_) le_rfl)
  rw [vVar,degreeOf_X_of_ne hi,zero_add]
  exact degreeOf_pderiv_le ..
def term (P : Panel) (w : ℕ) (d : Exp) (c : L) : Panel :=
  MvPolynomial.C c * uVar^(d 0) * xVar^(d 2) * zVar^(d 3) *
    negBias P^(d 1) * slope P^(w-d 1)
def cancel (P Q : Panel) (w : ℕ) :=
  ∑ d ∈ Q.support, term P w d (Q.coeff d)
theorem term_divide (P : Panel) (c : L) (hw : d 1 ≤ w) :
    P ∣ slope P^w * monomial d c - term P w d c := by
  have hp : P ∣ (vVar * slope P)^(d 1)-negBias P^(d 1) := by
    refine dvd_trans ?_ (sub_dvd_pow_sub_pow ..)
    rw [negBias,sub_sub_cancel]
  have he : slope P^w * monomial d c - term P w d c =
      (MvPolynomial.C c * uVar^(d 0) * xVar^(d 2) * zVar^(d 3) * slope P^(w-d 1)) *
      ((vVar * slope P)^(d 1)-negBias P^(d 1)) := by
    have hh : slope P^w = slope P^(d 1)*slope P^(w-d 1) := by
      rw [← pow_add,Nat.add_sub_of_le hw]
    rw [hh,monomial4,term,mul_pow]
    ring
  rw [he]
  exact dvd_mul_of_dvd_right hp _
theorem cancel_divide (P : Panel) (hw : degreeOf 1 Q ≤ w) :
    P ∣ slope P^w * Q - cancel P Q w := by
  unfold cancel
  conv_rhs => lhs; rhs; rw [Q.as_sum]
  rw [mul_sum,← sum_sub_distrib]
  exact Finset.dvd_sum fun d hd => term_divide P _ (degreeOf_le_iff.mp hw _ hd)
theorem cancel_ne (hi : Irreducible P) (hv : degreeOf 1 P = 1) (hw : degreeOf 1 Q ≤ w)
    (hd : ¬P ∣ Q) : cancel P Q w ≠ 0 := by
  intro hz
  have hh := cancel_divide P hw
  rw [hz,sub_zero] at hh
  have ht := hi.prime.dvd_of_dvd_pow ((hi.prime.dvd_or_dvd hh).resolve_right hd)
  have he := deg_dvd 1 ht (slope_ne hv)
  rw [hv,slope_low hv.le] at he
  exact (by decide : ¬(1 ≤ (0 : ℕ))) he
theorem cancel_zero {f : Polynomial L} {z : L} (hw : degreeOf 1 Q ≤ w)
    (hp : sample f z P = 0) (hq : sample f z Q = 0) : sample f z (cancel P Q w) = 0 := by
  have hh := map_dvd (sample f z) (cancel_divide P hw)
  rw [map_sub,map_mul,hp,hq,mul_zero,zero_dvd_iff,zero_sub,neg_eq_zero] at hh
  exact hh
end Pressure
end Quartz71
end
end

/- QuartzCancelDegree -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
variable {P Q : Panel} {d : Exp} {i : Fin 4} {a b w B : ℕ}
theorem term_degree (h₀ : degreeOf i (negBias P) ≤ b) (h₁ : degreeOf i (slope P) ≤ a)
    (w : ℕ) (d : Exp) (c : L) :
    degreeOf i (term P w d c) ≤
      d 0 * degreeOf i uVar + d 2 * degreeOf i xVar + d 3 * degreeOf i zVar +
      d 1 * b + (w-d 1)*a := by
  refine (degreeOf_mul_le ..).trans (Nat.add_le_add ?_
    ((degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ h₁)))
  refine (degreeOf_mul_le ..).trans (Nat.add_le_add ?_
    ((degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ h₀)))
  refine (degreeOf_mul_le ..).trans (Nat.add_le_add ?_ (degreeOf_pow_le ..))
  refine (degreeOf_mul_le ..).trans (Nat.add_le_add ?_ (degreeOf_pow_le ..))
  refine (degreeOf_mul_le ..).trans ?_
  rw [degreeOf_C,zero_add]
  exact degreeOf_pow_le ..
theorem cancel_low (hv : degreeOf 1 P ≤ 1) (Q : Panel) (w : ℕ) : degreeOf 1 (cancel P Q w) = 0 := by
  refine Nat.eq_zero_of_le_zero ((degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun d _ => ?_))
  simpa [uVar,zVar,xVar,degreeOf_X] using term_degree (bias_low hv).le (slope_low hv).le
    w d (Q.coeff d)
theorem cancel_degree (hu : jdeg P ≤ 3) (hj : jdeg Q ≤ B) (hw : degreeOf 1 Q ≤ w) :
    degreeOf 0 (cancel P Q w) ≤ B+2*w := by
  refine (degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun d hd => ?_)
  have h₀ := (bias_degree (i := 0) (by decide) P).trans ((degree0 P).trans hu)
  have h₁ := (slope_deg P).trans (show jdeg P-1 ≤ 2 by omega)
  refine (term_degree h₀ h₁ w d _).trans ?_
  have hc := jdeg_le.mp hj d hd
  have he := degreeOf_le_iff.mp hw d hd
  simp [uVar,zVar,xVar,degreeOf_X]
  omega
theorem cancel_seed (P : Panel) (hw : degreeOf 1 Q ≤ w) :
    degreeOf 3 (cancel P Q w) ≤ degreeOf 3 Q + w * degreeOf 3 P := by
  refine (degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun d hd => ?_)
  refine (term_degree (bias_degree (i := 3) (by decide) P) (slope_seed P) w d _).trans ?_
  have he := degreeOf_le_iff.mp hw d hd
  simp [uVar,zVar,xVar,degreeOf_X]
  rw [add_assoc,← Nat.add_mul,Nat.add_sub_of_le he]
  exact Nat.add_le_add_right (le_degreeOf_of_mem_support 3 hd) _
end Pressure
end Quartz71
end
end

/- QuartzHard -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
def Solves (f : K → Polynomial L) (Γ : Finset K) (P : Panel) : Prop :=
  ∀ z ∈ Γ, sample (f z) (label z) P = 0
def ValuePrices (f : K → Polynomial L) (Γ : Finset K) : Prop :=
  ∀ {Δ : Finset K}, Δ ⊆ Γ → ∀ {P : Panel} {n e : ℕ}, P ≠ 0 → degreeOf 1 P = 0 →
    degreeOf 0 P ≤ n → degreeOf 3 P ≤ e → 2 ≤ n → n ≤ 448 → Solves f Δ P →
    10000*Δ.card ≤ 10000*n + 10000*(e+n) + 89000*(n-1)*(e+n)
structure GridData (A : I → Frame) (f : K → Polynomial L) (Γ : Finset K) : Prop where
  injective : Function.Injective fun i => (A i).α
  degree : ∀ z ∈ Γ, (f z).natDegree ≤ d₀
  hits : ∀ z ∈ Γ, target ≤ score A (f z) (label z)
  values : ValuePrices f Γ
variable {P Q : Panel} {A : I → Frame} {f : K → Polynomial L}
  {Γ Δ : Finset K} {q : I → ℕ} {E : ℕ}
theorem GridData.mono (h : GridData A f Γ) (hd : Δ ⊆ Γ) : GridData A f Δ where
  injective := h.injective
  degree z hz := h.degree z (hd hz)
  hits z hz := h.hits z (hd hz)
  values := fun hs => h.values (hs.trans hd)
theorem ValuePrices.small (h : ValuePrices f Γ) (hE : 42614129160 ≤ E)
    (hn : P ≠ 0) (hv : degreeOf 1 P = 0) (hx : jdeg P ≤ 2) (hz : degreeOf 3 P ≤ E)
    (hf : Solves f Γ P) : Γ.card ≤ 10*E := by
  have he := h (Subset.refl _) hn hv ((degree0 P).trans hx) hz le_rfl (by decide) hf
  omega
theorem ValuePrices.cubic (h : ValuePrices f Γ) (hE : 42614129160 ≤ E)
    (hn : P ≠ 0) (hv : degreeOf 1 P = 0) (hx : jdeg P ≤ 3) (hz : degreeOf 3 P ≤ E)
    (hf : Solves f Γ P) : Γ.card ≤ 19*E := by
  have he := h (Subset.refl _) hn hv ((degree0 P).trans hx) hz (by decide) (by decide) hf
  omega
theorem slope_two (hu : jdeg P ≤ 3) (hb : ¬degreeOf 0 (slope P) ≤ 1) :
    degreeOf 0 (slope P) = 2 ∧ jdeg P = 3 := by
  have hh := slope_deg P
  omega
theorem tip_ne (hb : degreeOf 0 (slope P) = 2) : tip P ≠ 0 := by
  have hh : ∃ d ∈ (slope P).support, d 0 = 2 := by
    by_contra! hn
    have hc : degreeOf 0 (slope P) ≤ 1 := by
      refine degreeOf_le_iff.mpr fun d hd => ?_
      have he := hn d hd
      have hz := le_degreeOf_of_mem_support 0 hd
      omega
    omega
  obtain ⟨d,hd,h₀⟩ := hh
  let e := vector 0 (d 1) (d 2) (d 3)
  have he : e + Finsupp.single 0 1 + Finsupp.single 0 1 = d := by
    ext i
    fin_cases i <;> simp [e,h₀]
  have h₂ : (2 : L) ≠ 0 := by
    change ((2 : ℕ) : L) ≠ 0
    rw [Ne,CharP.cast_eq_zero_iff L K1.p]
    decide
  intro hz
  have hc : (pderiv 0 (pderiv 0 (slope P))).coeff e = 0 := by
    change (tip P).coeff e = 0
    rw [hz]; rfl
  rw [coeff_pderiv,coeff_pderiv,he] at hc
  have hh : e 0 = 0 := rfl
  rw [Finsupp.add_apply,Finsupp.single_eq_same,hh,Nat.zero_add,Nat.cast_one,Nat.cast_zero,
    zero_add,mul_one,one_add_one_eq_two] at hc
  exact mul_ne_zero (mem_support_iff.mp hd) h₂ hc
theorem mixed_ne (hb : degreeOf 0 (slope P) = 2) : mixed P ≠ 0 := by
  intro hz
  exact tip_ne hb (by rw [tip,hz,map_zero])
end Pressure
end Quartz71
end
end

/- QuartzPressure -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
variable {P Q : Panel} {A : I → Frame} {f : K → Polynomial L}
  {Γ Δ : Finset K} {q : I → ℕ} {E : ℕ}
theorem GridData.filtered (h : GridData A f Γ) (hE : 42614129160 ≤ E)
    (hi : Irreducible P) (hv : degreeOf 1 P = 1) (hu : jdeg P = 3)
    (hb : degreeOf 0 (slope P) = 2) (he : degreeOf 3 P ≤ E) (hf : Solves f Γ P)
    (hh : Profile A P q) (hl : ∀ z ∈ Γ, lost A (f z) (label z) q ≤ misses) :
    Γ.card ≤ 7910*E := by
  have hm : degreeOf 1 (mixed P) = 0 := Nat.eq_zero_of_le_zero
    ((degreeOf_pderiv_le ..).trans (slope_low hv.le).le)
  have hz : degreeOf 3 (mixed P) ≤ E :=
    (degreeOf_pderiv_le ..).trans ((slope_seed P).trans he)
  by_cases h₀ : Solves f Γ (mixed P)
  · have ht := ValuePrices.small h.values hE (mixed_ne hb) hm
      ((mixed_deg P).trans (by omega)) hz h₀
    omega
  by_cases h₁ : Solves f Γ (tip P)
  · have ht := ValuePrices.small h.values hE (tip_ne hb)
      (Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le ..).trans hm.le))
      ((tip_deg P).trans (by omega)) ((degreeOf_pderiv_le ..).trans hz) h₁
    omega
  unfold Solves at h₀ h₁
  push Not at h₀ h₁
  obtain ⟨z,hz,h₀⟩ := h₀
  obtain ⟨y,hy,h₁⟩ := h₁
  have h₂ := mixed_cap hh h.injective (h.degree z hz) h₀ hv.le (h.hits z hz) (hl z hz)
  have h₃ := tip_cap hh h.injective (h.degree y hy) h₁ hu.le hv.le
  obtain ⟨p,Q,hp,hnd,hj,hw,hd,hq⟩ := auxiliary hE he hi.ne_zero hu hv hh h.injective h₂ h₃
  have he' : degreeOf 3 (cancel P Q p.w) ≤ (p.k+p.w)*E := by
    rw [Nat.add_mul]
    exact (cancel_seed P hw).trans (Nat.add_le_add hd.le (Nat.mul_le_mul_left _ he))
  apply hp.price hE
  refine h.values (Subset.refl _) (cancel_ne hi hv hw hnd) (cancel_low hv.le _ _)
    (cancel_degree hu.le hj hw) he' hp.degree_limits.1 (hp.degree_limits.2.trans (by decide)) ?_
  intro z hz
  exact cancel_zero hw (hf z hz) (hq (f z) (label z) (h.degree z hz) (h.hits z hz) (hl z hz) (hf z hz))
theorem GridData.hard (h : GridData A f Γ) (hE : 42614129160 ≤ E)
    (hi : Irreducible P) (hv : degreeOf 1 P = 1) (hu : jdeg P ≤ 3)
    (hb : ¬degreeOf 0 (slope P) ≤ 1) (he : degreeOf 3 P + 3 ≤ E) (hf : Solves f Γ P) :
    Γ.card ≤ 9269*E := by
  obtain ⟨hb,hu⟩ := slope_two hu hb
  obtain ⟨q,hh⟩ := exists_profile A hi hu.le hv
  have hl := bad_price hh hi hu.le hv he hf
  let Δ := Γ.filter fun z => ¬misses < lost A (f z) (label z) q
  have hs : Δ ⊆ Γ := filter_subset ..
  have hm : ∀ z ∈ Δ, lost A (f z) (label z) q ≤ misses :=
    fun _ hz => le_of_not_gt (mem_filter.mp hz).2
  have hr := (h.mono hs).filtered hE hi hv hu hb (by omega)
    (fun z hz => hf z (hs hz)) hh hm
  have he' : (bad A q f Γ).card + Δ.card = Γ.card := card_filter_add_card_filter_not _
  omega
end Pressure
end Quartz71
end
end

/- QuartzSplit -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
variable {P Q : Panel} {A : I → Frame} {f : K → Polynomial L}
  {Γ Δ : Finset K} {E : ℕ}
theorem find_slope (hv : degreeOf 1 P = 1) :
    ∃ Q : Panel, Q ∣ P ∧ Irreducible Q ∧ degreeOf 1 Q = 1 := by
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => simp at hv
  | unit u hu =>
    have he := deg_dvd 1 (hu.dvd : u ∣ (1 : Panel)) one_ne_zero
    simp [hv] at he
  | mul Q J hQ hJ ih =>
    rw [degreeOf_mul_eq hJ.ne_zero hQ] at hv
    by_cases he : degreeOf 1 J = 1
    · exact ⟨J,dvd_mul_right ..,hJ,he⟩
    obtain ⟨R,hR,hi,hr⟩ := ih (by omega)
    exact ⟨R,dvd_mul_of_dvd_right hR _,hi,hr⟩
def WeakPrices (f : K → Polynomial L) (Γ : Finset K) (E : ℕ) : Prop :=
  ∀ {Δ : Finset K}, Δ ⊆ Γ → ∀ {P : Panel}, P ≠ 0 → degreeOf 1 P = 1 →
    jdeg P ≤ 3 → degreeOf 0 (slope P) ≤ 1 → degreeOf 3 P + 3 ≤ E →
    Solves f Δ P → Δ.card ≤ 9639*E+41
theorem GridData.full (h : GridData A f Γ) (hE : 42614129160 ≤ E)
    (hw : WeakPrices f Γ E) (hn : P ≠ 0) (hv : degreeOf 1 P ≤ 1) (hu : jdeg P ≤ 3)
    (he : degreeOf 3 P + 3 ≤ E) (hf : Solves f Γ P) : Γ.card ≤ 9650*E := by
  by_cases hz : degreeOf 1 P = 0
  · have hc := ValuePrices.cubic h.values hE hn hz hu (by omega) hf
    omega
  obtain ⟨Q,⟨R,rfl⟩,hi,hQ⟩ := find_slope (show degreeOf 1 P = 1 by omega)
  have hR := right_ne_zero_of_mul hn
  have hj : jdeg Q + jdeg R ≤ 3 := by
    rw [← show jdeg (Q*R) = jdeg Q + jdeg R from weightedTotalDegree_mul _ Q R hi.ne_zero hR]
    exact hu
  rw [degreeOf_mul_eq hi.ne_zero hR] at he hv
  have hc := degree1 Q
  let Δ := Γ.filter fun z => sample (f z) (label z) Q = 0
  let Ω := Γ.filter fun z => ¬sample (f z) (label z) Q = 0
  have hΔ : Δ ⊆ Γ := filter_subset ..
  have hΩ : Ω ⊆ Γ := filter_subset ..
  have hΔ' : Solves f Δ Q := fun _ hz => (mem_filter.mp hz).2
  have hΩ' : Solves f Ω R := by
    intro z hz
    have hs := hf z (hΩ hz)
    rw [map_mul] at hs
    exact (mul_eq_zero.mp hs).resolve_left (mem_filter.mp hz).2
  have hr := ValuePrices.small (h.mono hΩ).values hE hR
    (by omega) (by omega) (by omega) hΩ'
  have hsize : Δ.card + Ω.card = Γ.card := card_filter_add_card_filter_not _
  by_cases hb : degreeOf 0 (slope Q) ≤ 1
  · have hm := hw hΔ hi.ne_zero hQ (by omega) hb (by omega) hΔ'
    omega
  · have hm := (h.mono hΔ).hard hE hi hQ (by omega) hb (by omega) hΔ'
    omega
end Pressure
end Quartz71
end
end

/- QuartzEmbed -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
abbrev CoeffPanel := MvPolynomial (Fin 4) (Polynomial L)
def xp : Polynomial L →+* Panel := Polynomial.eval₂RingHom MvPolynomial.C xVar
def gather : Panel →+* CoeffPanel :=
  eval₂Hom (MvPolynomial.C.comp Polynomial.C) ![MvPolynomial.X 0,MvPolynomial.X 1,
    MvPolynomial.C Polynomial.X,MvPolynomial.X 3]
def unpack : CoeffPanel →+* Panel := eval₂Hom xp MvPolynomial.X
def embed : Panel →+* Law := (MvPolynomial.map (algebraMap (Polynomial L) XField)).comp gather
@[simp] theorem xp_C (a : L) : xp (Polynomial.C a) = MvPolynomial.C a :=
  Polynomial.eval₂_C _ _
@[simp] theorem xp_X : xp Polynomial.X = xVar := Polynomial.eval₂_X ..
theorem gather_inj : Function.Injective gather := by
  have hl : Function.LeftInverse unpack gather := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a =>
      rw [gather,unpack,eval₂Hom_C,RingHom.comp_apply,eval₂Hom_C,xp_C]
    | add P Q hp hq => rw [map_add,map_add,hp,hq]
    | mul_X P i hp =>
      rw [map_mul,map_mul,hp]
      fin_cases i <;> simp [gather,unpack,xVar]
  exact hl.injective
theorem embed_inj : Function.Injective embed :=
  (MvPolynomial.map_injective _ (RatFunc.algebraMap_injective L)).comp gather_inj
theorem embed_ne {P : Panel} (h : P ≠ 0) : embed P ≠ 0 :=
  fun he => h (embed_inj (he.trans (map_zero embed).symm))
@[simp] theorem embed_C (a : L) : embed (MvPolynomial.C a) = MvPolynomial.C (RatFunc.C a) := by
  rw [embed,RingHom.comp_apply,gather,eval₂Hom_C,RingHom.comp_apply,map_C,RatFunc.algebraMap_C]
@[simp] theorem embed_U : embed uVar = MvPolynomial.X 0 := by
  simp [embed,gather,uVar]
@[simp] theorem embed_V : embed vVar = MvPolynomial.X 1 := by
  simp [embed,gather,vVar]
@[simp] theorem embed_X : embed xVar = MvPolynomial.C RatFunc.X := by
  simp [embed,gather,xVar,RatFunc.algebraMap_X]
@[simp] theorem embed_Z : embed zVar = MvPolynomial.X 3 := by
  simp [embed,gather,zVar]
theorem embed_xp (b : Polynomial L) :
    embed (xp b) = MvPolynomial.C (algebraMap (Polynomial L) XField b) := by
  induction b using Polynomial.induction_on' with
  | add P Q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,xp_C,xp_X,map_mul,map_pow,
      embed_C,embed_X,map_mul,map_pow,RatFunc.algebraMap_X,RatFunc.algebraMap_C,map_mul,map_pow]
def lifted (g : Decoders) (z : K) : Fin 4 → XField :=
  ![physical (g z),physical (g z).derivative,0,seed z]
theorem embed_eval (P : Panel) (g : Decoders) (z : K) :
    eval (lifted g z) (embed P) =
      algebraMap (Polynomial L) XField (sample (liftPoly (g z)) (label z) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [embed_C,eval_C,sample,insert_C,RatFunc.algebraMap_C]
  | add P Q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X P i hp =>
    rw [map_mul,map_mul,map_mul,map_mul,hp]
    congr 1
    fin_cases i <;> simp [lifted,gather,embed,sample,insert,physical,seed,label,
      K1_14.liftPoly,Polynomial.derivative_map,RatFunc.algebraMap_X,RatFunc.algebraMap_C]
end Pressure
end Quartz71
end
end

/- QuartzSupport -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
def Thin (P : Panel) := ∀ d ∈ P.support, d 1 = 0 ∨ d 0 + d 1 ≤ 2
def reduced (d : Exp) := vector (d 0) (d 1) 0 (d 3)
theorem embed_mono (d : Exp) (a : L) :
    embed (monomial d a) = monomial (reduced d) (RatFunc.C a * RatFunc.X^(d 2)) := by
  rw [monomial4,map_mul,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,
    embed_C,embed_U,embed_V,embed_X,embed_Z,monomial_eq,Finsupp.prod_fintype _ _
    (fun _ => pow_zero _),Fin.prod_univ_four,reduced,vector₀,vector₁,vector₂,vector₃,
    map_mul,map_pow,pow_zero]
  ring
variable {P : Panel} {d : Exp} {i : Fin 4} {B w E : ℕ}
theorem embed_index (hd : d ∈ (embed P).support) :
    ∃ e ∈ P.support, reduced e = d := by
  rw [P.as_sum,map_sum] at hd
  obtain ⟨e,he,hm⟩ := mem_biUnion.mp (support_sum hd)
  refine ⟨e,he,?_⟩
  rw [embed_mono,support_monomial] at hm
  split at hm
  · exact (notMem_empty _ hm).elim
  · exact (mem_singleton.mp hm).symm
theorem embed_jdeg (P : Panel) : jetDegree (embed P) ≤ jdeg P := by
  apply jetDegree_le
  intro d hd
  obtain ⟨e,he,rfl⟩ := embed_index hd
  exact jdeg_index (d := e) he
theorem embed_deg (P : Panel) (i : Fin 4) : degreeOf i (embed P) ≤ degreeOf i P := by
  apply degreeOf_le_iff.mpr
  intro d hd
  obtain ⟨e,he,rfl⟩ := embed_index hd
  refine le_trans ?_ (le_degreeOf_of_mem_support _ he)
  fin_cases i <;> simp [reduced]
theorem embed_deg₂ (P : Panel) : degreeOf 2 (embed P) = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply degreeOf_le_iff.mpr
  intro d hd
  obtain ⟨e,he,rfl⟩ := embed_index hd
  exact le_rfl
theorem embed_slope (hp : Thin P) : degreeOf 0 (pderiv 1 (embed P)) ≤ 1 := by
  apply degreeOf_le_iff.mpr
  intro d hd
  obtain ⟨e,he,hd'⟩ := embed_index (pderiv_index hd)
  have he₀ := DFunLike.congr_fun hd' 0
  have he₁ := DFunLike.congr_fun hd' 1
  simp [reduced] at he₀ he₁
  have := hp e he
  omega
theorem thin_of (hv : degreeOf 1 P ≤ 1) (hl : degreeOf 0 (slope P) ≤ 1) : Thin P := by
  intro d hd
  by_cases he : d 1 = 0
  · exact Or.inl he
  have hh := degreeOf_le_iff.mp hv d hd
  have he' : d 1 = 1 := by omega
  let m := d - Finsupp.single 1 1
  have hm : m + Finsupp.single 1 1 = d := by
    ext i
    by_cases hi : i = 1
    · subst i; simp [m,he']
    · simp [m,hi]
  have hₘ : m ∈ (slope P).support := by
    rw [slope,mem_support_iff,coeff_pderiv,hm]
    simpa [m,he'] using mem_support_iff.mp hd
  have ht := degreeOf_le_iff.mp hl m hₘ
  simp [m] at ht
  omega
end Pressure
end Quartz71
end
end

/- QuartzDen -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
variable {P : Panel} {H : Law} {i : Fin 4} {d : Exp} {w n : ℕ}
theorem xp_wt (w : Fin 4 → ℕ) (hw : w 2 = 0) (b : Polynomial L) :
    weightedTotalDegree w (xp b) = 0 := by
  induction b using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add]
    exact Nat.eq_zero_of_le_zero ((wt_add ..).trans (by rw [hP,hQ,max_self]))
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,xp_C,xp_X]
    exact Nat.eq_zero_of_le_zero ((weightedTotalDegree_mul_le ..).trans
      ((Nat.add_le_add_left (weightedTotalDegree_pow_le ..) _).trans
        (by rw [weightedTotalDegree_C,wt_var,hw,mul_zero,zero_add])))
theorem xp_deg (hi : i ≠ 2) (b : Polynomial L) : degreeOf i (xp b) = 0 := by
  rw [← weightedTotalDegree_piSingle]
  exact xp_wt _ (Pi.single_eq_of_ne hi.symm _) _
def clearLaw (H : Law) (v : Exp → Polynomial L) : Panel :=
  ∑ d ∈ H.support, xp (v d) * monomial d 1
theorem clear_jdeg (H : Law) (v : Exp → Polynomial L) :
    jdeg (clearLaw H v) ≤ jetDegree H := by
  refine wt_sum _ _ _ fun d hd => ?_
  refine (weightedTotalDegree_mul_le ..).trans ?_
  rw [xp_wt _ (by decide),zero_add,weightedTotalDegree_monomial _ _ _ one_ne_zero,exp_weight]
  simpa using jet_index hd
theorem clear_deg (hi : i ≠ 2) (H : Law) (v : Exp → Polynomial L) :
    degreeOf i (clearLaw H v) ≤ degreeOf i H := by
  refine (degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun d hd => ?_)
  refine (degreeOf_mul_le ..).trans ?_
  rw [xp_deg hi,zero_add,degreeOf_monomial_eq _ _ one_ne_zero]
  exact le_degreeOf_of_mem_support _ hd
theorem embed_clear (hc : degreeOf 2 H = 0) {v : Exp → Polynomial L} {b : XField}
    (hv : ∀ d ∈ H.support, algebraMap (Polynomial L) XField (v d) = b * H.coeff d) :
    embed (clearLaw H v) = MvPolynomial.C b * H := by
  rw [clearLaw,map_sum]
  conv_rhs => rhs; rw [H.as_sum]
  rw [mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have he : d 2 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 2 hd).trans hc.le)
  have hr : reduced d = d := by ext j; fin_cases j <;> simp [reduced,he]
  rw [map_mul,embed_xp,hv d hd,embed_mono,hr,he,pow_zero,map_one,one_mul,
    map_mul,mul_assoc,C_mul_monomial,mul_one]
theorem clear_exists (H : Law) (hc : degreeOf 2 H = 0) :
    ∃ (P : Panel) (b : XField), b ≠ 0 ∧ embed P = MvPolynomial.C b * H ∧
      jdeg P ≤ jetDegree H ∧ degreeOf 1 P ≤ degreeOf 1 H ∧ degreeOf 3 P ≤ degreeOf 3 H := by
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples
    (nonZeroDivisors (Polynomial L)) H.support (fun d => H.coeff d)
  have hu (d : Exp) : ∃ u : Polynomial L, d ∈ H.support →
      algebraMap (Polynomial L) XField u = algebraMap (Polynomial L) XField b.val * H.coeff d := by
    by_cases hd : d ∈ H.support
    · have hm : ∃ u : Polynomial L, algebraMap (Polynomial L) XField u =
          algebraMap (Polynomial L) XField b.val * H.coeff d := by
        rw [← Algebra.smul_def]
        exact hb d hd
      obtain ⟨u,h⟩ := hm
      exact ⟨u,fun _ => h⟩
    · exact ⟨0,fun h => (hd h).elim⟩
  choose v hv using hu
  exact ⟨clearLaw H v,_,(map_ne_zero_iff _ (RatFunc.algebraMap_injective L)).mpr
    (nonZeroDivisors.ne_zero b.property),embed_clear hc hv,clear_jdeg H v,
    clear_deg (by decide) H v,clear_deg (by decide) H v⟩
end Pressure
end Quartz71
end
end

/- QuartzRaw -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
variable {P : Panel} {H : Law} {d : Exp} {E : ℕ}
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
def raw (g : Decoders) (z : K) := liftPoly (g z)
theorem reindex_index {f : Exp → Exp} (hd : d ∈ (reindex H H.support f).support) :
    ∃ e ∈ H.support, f e = d := by
  obtain ⟨e,he,hm⟩ := mem_biUnion.mp (support_sum hd)
  refine ⟨e,he,?_⟩
  rw [support_monomial] at hm
  split at hm
  · exact (notMem_empty _ hm).elim
  · exact (mem_singleton.mp hm).symm
theorem pack_jdeg (H : Law) : jetDegree (pack H) ≤ jetDegree H := by
  apply jetDegree_le
  intro d hd
  obtain ⟨e,he,rfl⟩ := reindex_index (H := H) (f := packExp) hd
  rw [packExp0,packExp1]
  exact jet_index he
theorem raw_law (hn : H ≠ 0) (hm : degreeOf 2 H < p)
    (hx : jetDegree H ≤ 3) (hv : degreeOf 1 H ≤ 1) (he : seedDegree H ≤ E)
    (hc : Counts g Γ H) :
    ∃ P : Panel, P ≠ 0 ∧ jdeg P ≤ 3 ∧ degreeOf 1 P ≤ 1 ∧ degreeOf 3 P ≤ E ∧
      Solves (raw g) Γ P := by
  obtain ⟨P,b,hb,h₀,h₁,h₂,h₃⟩ := clear_exists (pack H) (pack_degree2 H)
  have hp : P ≠ 0 := by
    intro hz
    rw [hz,map_zero] at h₀
    exact mul_ne_zero (C_ne_zero.mpr hb) (pack_ne hm hn) h₀.symm
  refine ⟨P,hp,h₁.trans ((pack_jdeg H).trans hx),h₂.trans ((pack_degree1 H).trans hv),
    h₃.trans ((pack_degree3 H).trans he),?_⟩
  intro z hz
  apply RatFunc.algebraMap_injective L
  rw [raw,← embed_eval,map_zero,h₀,map_mul,lifted,pack_eval]
  exact mul_eq_zero_of_right _ (hc z hz)
theorem raw_value (h : Input r g t B V F a w) (hΓ : Γ ⊆ t) :
    ValuePrices (raw g) Γ := by
  intro Δ hs P n e hn hv hu he hlo hhi hf
  refine h.scalar_small (hs.trans hΓ) (embed_ne hn)
    (Nat.eq_zero_of_le_zero ((embed_deg P 1).trans hv.le)) (embed_deg₂ P)
    ((embed_deg P 0).trans hu) ((embed_deg P 3).trans (he.trans (Nat.le_add_right e n))) hlo hhi ?_
  intro z hz
  have hh : eval (Curve.scalarPoint g z) (embed P) = eval (lifted g z) (embed P) := by
    rw [eval_eq',eval_eq']
    refine sum_congr rfl fun d hd => ?_
    have he' := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hd).trans
      ((embed_deg P 1).trans hv.le))
    rw [Fin.prod_univ_four,Fin.prod_univ_four,he',pow_zero,pow_zero]
    rfl
  rw [hh,embed_eval]
  exact (congrArg _ (hf z hz)).trans (map_zero _)
end Pressure
end Quartz71
end
end
end Twice
