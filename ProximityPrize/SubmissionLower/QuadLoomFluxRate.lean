import ProximityPrize.SubmissionLower.QuadLoomFluxMatch
import ProximityPrize.SubmissionLower.QuadFreezeCrossPrimitive
import ProximityPrize.SubmissionLower.QuadFreezeExact
import ProximityPrize.SubmissionLower.QuadAngleCertDegree
import Mathlib.Order.Filter.Cofinite
import ProximityPrize.SubmissionLower.QuadPivotLead
import ProximityPrize.SubmissionLower.QuadLabelCubicLog
import ProximityPrize.SubmissionLower.QuadAngleTerms
import ProximityPrize.SubmissionLower.QuadTensorRock
import ProximityPrize.SubmissionLower.QuadTensorPair
import ProximityPrize.SubmissionLower.QuadTensorPlait
import ProximityPrize.SubmissionLower.QuadChannelPure
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.Cramer.Flux
open Polynomial Filter
open scoped Classical
variable {k : Type} [Field k] {B : Form4 k} {T : Fin 4 → Fin 4 → k[X]} {w : ℕ}
section
open Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
def strand (B : Form4 k) : Fin 4 → k[X][X] :=
  ![plane 0 0 B,plane 1 0 B - plane 0 0 B,plane 0 1 B - plane 0 0 B,
    plane 1 1 B - plane 1 0 B - plane 0 1 B + plane 0 0 B]

theorem strand_coeff (B : Form4 k) (r : Fin 4) (i : ℕ) :
    (strand B r).coeff i = Aster71.Plane.Cramer.Flux.panel B i r := by
  fin_cases r <;> simp [Aster71.Plane.Cramer.Flux.panel,strand]

theorem Plucker.strands (h : Plucker B T w) :
    ∃ U : ℕ → ℕ → k[X], (∃i j,U i j≠0) ∧
      ∀r s, Pins (strand B r) (strand B s) U (T r s) := by
  choose U hU using h.multiple
  refine ⟨U,?_,?_⟩
  · obtain ⟨i,j,t,ht,he⟩ := h.source
    obtain ⟨r,s,hr,_⟩ := h.peak
    refine ⟨i,j,?_⟩
    have hk := mul_ne_zero ht hr
    rw [←he,hU] at hk
    exact left_ne_zero_of_mul hk
  intro r s i j
  simp only [strand_coeff]
  exact hU i j r s

theorem Pins.map {K L : Type} [Field K] [Field L] {P Q : K[X][X]}
    {V : ℕ → ℕ → K[X]} {u : K[X]} (h : Pins P Q V u) (σ : K →+* L) :
    Pins (P.map (mapRingHom σ)) (Q.map (mapRingHom σ))
      (fun i j => (V i j).map σ) (u.map σ) := by
  intro i j
  rw [coeff_map,coeff_map,coeff_map,coeff_map]
  exact (show mapRingHom σ (P.coeff i) * mapRingHom σ (Q.coeff j) -
    mapRingHom σ (Q.coeff i) * mapRingHom σ (P.coeff j) =
    mapRingHom σ (V i j) * mapRingHom σ u from by
      rw [←map_mul,←map_mul,←map_sub,h i j,map_mul])

theorem Pins.combine {K : Type} [Field K] {P D : K[X][X]} {Q : Fin 4 → K[X][X]}
    {V : ℕ → ℕ → K[X]} {u : Fin 4 → K[X]} {c : Fin 4 → K[X]}
    (h : ∀i, Pins P (Q i) V (u i)) (hd : ∀i, D.coeff i = ∑r, c r * (Q r).coeff i) :
    Pins P D V (∑r, c r * u r) := by
  intro i j
  rw [hd i,hd j,mul_sum,sum_mul,←sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_left_comm (V i j),←h r i j]
  ring

theorem strand_expand (hb : MvPolynomial.degreeOf 2 B ≤ 1 ∧ MvPolynomial.degreeOf 3 B ≤ 1)
    (i : ℕ) :
    (polar k B).coeff i = ∑ r, C (here k r) * (liftPlane (strand B r)).coeff i := by
  rw [here_expand B hb]
  refine sum_congr rfl fun r _ => ?_
  rw [liftPlane,coeff_map,strand_coeff]
  rfl

theorem lift_fixed (H : k[X][X]) {σ : Frozen k →+* Frozen k} (hs : ∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) :
    (liftPlane H).map (mapRingHom σ) = liftPlane H := by
  have he : (mapRingHom σ).comp (mapRingHom (Aster71.Plane.Cramer.incl k)) = mapRingHom (Aster71.Plane.Cramer.incl k) := by
    apply RingHom.ext
    intro f
    change (f.map (Aster71.Plane.Cramer.incl k)).map σ = f.map (Aster71.Plane.Cramer.incl k)
    rw [Polynomial.map_map,show σ.comp (Aster71.Plane.Cramer.incl k) = Aster71.Plane.Cramer.incl k from RingHom.ext hs]
  rw [liftPlane,Polynomial.map_map,he]
end
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
def Independent (P Q : (R k)[X]) : Prop :=
  ∃i j, P.coeff i * Q.coeff j - Q.coeff i * P.coeff j ≠ 0

theorem Plucker.slice (h : Plucker B T w)
    (hb : MvPolynomial.degreeOf 2 B ≤ 1 ∧ MvPolynomial.degreeOf 3 B ≤ 1) :
    ∃ (H : k[X][X]) (D : (R k)[X]), (liftPlane H).IsPrimitive ∧
      polar k B = liftPlane H * D ∧
      ∀ σ : Frozen k →+* Frozen k, (∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) →
        Independent (polar k B) ((polar k B).map (mapRingHom σ)) →
        D.natDegree ≠ 0 ∧ resultant D (D.map (mapRingHom σ)) D.natDegree D.natDegree ≠ 0 := by
  obtain ⟨U,hu,hp⟩ := h.strands
  obtain ⟨r,s,hrs,_⟩ := h.peak
  obtain ⟨H,A,L,c,hf,h₁,h₂,hc,he⟩ := split_common ((hp r s).left_ne hrs hu) (Q:=strand B s)
  let V := fun i j => (U i j).map (Aster71.Plane.Cramer.incl k)
  have hv : ∃i j, V i j ≠ 0 := by
    obtain ⟨i,j,hij⟩ := hu
    exact ⟨i,j,Polynomial.map_ne_zero hij⟩
  let f := fun i => liftPlane (strand B i)
  let t := fun r s => (T r s).map (Aster71.Plane.Cramer.incl k)
  have ht (r s : Fin 4) : Pins (f r) (f s) V (t r s) := (hp r s).map (Aster71.Plane.Cramer.incl k)
  let v := fun x => ∑ y, C (here k y) * t x y
  have hh (x : Fin 4) : Pins (f x) (polar k B) V (v x) :=
    Pins.combine (Q:=f) (c:=fun y => C (here k y)) (ht x) (strand_expand hb)
  have hf' : (liftPlane H).IsPrimitive := primitive_map hf (Aster71.Plane.Cramer.incl k)
  have hr : liftPlane H ∣ f r := Polynomial.map_dvd _ h₁
  have hs : liftPlane H ∣ f s := Polynomial.map_dvd _ h₂
  have hn : t r s ≠ 0 := Polynomial.map_ne_zero hrs
  obtain ⟨D,hD⟩ := (ht r s).transfer hn ((ht r s).left_ne hn hv) (hh r) hf' hr hs
  refine ⟨H,D,hf',hD,?_⟩
  intro σ hσ hne
  have hm (j : ℕ) : ((polar k B).map (mapRingHom σ)).coeff j =
      ∑ x, C (σ (here k x)) * (f x).coeff j := by
    rw [coeff_map,strand_expand hb,map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul,←coeff_map,lift_fixed _ hσ]
    change (C (here k x)).map σ * (f x).coeff j=_
    rw [map_C]
  let u := ∑ x, C (σ (here k x)) * (-v x)
  have h₀ : Pins (polar k B) ((polar k B).map (mapRingHom σ)) V u :=
    Pins.combine (Q:=f) (c:=fun x => C (σ (here k x))) (u:=fun x => -v x)
      (fun x => (hh x).flip) hm
  have hu' : u ≠ 0 := by
    obtain ⟨i,j,hij⟩ := hne
    intro hz
    exact hij (by rw [h₀ i j,hz,mul_zero])
  have hm' (x : Fin 4) := (hh x).flip
  rw [hD,Polynomial.map_mul,lift_fixed _ hσ] at h₀
  simp only [hD] at hm'
  have hh' : f r * liftPlane A + f s * liftPlane L = C (c.map (Aster71.Plane.Cramer.incl k)) * liftPlane H := by
    change _ = C (mapRingHom (Aster71.Plane.Cramer.incl k) c) * _
    simpa only [f,liftPlane,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C]
      using congrArg (Polynomial.map (mapRingHom (Aster71.Plane.Cramer.incl k))) he
  exact h₀.clean hu' hv (hm' r) (hm' s) hf' (Polynomial.map_ne_zero hc) hh'
    (natDegree_map_eq_of_injective (show Function.Injective (mapRingHom σ) from Polynomial.map_injective _ σ.injective) _)
end
end Aster71.Plane.Cramer.Flux
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
section
set_option backward.isDefEq.respectTransparency true
open Polynomial Finset Cramer Euler.Simple
open MvPolynomial (degreeOf)
open scoped Classical
variable {k K : Type} [Field k] [Field K]
variable {A B P Q β R : Form k}
variable {α : Type} {Γ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k} {δ d e H N : ℕ} {μ : α → ℕ}
local notation "mc" => MvPolynomial.C
section
set_option maxHeartbeats 290000
set_option maxRecDepth 20000
section
namespace Cross
open Cramer.Flux

theorem coaxes {P Q H : K[X][X]} {c : K[X]} (hp : P ≠ 0) (hq : Q ≠ 0)
    (he : P = C c * H) (hf : H.IsPrimitive)
    (hw : ∀ i j, P.coeff i * Q.coeff j - Q.coeff i * P.coeff j = 0) :
    ∃ u : K[X], u≠0 ∧ Q = C u * H := by
  let i := P.natDegree
  have hi : P.coeff i ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have hh : C (P.coeff i) * Q = C (Q.coeff i) * P := by
    apply Polynomial.ext
    intro j
    rw [coeff_C_mul,coeff_C_mul]
    exact sub_eq_zero.mp (hw i j)

  have hm : C (P.coeff i) * Q = C (Q.coeff i * c) * H := by
    refine hh.trans ?_
    rw [Polynomial.C_mul,mul_assoc,←he]
  have hv : H ∣ Q := by
    apply (Tensor.prim_relConst hf hi).dvd_of_dvd_mul_left
    rw [hm]
    exact dvd_mul_left _ _
  obtain ⟨R,hR⟩ := hv
  have hr : H*R ≠ 0 := hR ▸ hq
  have hl : H ≠ 0 := left_ne_zero_of_mul hr
  have hu : R ≠ 0 := right_ne_zero_of_mul hr
  have hd : C (P.coeff i) * R = C (Q.coeff i * c) := by
    apply mul_right_cancel₀ hl
    rw [mul_assoc,mul_comm R,←hR]
    exact hm
  have ht := congrArg natDegree hd
  rw [natDegree_mul (C_ne_zero.mpr hi) hu,natDegree_C,natDegree_C,zero_add] at ht
  have hs := eq_C_of_natDegree_eq_zero ht
  exact ⟨R.coeff 0,fun eh => hu (hs.trans (by rw [eh,map_zero])),
    by rw [hR,←hs,mul_comm]⟩
end Cross
end
section
namespace Cross
open Cramer.Flux

theorem Flat.still (h : Flat B) (hb : Aster71.Plane.QuadTaylor.Euler.Simple.narrow B) (hn : polar k B ≠ 0) :
    ∃ (P : k[X][X]) (U : (Frozen k)[X]), U ≠ 0 ∧
      (liftPlane P).IsPrimitive ∧ polar k B=C U * liftPlane P := by
  obtain ⟨r,hr⟩ : ∃ r, liftPlane (strand B r) ≠ 0 := by
    by_contra! hh
    apply hn
    apply Polynomial.ext
    intro i
    simp only [strand_expand hb,hh,coeff_zero,mul_zero,sum_const_zero]
  let P := strand B r
  have he : liftPlane P=C (P.content.map (Aster71.Plane.Cramer.incl k))*liftPlane P.primPart := by
    conv_lhs => rw [P.eq_C_content_mul_primPart]
    simp only [liftPlane,Polynomial.map_mul,map_C];rfl
  have hp : (liftPlane P.primPart).IsPrimitive := primitive_map P.isPrimitive_primPart _
  have hs (z : Fin 4) : Pins P (strand B z) (fun _ _ => 0) 0 := by
    intro i j
    simp only [P,strand_coeff,mul_zero]
    exact h i j r z
  have hd : Pins (liftPlane P) (polar k B) (fun _ _ => (0:k[X]).map (Aster71.Plane.Cramer.incl k))
      (∑ z, C (here k z) * ((0:k[X]).map (Aster71.Plane.Cramer.incl k))) :=
    Pins.combine (Q:=fun r => liftPlane (strand B r))
      (c:=fun z => C (here k z)) (u:=fun _ => (0:k[X]).map (Aster71.Plane.Cramer.incl k))
      (fun z => (hs z).map (Aster71.Plane.Cramer.incl k)) (strand_expand hb)
  obtain ⟨U,hu,hU⟩ := coaxes hr hn he hp (fun i j => by
    rw [hd i j,Polynomial.map_zero,zero_mul])
  exact ⟨_,U,hu,hp,hU⟩
end Cross
end
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
section
namespace Cross
open Cramer.Flux Filter
variable {ξ : k} {U V R₀ W : k[X]} {B₀ : Form k}

theorem axis_columns [Infinite k] {p : k[X]} {F : k[X][X]} {t : k[X]} {J : k → k → k[X]}
    (h : ∀s u i, p ∣ t*(Flux.plane s u B).coeff i-J s u*F.coeff i) (r : Fin 4) :
    ∃ x,∀i,p ∣ t*Aster71.Plane.Cramer.Flux.panel B i r - x*F.coeff i := by
  fin_cases r
  · exact ⟨_,h 0 0⟩
  · refine ⟨J 1 0-J 0 0, fun i => ?_⟩
    rw [←strand_coeff]
    change p ∣ t*(Flux.plane 1 0 B-Flux.plane 0 0 B).coeff i-_
    rw [coeff_sub]
    exact pair_sub (h 1 0 i) (h 0 0 i)
  · refine ⟨J 0 1-J 0 0, fun i => ?_⟩
    rw [←strand_coeff]
    change p ∣ t*(Flux.plane 0 1 B-Flux.plane 0 0 B).coeff i-_
    rw [coeff_sub]
    exact pair_sub (h 0 1 i) (h 0 0 i)
  · refine ⟨J 1 1-J 1 0-(J 0 1-J 0 0),fun i => ?_⟩
    rw [←strand_coeff]
    change p ∣ t*(Flux.plane 1 1 B-Flux.plane 1 0 B-Flux.plane 0 1 B+Flux.plane 0 0 B).coeff i-_
    rw [coeff_add,coeff_sub,coeff_sub,show ∀ a b c:k[X],a-b+c=a-(b-c) from fun a b c => by ring]
    exact pair_sub (pair_sub (h 1 1 i) (h 1 0 i)) (pair_sub (h 0 1 i) (h 0 0 i))

theorem flat [Infinite k] [CharP k 2130706433] (h : Firm Γ g S T I site value A B)
    (hc : Crossed ξ A B P Q) (hs : Small A B)
    (hU : BasisPair U V) (hW : BasisPair R₀ W) (hq : First.Sized 170 1 1 Q)
    (hb : BilinearFull ξ U V R₀ W B₀ Q)
    (hv : V≠0) (hw : W≠0) (hsep : Separated B₀) : Flat B := by
  obtain ⟨«Y»,s,t,hr⟩ := hc.regular
  let p := («X»-C ξ)^537785567
  let J := fun u v => applyTo «Y» u v Q
  have hg (u v : k) (i : ℕ) :
      p ∣ J s t*(Flux.plane u v B).coeff i - J u v*(Flux.plane s t B).coeff i := by
    have hf : ∀ᶠ y : k in cofinite, p ∣ (C (J s t)*Flux.plane u v B -
        C (J u v)*Flux.plane s t B).eval (C y) := by
      filter_upwards [align h hc hs] with y hy
      obtain ⟨a,b,ha⟩ := hy
      rw [eval_sub,eval_mul,eval_mul,eval_C,eval_C,plane_val,plane_val]
      have hh := separate_full hU hW hq hb hv hw hsep u v s t (C y) «Y»
      exact release ha.unit (convert_axis (ha.den u v) (ha.den s t)
        ((pow_dvd_pow _ (by decide : 537785567 ≤ 2130706433)).trans hh))
    have hi := (C_dvd_iff_dvd_coeff ..).mp (lift_samples hf) i
    rwa [coeff_sub,coeff_C_mul,coeff_C_mul] at hi
  intro i j r q
  obtain ⟨a,ha⟩ := axis_columns hg r
  obtain ⟨b,hb⟩ := axis_columns hg q
  have he : p ∣ (J s t * J s t) * blade B i j r q := wedge_out (ha i) (hb i) (ha j) (hb j)
  have hl : (J s t * J s t).eval ξ ≠ 0 := by rw [eval_mul];exact mul_ne_zero hr hr
  exact short_zero (release hl he) (hs.blade_size ..) (by decide)
end Cross
end
section
namespace Cross
open Filter
variable {ξ : k} {U V : k[X]}

theorem active_axis [Infinite k] [CharP k 2130706433] (h : Firm Γ g S T I site value A B)
    (hc : Crossed ξ A B P Q) (hs : Small A B) (r : Bool)
    (hp : ∀ y t : k,spot r (C y) 0 t P = spot r (C y) 1 t P)
    (hq : ∀ y t : k,spot r (C y) 0 t Q = spot r (C y) 1 t Q) : False := by
  obtain ⟨y,⟨a,b,hh⟩,hw⟩ := ((align h hc hs).and (pick_bend h r)).exists
  obtain ⟨t,ht⟩ := hw.exists
  have aux (F G : Form k)
      (he : spot r (C y) 0 t G=spot r (C y) 1 t G)
      (hm : ∀ s t, («X»-C ξ)^537785567 ∣ a*applyTo (C y) s t G - b*applyTo (C y) s t F)
      (hd : ∀ s t : k,(applyTo (C y) s t F).natDegree ≤ 1057296) :
      spot r (C y) 0 t F = spot r (C y) 1 t F := by
    have hv (s : k) : («X»-C ξ)^537785567 ∣ a*spot r (C y) s t G - b*spot r (C y) s t F := by
      cases r <;>apply hm
    have hx := dvd_sub (hv 1) (hv 0)
    rw [he,sub_sub_sub_cancel_left,←mul_sub] at hx
    have hr (s : k) : (spot r (C y) s t F).natDegree ≤ 1057296 := by cases r <;>apply hd
    exact sub_eq_zero.mp (short_zero (release hh.unit hx)
      ((natDegree_sub_le ..).trans (max_le (hr 0) (hr 1))) (by decide))
  apply ht
  unfold bend
  rw [aux A P (hp y t) hh.num (hs.num y),aux B Q (hq y t) hh.den (hs.den y),sub_self]

theorem gate_push (U V : k[X]) («Y» : k[X]) (s t : k) (P : Form k) :
    applyTo «Y» s t (gate U V P) =
      applyTo «Y» (if U=0 then 0 else s) (if V=0 then 0 else t) P := by
  suffices (applyTo «Y» s t).comp (gate U V) =
      applyTo «Y» (if U=0 then 0 else s) (if V=0 then 0 else t) from DFunLike.congr_fun this P
  refine MvPolynomial.ringHom_ext (fun _ => ?_) (fun i => ?_)
  · simp [applyTo,gate]
  · by_cases hu : U=0 <;> by_cases hv : V=0 <;>
      fin_cases i <;> simp [hu,hv,applyTo,gate]

theorem open_axes [Infinite k] [CharP k 2130706433] (h : Firm Γ g S T I site value A B)
    (hc : Crossed ξ A B (gate U V P) (gate U V Q)) (hs : Small A B) :
    U≠0 ∧ V≠0 ∧ Crossed ξ A B P Q := by
  have hu : U≠0 := by
    intro hz
    apply active_axis h hc hs false <;> intro y t <;> simp [spot,gate_push,hz]
  have hv : V≠0 := by
    intro hz
    apply active_axis h hc hs true <;> intro y t <;> simp [spot,gate_push,hz]
  have hid : gate U V = RingHom.id _ := by
    refine MvPolynomial.ringHom_ext (fun _ => ?_) (fun i => ?_)
    · simp [gate]
    · fin_cases i <;>simp [gate,hu,hv]
  rw [hid,RingHom.id_apply,RingHom.id_apply] at hc
  exact ⟨hu,hv,hc⟩
end Cross
end
end
end
section
set_option backward.isDefEq.respectTransparency false
section
open Polynomial LocalRow
open MvPolynomial (degreeOf)
open scoped Classical
variable {k K : Type} [Field k] [Field K]
variable {A B F G P Q : Form k} {m : Form k →+* K} {U V : K[X]} {a b : K}
local notation "mc" => MvPolynomial.C
local notation "mx" => MvPolynomial.X
set_option maxHeartbeats 1900000
set_option maxRecDepth 16000
section
namespace Meet
variable {d : K →+ K} {i j : Fin 4}

private theorem share (h : Sense m j d) {R : K[X]} {c : K}
    (hr : act d R = C c * R) (x : K) (hx : d x = 0) :
    d (R.eval x) = c * R.eval x := by
  rw [act_at h,hr,eval_mul,eval_C,hx,zero_mul,add_zero]

private theorem beam_pin (m:Form k →+* K) (i : Fin 4) (F G : Form k)
    {U:K[X]} (hu:U.natDegree=1) (s : k) :
    (beam m i F G U).eval (m (mc s)) =
      U.coeff 1 * (m (pin i s F) + ratio U*m (pin i s G)) := by
  simp only [beam_norm m i F G hu,normrow,eval_mul,eval_C,eval_add,pin_row]

theorem array_pin [CharP K 2130706433] (h : Positive m i F G U)
    (hu : U.natDegree=1) (hd : Sense m j d)
    (hj : ¬ (j=0 ∨ j=1)) (hji : j≠i)
    (hF:degreeOf j F ≤359) (hG:degreeOf j G ≤359) (hn : m F+ratio U*m G≠0)
    (s p : k) :
    (m F + ratio U*m G)*(m (pin j p (pin i s F)) + ratio U*m (pin j p (pin i s G))) =
      (m (pin i s F)+ratio U*m (pin i s G))*(m (pin j p F)+ratio U*m (pin j p G)) := by
  let R := beam m i F G U
  obtain ⟨c,hc⟩ := (h.2 j (not_or.mp hj).1 d hd).1
  change act d R=C c * R at hc
  have h₀ : R.eval (m (mx i)) = U.coeff 1*(m F+ratio U*m G) := by
    simp only [R,beam_norm m i F G hu,normrow,eval_mul,eval_C,eval_add,eval_row]
  let w := R.eval (m (mc s))/ R.eval (m (mx i))
  have h₁ : R.eval (m (mx i)) ≠ 0 := h₀.symm ▸ mul_ne_zero (one_ne hu) hn
  have hw : w * R.eval (m (mx i)) = R.eval (m (mc s)) := div_mul_cancel₀ _ h₁
  have hwd : d w = 0 := by
    have hx : d (m (mx i))=0 := by rw [hd.apply,MvPolynomial.pderiv_X_of_ne hji.symm,map_zero]
    have hy : d (m (mc s))=0 := by rw [hd.apply,MvPolynomial.pderiv_C,map_zero]
    have hb := hd.prod w (R.eval (m (mx i)))
    rw [hw,share hd hc _ hy,share hd hc _ hx,mul_left_comm w c,hw] at hb
    apply mul_right_cancel₀ h₁
    linear_combination -hb
  have h₃ : 1*m (pin i s F) + ratio U*m (pin i s G) = w*m F+(w*ratio U)*m G := by
    rw [h₀,beam_pin m i F G hu] at hw
    apply mul_left_cancel₀ (one_ne hu)
    linear_combination -hw
  have hr := lock h hu hj hd
  have hx (D : Form k) : degreeOf j (pin i s D) ≤ degreeOf j D := by
    simpa [hji] using pin_width i j s D
  have he := pin_four hd hd.one hr hwd (show d (w*ratio U)=0 by rw [hd.prod,hwd,hr];ring)
    ((hx _).trans hF) ((hx _).trans hG) hF hG h₃ p
  linear_combination (m F+ratio U*m G)*he-(m (pin j p F)+ratio U*m (pin j p G))*h₃

theorem pick_pair [Infinite k] (h : PoleRate m i F G U V a)
    (hu:U.natDegree=1) (hv:V.natDegree=1) :
    ∃ s t:k, (m (pin i s F)+ratio U*m (pin i s G))*(m (pin i t F)+ratio V*m (pin i t G)) -
      (m (pin i t F)+ratio U*m (pin i t G))*(m (pin i s F)+ratio V*m (pin i s G)) ≠ 0 := by
  let R := beam m i F G U
  let T := beam m i F G V
  obtain ⟨s,hs⟩ := avoid (m.comp mc) R h.pos.1
  let x := m (mc s)
  change R.eval x ≠ 0 at hs
  have hc : C (R.eval x)*T-C (T.eval x)*R ≠ 0 := by
    intro hz
    refine h.indep ⟨T.eval x / R.eval x, ?_⟩
    apply mul_left_cancel₀ (C_ne_zero.mpr hs)
    rw [←mul_assoc,←map_mul,mul_div_cancel₀ _ hs]
    exact sub_eq_zero.mp hz
  obtain ⟨t,ht⟩:=avoid (m.comp mc) _ hc
  refine ⟨s,t,fun hz=>ht ?_⟩
  simp only [R,T,x,RingHom.comp_apply,eval_sub,eval_mul,eval_C,
    beam_pin m i F G hu,beam_pin m i F G hv]
  linear_combination U.coeff 1*V.coeff 1*hz

end Meet

end
section
namespace Cross
variable {R S : Type} [CommRing R] [CommRing S]
def gem (P Q : Fin 4 → R) :=
  (P 0*Q 3 + P 3*Q 0 - P 1*Q 2 - P 2*Q 1)^2 -
   4*(P 0*P 3-P 1*P 2)*(Q 0*Q 3-Q 1*Q 2)

theorem gem_map (f : R →+* S) (P Q : Fin 4 → R) :
    f (gem P Q) = gem (f ∘ P) (f ∘ Q) := by
  simp [gem,map_ofNat]

theorem gem_smul (x y : R) (P Q : Fin 4 → R) :
    gem (fun i=>x*P i) (fun i=>y*Q i) = (x*y)^2 * gem P Q := by
  unfold gem
  ring

theorem gem_add (x y : R) (P Q : Fin 4 → R) :
    gem (fun i=>P i+x*Q i) (fun i=>P i+y*Q i) = (x-y)^2 * gem P Q := by
  unfold gem
  ring

def deck {W : Type} (x y u v : W) (P : W → W → R) : Fin 4 → R :=
  ![P x u,P y u,P x v,P y v]

theorem gem_deck {W : Type} (x y u v : W) (H J : W → R) (L M : W → R) :
    gem (deck x y u v (fun i j=>H i*J j)) (deck x y u v (fun i j=>L i*M j)) =
      ((H x*L y-H y*L x)*(M u*J v-M v*J u))^2 := by
  simp [gem,deck]
  ring

def gdet (P: Fin 4→R) := P 0*P 3-P 1*P 2
theorem gdet_map (φ:R→+*S) (M:Fin 4→R) : φ (gdet M)=gdet (φ ∘ M) := by simp [gdet]
theorem gdet_smul (a:R) (M:Fin 4→R) :
    gdet (fun i => a*M i)=a^2*gdet M := by unfold gdet; ring

private theorem both_roots {u v:K} {M N:Fin 4→K}
    (hu:gdet (fun i=>M i+u*N i)=0) (hv:gdet (fun i=>M i+v*N i)=0)
    (hg:gem M N≠0) (hne:u≠v) : gdet N≠0 := by
  intro hn
  have hl : M 0*N 3+M 3*N 0-M 1*N 2-M 2*N 1=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    unfold gdet at hu hv hn
    linear_combination hu-hv-(u^2-v^2)*hn
  apply hg
  unfold gem
  unfold gdet at hn
  rw [hl,hn]; ring

private theorem gdet_row {W:Type} {x y u v:W} {L H:W→K} {M:Fin 4→K}
    {a:K} (ha:a≠0)
    (h:(fun i=>a*M i) = deck x y u v (fun i j=>L i*H j)) : gdet M=0 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 ha)
  rw [←gdet_smul,h,mul_zero]
  simp [gdet,deck];ring

def pinned (F:Form k) (s t:k) := pin 3 t (pin 2 s F)
def discGrid (F G:Form k) (s t p q:k) :=
  gem (deck s t p q (pinned F)) (deck s t p q (pinned G)) * gdet (deck s t p q (pinned G))

theorem grid_free [CharP K 2130706433] [Infinite k] (hm : Function.Injective m)
    (hfrac : ∀c:K,∃ f g:Form k,m g≠0 ∧ c=m f/m g)
    (hF : degreeOf 2 F≤359 ∧ degreeOf 3 F≤359)
    (hG : degreeOf 2 G≤359 ∧ degreeOf 3 G≤359)
    (hu:U.natDegree=1) (hv:V.natDegree=1)
    (h : PoleRate m 2 F G U V a) (h' : PoleRate m 3 F G V U b)
    (h₁ : m F+Meet.ratio U*m G ≠ 0) (h₂ : m F+Meet.ratio V*m G ≠ 0) :
    ∃ s t p q : k, discGrid F G s t p q ≠ 0 := by
  obtain ⟨s,t,hs⟩ := Meet.pick_pair h hu hv
  obtain ⟨p,q,hp⟩ := Meet.pick_pair h' hv hu
  obtain ⟨d₂,hd₂⟩:=sense_exists hm hfrac 2
  obtain ⟨d₃,hd₃⟩:=sense_exists hm hfrac 3
  let L (r:K) (i : Fin 4) (x:k) := m (pin i x F)+r*m (pin i x G)
  let P := m ∘ deck s t p q (pinned F)
  let Q := m ∘ deck s t p q (pinned G)
  let u := Meet.ratio U
  let v := Meet.ratio V
  have hL : (fun i=> (m F+u*m G)*(P i+u*Q i)) =
      deck s t p q (fun x y=>L u 2 x*L u 3 y) := by
    have hx := Meet.array_pin h.pos hu hd₃ (by decide) (by decide) hF.2 hG.2 h₁
    funext i
    fin_cases i
    · exact hx s p
    · exact hx t p
    · exact hx s q
    · exact hx t q
  have hs₀ (x y:k) (W:Form k) : pin 2 x (pin 3 y W)=pinned W x y := by
    suffices (pin 2 x).comp (pin 3 y)=(pin 3 y).comp (pin 2 x) from
      DFunLike.congr_fun this W
    apply MvPolynomial.ringHom_ext
    · intro a; simp [pin]
    · intro i; fin_cases i <;> simp [pin]
  have hM : (fun i => (m F+v*m G)*(P i+v*Q i)) =
      deck s t p q (fun x y=>L v 2 x*L v 3 y) := by
    have hx := Meet.array_pin h'.pos hv hd₂ (by decide) (by decide) hF.1 hG.1 h₂
    simp only [hs₀] at hx
    have hy (x y:k) : (m F+v*m G)*(m (pinned F x y)+v*m (pinned G x y)) =
        L v 2 x*L v 3 y := (hx y x).trans (mul_comm ..)
    funext i
    fin_cases i
    · exact hy s p
    · exact hy t p
    · exact hy s q
    · exact hy t q
  have hx : gem P Q≠0 := by
    intro h₀
    have hg : gem (fun i=> (m F+u*m G)*(P i+u*Q i))
        (fun i=> (m F+v*m G)*(P i+v*Q i))=0 := by
      rw [gem_smul,gem_add,show gem P Q=0 from h₀,mul_zero,mul_zero]
    rw [hL,hM,gem_deck] at hg
    exact (pow_ne_zero 2 (mul_ne_zero hs hp)) hg
  have hne : u≠v := by
    intro huv
    change Meet.ratio U=Meet.ratio V at huv
    rw [huv,mul_comm,sub_self] at hs
    exact hs rfl
  have hy : gdet Q≠0:=both_roots (u:=u) (v:=v) (gdet_row h₁ hL) (gdet_row h₂ hM) hx hne
  refine ⟨s,t,p,q,fun hz=>?_⟩
  have h₀ := congrArg m hz
  rw [discGrid,map_mul,gem_map,gdet_map,map_zero] at h₀
  exact (mul_ne_zero hx hy) h₀

end Cross

end
section
namespace Cross
open Filter
def rawGrid (F G:Form k) (ξ y s t p q:k) :=
    gem (deck s t p q (fun i j => MvPolynomial.eval ![ξ,y,i,j] F))
        (deck s t p q (fun i j => MvPolynomial.eval ![ξ,y,i,j] G))

def rawLight (F G:Form k) (ξ y s t p q:k) :=
  rawGrid F G ξ y s t p q *
  gdet (deck s t p q (fun i j=>MvPolynomial.eval ![ξ,y,i,j] G))

def Lit (ξ:k) (F G:Form k) : Prop :=
  ∀ᶠ y:k in cofinite, ∃ s t p q:k, rawLight F G ξ y s t p q ≠ 0

private theorem bright_once [Infinite k] {s t p q:k} (h:discGrid F G s t p q ≠ 0) :
    ∃ ξ y:k, rawLight F G ξ y s t p q ≠ 0 := by
  obtain ⟨r,hr⟩ : ∃ r:Fin 4→k, MvPolynomial.eval r (discGrid F G s t p q) ≠ 0 := by
    by_contra! hz
    exact h (MvPolynomial.funext fun r=>by rw [hz,map_zero])
  have he (i j:k) (P:Form k) :
      MvPolynomial.eval r (pinned P i j) =
      MvPolynomial.eval ![r 0,r 1,i,j] P := by
    suffices ((MvPolynomial.eval r).comp (pin 3 j)).comp (pin 2 i) =
        MvPolynomial.eval ![r 0,r 1,i,j] from DFunLike.congr_fun this P
    apply MvPolynomial.ringHom_ext
    · intro a; simp [pin]
    · intro n; fin_cases n <;> simp [pin]
  refine ⟨r 0,r 1,?_⟩
  simpa [discGrid,rawLight,rawGrid,gem_map,gdet,gem,deck,he,map_ofNat] using hr

private theorem run_light (x y i j : k[X]) (r:k) (P:Form k) :
    (MvPolynomial.eval₂Hom C ![x,y,i,j] P).eval r =
      MvPolynomial.eval ![x.eval r,y.eval r,i.eval r,j.eval r] P := by
  suffices (evalRingHom r).comp (MvPolynomial.eval₂Hom C ![x,y,i,j])=
      MvPolynomial.eval ![x.eval r,y.eval r,i.eval r,j.eval r] from DFunLike.congr_fun this P
  apply MvPolynomial.ringHom_ext
  · intro a; simp
  · intro n; fin_cases n <;> simp

private theorem brighten (x y i j u v:k[X]) (r:k)
    (h:rawLight F G (x.eval r) (y.eval r) (i.eval r) (j.eval r) (u.eval r) (v.eval r) ≠ 0) :
    ∀ᶠ z:k in cofinite,
      rawLight F G (x.eval z) (y.eval z) (i.eval z) (j.eval z) (u.eval z) (v.eval z) ≠ 0 := by
  let L (P:Form k) (m n:k[X]) := MvPolynomial.eval₂Hom C ![x,y,m,n] P
  let T := gem (deck i j u v (L F)) (deck i j u v (L G))*gdet (deck i j u v (L G))
  have ht (w:k) : T.eval w =
      rawLight F G (x.eval w) (y.eval w) (i.eval w) (j.eval w) (u.eval w) (v.eval w) := by
    change evalRingHom w T=_
    have hv (P:Form k) : evalRingHom w ∘ deck i j u v (L P) =
        deck (i.eval w) (j.eval w) (u.eval w) (v.eval w) (fun a b=>MvPolynomial.eval ![x.eval w,y.eval w,a,b] P) := by
      funext t;fin_cases t <;> exact run_light ..
    unfold T
    rw [map_mul,gem_map,gdet_map,hv,hv]
    rfl
  have hn : T≠0 := fun e=>h (by rw [←ht,e,eval_zero])
  rw [eventually_cofinite]
  exact T.roots.toFinset.finite_toSet.subset (fun z hz =>
    Multiset.mem_toFinset.mpr ((mem_roots hn).mpr ((ht z).trans (not_not.mp hz))))

theorem shines [Infinite k] (h:∃s t p q:k,discGrid F G s t p q≠0) :
    ∀ᶠ ξ:k in cofinite, Lit ξ F G := by
  obtain ⟨s,t,p,q,hd⟩:=h
  obtain ⟨x,y,hx⟩:=bright_once hd
  have hv : ∀ᶠ z:k in cofinite, rawLight F G z y s t p q ≠ 0 := by
    simpa only [eval_C,eval_X] using brighten (F:=F) (G:=G) «X» (C y) (C s) (C t) (C p) (C q)
      x (by simpa using hx)
  filter_upwards [hv] with z hz
  have hw : ∀ᶠ a:k in cofinite, rawLight F G z a s t p q ≠ 0 := by
    simpa only [eval_C,eval_X] using brighten (F:=F) (G:=G) (C z) «X» (C s) (C t) (C p) (C q)
      y (by simpa using hz)
  exact hw.mono (fun b hb=>⟨_,_,_,_,hb⟩)

private theorem slide {P:k[X]} (h:P≠0) (a:k) :
    ∀ᶠ z:k in cofinite, P.eval (a+z) ≠ 0 := by
  rw [eventually_cofinite]
  have ht : Function.Injective (fun z:k=>a+z) := fun _ _ h=>add_left_cancel h
  exact (P.roots.toFinset.finite_toSet.preimage ht.injOn).subset fun z hz=>
    Multiset.mem_toFinset.mpr ((mem_roots h).mpr (not_not.mp hz))

theorem Lit.grid [Infinite k] {ξ:k} (h:Lit ξ F G) {R S:k[X]} (hr:R≠0) (hs:S≠0) :
    ∀ᶠ y:k in cofinite, ∃ s t p q:k, R.eval s≠0 ∧ R.eval t≠0 ∧ S.eval p≠0 ∧ S.eval q≠0 ∧
      rawLight F G ξ y s t p q ≠ 0 := by
  apply h.mono
  intro y hy
  obtain ⟨s,t,p,q,hg⟩:=hy
  have ht : ∀ᶠ z:k in cofinite, rawLight F G ξ y (s+z) (t+z) (p+z) (q+z) ≠ 0 := by
    have hz := brighten (F:=F) (G:=G) (C ξ) (C y) (C s+«X») (C t+«X») (C p+«X») (C q+«X») 0
    simp only [eval_add,eval_C,eval_X,add_zero] at hz
    exact hz hg
  obtain ⟨z,h₁,h₂,h₃,h₄,h₅⟩:=((slide hr s).and ((slide hr t).and
      ((slide hs p).and ((slide hs q).and ht)))).exists
  exact ⟨s+z,t+z,p+z,q+z,h₁,h₂,h₃,h₄,h₅⟩

end Cross

end
section
namespace Cross
open Filter
variable {ξ : k} {R S T «Z»:k[X]}

private theorem rawsample (ξ y i j:k) (D:Form k) :
    (First.sample i j (C y) D).eval ξ = MvPolynomial.eval ![ξ,y,i,j] D := by
  suffices (evalRingHom ξ).comp (First.sample i j (C y)) =
      MvPolynomial.eval ![ξ,y,i,j] from DFunLike.congr_fun this D
  apply MvPolynomial.ringHom_ext
  · intro a;simp [First.sample]
  · intro n;fin_cases n <;>simp [First.sample]

private theorem fullsample (h:BilinearFull ξ R S T «Z» F A)
    (y i j:k) (hi:R.eval i≠0) (hj:T.eval j≠0) :
    MvPolynomial.eval ![ξ,y,i,j] F =
      R.eval i * T.eval j * MvPolynomial.eval ![ξ,y,S.eval i/R.eval i,«Z».eval j/T.eval j] A := by
  obtain ⟨w,hw⟩:=h i j (C y) hi hj
  have he:=congrArg (eval ξ) hw
  rw [eval_sub,eval_mul,eval_C,eval_mul,eval_pow,eval_sub,eval_X,eval_C,sub_self,zero_pow
    (by decide : 2130706433 ≠ 0),zero_mul,rawsample,rawsample] at he
  exact sub_eq_zero.mp he

private theorem gem_rows {D:Type} [CommRing D] (a b c d:D) (P Q:Fin 4 → D) :
    let w : Fin 4 → D := ![a*c,b*c,a*d,b*d]
    gem (fun i=>w i *P i) (fun i=>w i*Q i) = (a*b*c*d)^2 * gem P Q := by
  simp [gem]
  ring

private theorem determinant_rows {D:Type} [CommRing D] (a b c d:D) (P:Fin 4→D) :
    let w : Fin 4 → D := ![a*c,b*c,a*d,b*d]
    gdet (fun i=>w i *P i) = (a*b*c*d) * gdet P := by
  simp [gdet]
  ring

theorem Lit.pass [Infinite k] (h:Lit ξ F G) (hr:R≠0) (ht:T≠0)
    (ha:BilinearFull ξ R S T «Z» F A) (hb:BilinearFull ξ R S T «Z» G B) :
    Lit ξ A B := by
  apply (h.grid hr ht).mono
  intro y hy
  obtain ⟨s,t,p,q,h₁,h₂,h₃,h₄,hg⟩:=hy
  let r (i:k):=S.eval i/R.eval i
  let z (j:k):=«Z».eval j/T.eval j
  let w : Fin 4 → k := ![R.eval s*T.eval p,R.eval t*T.eval p,R.eval s*T.eval q,R.eval t*T.eval q]
  have hu (F A:Form k) (he:BilinearFull ξ R S T «Z» F A) :
      deck s t p q (fun i j=>MvPolynomial.eval ![ξ,y,i,j] F) =
      (fun i=>w i*deck (r s) (r t) (z p) (z q) (fun i j=>MvPolynomial.eval ![ξ,y,i,j] A) i) := by
    funext i
    fin_cases i
    · exact fullsample he y s p h₁ h₃
    · exact fullsample he y t p h₂ h₃
    · exact fullsample he y s q h₁ h₄
    · exact fullsample he y t q h₂ h₄
  refine ⟨r s,r t,z p,z q,fun he=>hg ?_⟩
  rw [rawLight,rawGrid,hu F A ha,hu G B hb,gem_rows,determinant_rows]
  rw [rawLight,rawGrid] at he
  rw [mul_mul_mul_comm,he,mul_zero]

end Cross

end
end
section
open Polynomial Vertical FormalFlow Filter
open MvPolynomial (degreeOf eval₂Hom pderiv)
variable {k : Type} [Field k]
variable {P Q : Form k} {H : MvPolynomial (Fin 4) k[X]}
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
def StrongPair (P A B : Form k) : Prop :=
  ∀ᶠ ξ : k in cofinite, ∃ U V R W : k[X], ∃ A₀ B₀ : Form k,
    BasisPair U V ∧ BasisPair R W ∧
    (First.Sized 170 1 1 A₀ ∧ BilinearFull ξ U V R W A A₀) ∧
    (First.Sized 170 1 1 B₀ ∧ BilinearFull ξ U V R W B B₀) ∧
    ((pack 2 P).coeff 3 ≠ 0 → V ≠ 0 → W ≠ 0 → Cross.Lit ξ A₀ B₀ ∧ ∃ a b c d : k[X],
        Meet.Deep.Track ξ a b c d A₀ B₀)

theorem strong_entry [Infinite k] [CharP k 2130706433]
    (h : Setup P Q H) (hw : Quad.Compressed P Q) (hP : degreeOf 2 P≤3)
    (σ : k →+* k) (hσ : ∀ z : k, σ z ^ 2130706433 = z)
    (ha : Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H))
    {T : Type} [CommRing T] [IsDomain T] {φ : Form k →+* T} {u : T}
    (hn : (physicalF σ P Q).map φ≠0) (hf : ((physicalF σ P Q).map φ).eval u=0)
    (hg : ((physicalG σ P Q H).map φ).eval u≠0) :
    ∃ L, Carrier (physicalF σ P Q) (physicalG σ P Q H) L ∧ StrongPair P (pair L).1 (pair L).2 := by
  obtain ⟨L,hL⟩ := (full_cut h σ hσ ha).light hn hf hg
  obtain ⟨E,hE,hI,hC,m,τ,x,hi,hfrac,hτ,hξ,hy,ht,-,hm,hf',hg',hd,he⟩ := hL.generic σ hn hf hg
  obtain ⟨c,hs⟩ := gather h σ hσ ha m hi τ hτ hξ hy ht hm hf' hg'
  obtain ⟨hr,ht'⟩ := balanced hw σ hσ hi ht c hs hL hd he
  obtain ⟨hu,hv⟩ := dimensions h σ hL (by intro e;rw [e,Polynomial.map_zero] at hn;contradiction)
  refine ⟨L,hL,?_⟩
  have hex : ∀ᶠ ξ : k in cofinite, (pack 2 P).coeff 3 ≠ 0 → Cross.Lit ξ (pair L).1 (pair L).2 := by
    by_cases hc : (pack 2 P).coeff 3 ≠ 0
    · obtain ⟨hd₁,hd₂,hd₃⟩ := c.packed_sides hi hP hc
      obtain ⟨U',V',hu',hv',hne,hx,hx₀,a,b,hab,h₂,h₃,hw₂,hw₃⟩ := trajectory hw σ hσ hi ht c hs hL hd he hfrac hd₁ hd₂ hd₃
      have hn₁ := Meet.eval_linear he hu'
      have hn₂ := Meet.eval_linear he hv'
      rw [←hx] at hn₂
      have hwv := mul_ne_zero hx₀ hd
      have hn₃ := right_ne_zero_of_mul (hn₁.symm ▸ hwv)
      have hn₄ := right_ne_zero_of_mul (hn₂.symm ▸ hwv)
      have hgrid := Cross.grid_free hi hfrac hu.2 hv.2 hu' hv' h₂ h₃ hn₃ hn₄
      exact (Cross.shines hgrid).mono (fun x h _=>h)
    exact Filter.Eventually.of_forall fun ξ h=>(hc h).elim
  filter_upwards [hex] with ξ hξ'
  obtain ⟨U,V,R,W,hU,hR,⟨A₀,hA⟩,⟨B₀,hB⟩⟩ := two_axes_full hi hu hv hr ht' ξ
  refine ⟨U,V,R,W,A₀,B₀,hU,hR,hA,hB,?_⟩
  intro hc hV hW
  refine ⟨(hξ' hc).pass hU.1 hR.1 hA.2 hB.2,?_⟩
  obtain ⟨hd₁,hd₂,hd₃⟩ := c.packed_sides hi hP hc
  obtain ⟨U',V',hu',hv',hne,hx,hx₀,a,b,hab,h₂,h₃,hw₂,hw₃⟩ := trajectory hw σ hσ hi ht c hs hL hd he hfrac hd₁ hd₂ hd₃
  exact Meet.Deep.junction hi hfrac hu hv hu' hv' (Meet.ratio_ne hu' hv' hne)
    hd he hx hx₀ hab h₂ h₃ hU hV hR hW hA.1 hB.1 hA.2 hB.2

end
end
section
set_option backward.isDefEq.respectTransparency true
open Polynomial Finset Cramer Euler.Simple
open MvPolynomial (degreeOf)
open scoped Classical
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
namespace Cross
variable {D : Type} [CommRing D]
variable {a b c d e f g h u v w z : D} {H J : Fin 4 → D}

def spinL (W : Fin 4 → Fin 4 → D) (s : D) := (W 0 3+W 1 2)+2*W 1 3*s
def spinM (W : Fin 4 → Fin 4 → D) (s : D) := -(2*W 0 2)-(W 0 3+W 1 2)*s
def spinN (W : Fin 4 → Fin 4 → D) (t : D) := (W 1 2-W 0 3)-2*W 2 3*t
def spinF (W : Fin 4 → Fin 4 → D) (t : D) := 2*W 0 1+(W 0 3-W 1 2)*t

def horizontal (W : Fin 4 → Fin 4 → D) (s t : D) (G : Fin 4 → D) :=
  ray G (spinL W s) (spinM W s) 1 t + ray G 1 s (spinN W t) (spinF W t)

def vertical (W : Fin 4 → Fin 4 → D) (s t : D) (G : Fin 4 → D) :=
  ray G (spinL W s) (spinM W s) (spinN W t) (spinF W t)

theorem parts {W : Fin 4 → Fin 4 → D} {r : D}
    (hw : ∀ i j, W i j = r*biv a b c d e f g h i j) (s t : D) :
    let x := 2*r*(c*h-d*g)*(a*s-b)
    let y := 2*r*(a*f-b*e)*(c*t-d)
    spinL W s=x*a ∧ spinM W s=x*b ∧ spinN W t=y*c ∧ spinF W t=y*d := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩ <;>
    simp [spinL,spinM,spinN,spinF,hw,biv,minor,ul,vl] <;> ring

theorem Bases.vertical_zero (t : Bases a b c d e f g h u v w z)
    (hH : ann a b c d e f g h H) (hJ : ann a b c d e f g h J)
    {G : Fin 4 → D} (hG : ray G a b c d=0) (s p : D) :
    vertical (minor H J) s p G=0 := by
  obtain ⟨r,hr⟩ := t.image hH hJ
  obtain ⟨hl,hm,hn,hf⟩ := parts hr s p
  have step (x y : D) : ray G (x*a) (x*b) (y*c) (y*d) = 0 := by
    unfold ray at hG ⊢
    linear_combination (x*y)*hG
  unfold vertical
  rw [hl,hm,hn,hf]
  exact step _ _

theorem Bases.horizontal_zero (t : Bases a b c d e f g h u v w z)
    (hH : ann a b c d e f g h H) (hJ : ann a b c d e f g h J)
    {G : Fin 4 → D} (hG : ann a b c d e f g h G) (s p : D) :
    horizontal (minor H J) s p G=0 := by
  obtain ⟨r,hr⟩ := t.image hH hJ
  obtain ⟨hl,hm,hn,hf⟩ := parts hr s p
  have hx : ray G 1 s c d = (a*s-b)*ray G u v c d := by
    have he : (a*v-b*u)*ray G 1 s c d = (a*s-b)*ray G u v c d + (v-u*s)*ray G a b c d := by
      unfold ray;ring
    rwa [t.x,hG.1,one_mul,mul_zero,add_zero] at he
  have hy : ray G a b 1 p = (c*p-d)*ray G a b w z := by
    have he : (c*z-d*w)*ray G a b 1 p = (c*p-d)*ray G a b w z + (z-w*p)*ray G a b c d := by
      unfold ray;ring
    rwa [t.y,hG.1,one_mul,mul_zero,add_zero] at he
  have hxy (x y : D) : ray G (x*a) (x*b) 1 p + ray G 1 s (y*c) (y*d) =
      x*ray G a b 1 p + y*ray G 1 s c d := by unfold ray; ring
  unfold horizontal
  rw [hl,hm,hn,hf,hxy,hx,hy]
  linear_combination 2*r*(a*s-b)*(c*p-d)*(pinch t hG.1 hG.2)

end Cross
end
section
variable {k K : Type} [Field k] [Field K]
variable {A B P Q β R : Form k}
variable {α : Type} {Γ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k} {δ d e H N : ℕ} {μ : α → ℕ}
local notation "mc" => MvPolynomial.C
set_option maxHeartbeats 330000
set_option maxRecDepth 20000
namespace Cross
open Cramer.Flux
variable {D : Type} [CommRing D]
variable {a b c l m f u v : k[X]} {ξ : k}

theorem ray_map {W : Type} [CommRing W] (φ : W →+* D) (F : Fin 4 → W) (p q r s : W) :
    φ (ray F p q r s)=ray (φ ∘ F) (φ p) (φ q) (φ r) (φ s) := by simp only [ray,map_add,map_mul,Function.comp_apply]

theorem Ties.center (h : Ties ξ a b c l m f u v A B) (φ : k[X] →+* D)
    (hz : φ ((«X»-C ξ)^537785567) = 0) :
    ∃ i j r s, Bases (φ a) (φ b) (φ c) (φ l) (φ m) (φ f) (φ u) (φ v) i j r s ∧
      (∀ t : ℕ, ray (φ ∘ Aster71.Plane.Cramer.Flux.panel A t) (φ a) (φ b) (φ c) (φ l)=0) ∧
      (∀ t : ℕ, ann (φ a) (φ b) (φ c) (φ l) (φ m) (φ f) (φ u) (φ v) (φ ∘ Aster71.Plane.Cramer.Flux.panel B t)) := by
  have unit (p : k[X]) (hp : p.eval ξ≠0) : IsUnit (φ p) := by
    have hr : IsCoprime («X»-C ξ) p :=
      (irreducible_of_degree_eq_one (degree_X_sub_C ξ)).coprime_iff_not_dvd.mpr
        (fun h => hp (dvd_iff_isRoot.mp h))
    have hw : IsCoprime (φ ((«X»-C ξ)^537785567)) (φ p) := hr.pow_left.map φ
    rwa [hz,isCoprime_zero_left] at hw
  have vanish {p : k[X]} (he : («X»-C ξ)^537785567 ∣ p) : φ p=0 := by
    obtain ⟨w,hw⟩ := he
    rw [hw,map_mul,hz,zero_mul]
  obtain ⟨i,j,hx⟩ := orient (Or.imp (unit a) (unit b) h.left)
  obtain ⟨r,s,hy⟩ := orient (Or.imp (unit c) (unit l) h.right)
  refine ⟨i,j,r,s,⟨hx,hy,?_⟩,?_,?_⟩
  · rcases h.fresh with hh|hh
    · left
      simpa only [map_sub,map_mul] using unit (a*f-b*m) (by rw [eval_sub,eval_mul,eval_mul];exact hh)
    · right
      simpa only [map_sub,map_mul] using unit (c*v-l*u) (by rw [eval_sub,eval_mul,eval_mul];exact hh)
  · intro t
    simpa only [ray_map] using vanish (h.first t)
  · intro t
    exact ⟨by simpa only [ray_map] using vanish (h.second t),
      by simpa only [map_add,ray_map] using vanish (h.third t)⟩

end Cross
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
namespace Cross
variable {D : Type} [CommRing D]
variable {a b c d e f g h u v w z : D} {H J : Fin 4 → D}

def send {«Y» : Type} [CommRing «Y»] (φ : D →+* «Y») (W : Fin 4 → Fin 4 → D) :=
  fun i j => φ (W i j)

theorem send_h {«Y» : Type} [CommRing «Y»] (φ : D →+* «Y») (W : Fin 4 → Fin 4 → D)
    (s t : D) (G : Fin 4 → D) :
    φ (horizontal W s t G) = horizontal (send φ W) (φ s) (φ t) (φ ∘ G) := by
  simp only [horizontal,map_add,ray_map,spinL,spinM,spinN,spinF,map_one,map_ofNat,map_add,
    map_mul,map_sub,map_neg,send]

theorem send_v {«Y» : Type} [CommRing «Y»] (φ : D →+* «Y») (W : Fin 4 → Fin 4 → D)
    (s t : D) (G : Fin 4 → D) :
    φ (vertical W s t G) = vertical (send φ W) (φ s) (φ t) (φ ∘ G) := by
  simp only [vertical,ray_map,spinL,spinM,spinN,spinF,map_ofNat,map_add,map_mul,map_sub,map_neg,send]

theorem scaled (W T : Fin 4 → Fin 4 → D) (x : D) (he : ∀ i j, W i j = x*T i j)
    (s t : D) (G : Fin 4 → D) :
    horizontal W s t G = x*horizontal T s t G ∧
    vertical W s t G = x^2*vertical T s t G := by
  have h₁ : spinL W s = x * spinL T s := by simp only [spinL,he];ring
  have h₂ : spinM W s = x * spinM T s := by simp only [spinM,he];ring
  have h₃ : spinN W t = x * spinN T t := by simp only [spinN,he];ring
  have h₄ : spinF W t = x * spinF T t := by simp only [spinF,he];ring
  simp only [horizontal,vertical,h₁,h₂,h₃,h₄,ray]
  constructor <;> ring

end Cross
end
section
variable {k K : Type} [Field k] [Field K]
variable {A B P Q β R : Form k}
variable {α : Type} {Γ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k} {δ d e H N : ℕ} {μ : α → ℕ}
local notation "mc" => MvPolynomial.C
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
namespace Cross
open Cramer.Flux

theorem spin_bounds (W : Fin 4 → Fin 4 → K[X]) (s t : K[X]) {w : ℕ}
    (hw : ∀i j,(W i j).natDegree≤w) (hs : s.natDegree=0) (ht : t.natDegree=0) :
    (spinL W s).natDegree≤w ∧ (spinM W s).natDegree≤w ∧
    (spinN W t).natDegree≤w ∧ (spinF W t).natDegree≤w := by
  have sub {a b : K[X]} (ha : a.natDegree≤w) (hb : b.natDegree≤w) :
      (a-b).natDegree≤w := (natDegree_sub_le ..).trans (max_le ha hb)
  have add {a b : K[X]} (ha : a.natDegree≤w) (hb : b.natDegree≤w) :
      (a+b).natDegree≤w := (natDegree_add_le ..).trans (max_le ha hb)
  have mul {a b : K[X]} (ha : a.natDegree≤w) (hb : b.natDegree=0) :
      (a*b).natDegree≤w := (natDegree_mul_le ..).trans (by rw [hb,add_zero];exact ha)
  have dbl (i j) : (2*W i j).natDegree ≤ w := by
    rw [mul_comm]
    exact mul (hw i j) (natDegree_ofNat _)
  refine ⟨add (add (hw ..) (hw ..)) (mul (dbl ..) hs), sub ?_ (mul (add (hw ..) (hw ..)) hs),
    sub (sub (hw ..) (hw ..)) (mul (dbl ..) ht),
    add (dbl ..) (mul (sub (hw ..) (hw ..)) ht)⟩
  rw [natDegree_neg]
  exact dbl ..

theorem ray_bound (G : Fin 4 → K[X]) {x y z : ℕ} {a b c d : K[X]}
    (hg : ∀ i,(G i).natDegree≤z) (ha : a.natDegree≤x) (hb : b.natDegree≤x)
    (hc : c.natDegree≤y) (hd : d.natDegree≤y) :
    (ray G a b c d).natDegree ≤ x+y+z := by
  have term {p q : K[X]} (hp : p.natDegree≤x) (hq : q.natDegree≤y) (i) :
      (p*q*G i).natDegree≤x+y+z :=
    (natDegree_mul_le ..).trans (Nat.add_le_add ((natDegree_mul_le ..).trans (Nat.add_le_add hp hq)) (hg i))
  unfold ray
  exact (natDegree_add_le ..).trans (max_le
    ((natDegree_add_le ..).trans (max_le
      ((natDegree_add_le ..).trans (max_le (term ha hc _) (term hb hc _))) (term ha hd _))) (term hb hd _))

theorem cost (W : Fin 4 → Fin 4 → K[X]) (G : Fin 4 → K[X]) (s t : K[X])
    (hw : ∀i j,(W i j).natDegree≤2114592) (hg : ∀ i,(G i).natDegree≤1057296)
    (hs : s.natDegree=0) (ht : t.natDegree=0) :
    (horizontal W s t G).natDegree≤3171888 ∧ (vertical W s t G).natDegree≤5286480 := by
  obtain ⟨hl,hm,hn,hf⟩ := spin_bounds W s t hw hs ht
  exact ⟨(natDegree_add_le ..).trans (max_le
    (ray_bound G hg hl hm natDegree_one.le ht.le) (ray_bound G hg natDegree_one.le hs.le hn hf)),
    ray_bound G hg hl hm hn hf⟩
end Cross
end
section
set_option maxHeartbeats 260000
set_option maxRecDepth 20000
namespace Cross
open Cramer.Flux
variable {D : Type} [CommRing D]
variable {a b c l m f u v : k[X]} {ξ : k}
theorem Ties.alike [Infinite k] (h : Ties ξ a b c l m f u v A B)
    (hs : Small A B) : Alike B := by
  intro i j r s p q t w
  let «Z» := («X»-C ξ)^537785567
  let φ := Ideal.Quotient.mk (Ideal.span ({«Z»}:Set k[X]))
  have hz : φ «Z»=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dvd_rfl)
  obtain ⟨x,y,z,n,ht,_,ha⟩ := h.center φ hz
  have hh := ht.paired (ha i) (ha j) (ha r) (ha s) p q t w
  apply sub_eq_zero.mp
  have hl : «Z» ∣ blade B i j p q*blade B r s t w-blade B i j t w*blade B r s p q := by
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change φ _ = 0
    rw [map_sub,map_mul,map_mul,blade_map,blade_map,blade_map,blade_map,hh,sub_self]
  have hd := hs.blade_size
  exact short_zero hl ((natDegree_sub_le ..).trans (max_le
    ((natDegree_mul_le ..).trans (Nat.add_le_add (hd ..) (hd ..)))
    ((natDegree_mul_le ..).trans (Nat.add_le_add (hd ..) (hd ..))))) (by decide)
end Cross
end
end
end
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cramer.Flux
section
open Polynomial Filter
open scoped Classical
section
open Tensor Koala29.Contact.Syl Finset
variable {K : Type} [Field K] {P Q : K[X][X]} {e i j u t w : ℕ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
private def wedge (w t i : ℕ) :=
  (w+w-i) + if w+w ≤ i ∧ i < w+t then 1 else 0

private theorem step_sum (n b : ℕ) (hb : b≤n) :
    (∑ i : Fin n, if i.val < b then 1 else 0 : ℕ) = b := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [Fin.sum_univ_add]
  simp [Fin.val_natAdd,Fin.val_castAdd]

private theorem wedge_sum (h : w<t) (ht : t≤e) :
    cone (e+e) (w+w) + (t-w) = ∑ i:Fin (e+e), wedge w t i.val := by
  have hh (i : Fin (e+e)) :
      wedge w t i.val + (if i.val < w+w then 1 else 0) =
      (w+w-i.val) + (if i.val < w+t then 1 else 0) := by
    unfold wedge
    split_ifs <;> omega
  have hsum := Finset.sum_congr (s₁:=univ) rfl (fun i _ => hh i)
  rw [sum_add_distrib,sum_add_distrib,step_sum _ _ (by omega),step_sum _ _ (by omega)] at hsum
  unfold cone
  omega

private theorem wedge_entry (hR : Koala29.Contact.Syl.ordinary Q (w)) (hP : Koala29.Contact.Syl.ordinary P w)
    (uR : vertical_order Q (t)) (uP : vertical_order P t)
    (i j : Fin (e+e)) :
    («X» : K[X])^(wedge w t i.val-credit e e (w) w j) ∣ sylvester Q P e e i j := by
  unfold wedge
  split
  · rename_i hu
    rw [Nat.sub_eq_zero_of_le hu.1,zero_add]
    by_cases h : credit e e (w) w j ≠ 0
    · rw [Nat.sub_eq_zero_of_le (by omega),pow_zero]
      exact one_dvd _
    rw [not_not.mp h,Nat.sub_zero,pow_one]
    induction j using Fin.addCases with
    | left j =>
      simp only [sylvester,Matrix.of_apply,credit,Fin.addCases_left] at h ⊢
      split
      · rename_i hc
        exact uP _ (by omega)
      · exact dvd_zero _
    | right j =>
      simp only [sylvester,Matrix.of_apply,credit,Fin.addCases_right] at h ⊢
      split
      · rename_i hc
        exact uR _ (by omega)
      · exact dvd_zero _
  · rw [add_zero]
    exact entry hR hP i j

theorem order_vertical (hw : w≤t) (ht : t≤e) (hR : Koala29.Contact.Syl.ordinary Q (w)) (hP : Koala29.Contact.Syl.ordinary P w)
    (uR : vertical_order Q (t)) (uP : vertical_order P t) :
    («X» : K[X])^((w)*w+(t-w)) ∣ resultant Q P e e := by
  rcases hw.eq_or_lt with rfl | h
  · rw [Nat.sub_self,add_zero]
    exact order_resultant (by omega) hR hP
  rw [resultant,Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  let a (i : Fin (e+e)) := wedge w t (σ i).val-credit e e (w) w i
  have hsum : cone (e+e) (w+w) + (t-w) ≤
      (∑ i : Fin (e+e), a i) + (cone e (w) + cone e w) := by
    rw [wedge_sum h ht,← credit_sum,← Finset.sum_add_distrib]
    rw [← Equiv.sum_comp σ]
    exact Finset.sum_le_sum fun i _ => by dsimp only [a]; omega
  have hd : (w)*w+(t-w) ≤ ∑ i : Fin (e+e), a i := by
    have hl := cone_le (e:=e) (r:=w) (q:=e) (d:=w) (by omega)
    omega
  refine dvd_trans (pow_dvd_pow _ hd) ?_
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => wedge_entry hR hP uR uP (σ i) i)


private def rise (a i : ℕ) : ℕ :=
  (a-i) + (if a≤ i+2 ∧ i≤a+2 then 1 else 0) + if i=a then 1 else 0

private def tilt (a j : ℕ) : ℕ :=
  (a-j) + if j=a then 1 else 0

private def shift (e w : ℕ) (j : Fin (e+e)) : ℕ :=
  j.addCases (fun i => tilt (w) i.val) (fun i => tilt w i.val)

private theorem rise_entry (hp : heavy P w) (h : j≤ i) (u : ℕ) :
    («X» : K[X])^(rise (u+w) i - tilt u j) ∣ P.coeff (i-j) := by
  obtain ⟨h₀,h₁,h₂⟩ := hp
  by_cases h' : i-j+1=w
  · rw [show i-j=w-1 by omega]
    refine dvd_trans (pow_dvd_pow _ ?_) h₂
    unfold rise tilt
    split_ifs <;> omega
  by_cases h'' : w≤ i-j ∧ i-j<w+2
  · have ht := h₁ _ h''.2
    rw [← pow_one «X»] at ht
    refine dvd_trans (pow_dvd_pow _ ?_) ht
    unfold rise tilt
    split_ifs <;> omega
  refine dvd_trans (pow_dvd_pow _ ?_) (h₀ _)
  unfold rise tilt
  split_ifs <;> omega

private theorem syl_heavy (hq : heavy Q (w)) (hp : heavy P w) (i j : Fin (e+e)) :
    («X» : K[X])^(rise (w+w) i.val - shift e w j) ∣ sylvester Q P e e i j := by
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester,Matrix.of_apply,shift,Fin.addCases_left]
    split
    · rename_i h
      exact rise_entry hp h.1 _
    · exact dvd_zero _
  | right j =>
    simp only [sylvester,Matrix.of_apply,shift,Fin.addCases_right]
    rw [add_comm (w) w]
    split
    · rename_i h
      exact rise_entry hq h.1 _
    · exact dvd_zero _

private theorem spike (a n : ℕ) (ha : a<n) :
    ∑ i : Fin n, (if i.val=a then 1 else 0 : ℕ) = 1 := by
  have h (i : Fin n) : (i.val=a) = (i=⟨a,ha⟩) := by simp [Fin.ext_iff]
  simp_rw [h]
  simp

private theorem shift_sum (hw : w<e) :
    ∑ j : Fin (e+e), shift e w j = cone e (w) + cone e w + 2 := by
  rw [Fin.sum_univ_add]
  simp only [shift,Fin.addCases_left,Fin.addCases_right,tilt,sum_add_distrib,
    spike _ _ hw,spike _ _ (show w<e by omega),cone]
  omega

private theorem steps (n b : ℕ) (hb : b≤n) :
    (∑ i : Fin n, if i.val<b then 1 else 0 : ℕ) = b := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [Fin.sum_univ_add]
  simp [Fin.val_natAdd,Fin.val_castAdd]

private theorem rise_sum (a n : ℕ) (ha : 2≤a) (hb : a+2<n) :
    ∑ i : Fin n, rise a i.val = cone n a + 6 := by
  have hh (i : Fin n) : rise a i.val + (if i.val<a-2 then 1 else 0) =
      a-i.val + (if i.val<a+3 then 1 else 0) + if i.val=a then 1 else 0 := by
    unfold rise
    split_ifs <;> omega
  have ht := sum_congr (s₁:=univ) rfl (fun i _ => hh i)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,spike _ _ (by omega),
    steps _ _ (by omega),steps _ _ (by omega)] at ht
  unfold cone
  omega

theorem order_heavy (hw : 1≤w) (he : w+2≤e) (hq : heavy Q (w)) (hp : heavy P w) :
    («X» : K[X])^((w)*w+4) ∣ resultant Q P e e := by
  rw [resultant,Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  let a (i : Fin (e+e)) := rise (w+w) (σ i).val - shift e w i
  have hsum : ∑ i : Fin (e+e), rise (w+w) i.val ≤
      (∑ i : Fin (e+e), a i) + ∑ i : Fin (e+e), shift e w i := by
    rw [← sum_add_distrib,← Equiv.sum_comp σ]
    exact sum_le_sum fun i _ => by dsimp only [a]; omega
  rw [rise_sum _ _ (by omega) (by omega),shift_sum (show w<e by omega)] at hsum
  have hd : (w)*w+4 ≤ ∑ i : Fin (e+e), a i := by
    have hl := cone_le (e:=e) (r:=w) (q:=e) (d:=w) (by omega)
    omega
  refine dvd_trans (pow_dvd_pow _ hd) ?_
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => syl_heavy hq hp (σ i) i)


end
section
open Directions Tensor Koala29.Contact.Syl
variable {K : Type} [Field K] {P : K[X][X]} {q w n t : ℕ} {U : K[X]} {a b : K}
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
inductive Stamp (P : K[X][X]) (q n : ℕ) : Prop
  | basic {w t : ℕ} (hw : w≤t) (ht : t≤q) (ho : Koala29.Contact.Syl.ordinary P w)
      (hv : vertical_order P t) (hl : n ≤ w*w+(t-w)) : Stamp P q n
  | extra {w : ℕ} (hw : 1≤w) (ht : w+2≤q) (ho : heavy P w)
      (hl : n ≤ w*w+4) : Stamp P q n

theorem Stamp.ord (hw : w≤q) (ho : Koala29.Contact.Syl.ordinary P w) (hl : n ≤ w*w) : Stamp P q n := by
  refine .basic (le_refl w) hw ho ?_ (by omega)
  intro j hj
  exact (dvd_pow_self _ (by omega : w-j≠0)).trans (ho j)

private theorem vertical_map (σ : K →+* K) (hv : vertical_order P t) :
    vertical_order (P.map (mapRingHom σ)) t := by
  intro j hj
  rw [coeff_map]
  simpa using map_dvd (mapRingHom σ) (hv j hj)

theorem Stamp.order (σ : K →+* K) (h : Stamp P q n) :
    («X» : K[X])^n ∣ resultant P (P.map (mapRingHom σ)) q q := by
  cases h with
  | basic hw ht ho hv hl =>
    exact dvd_trans (pow_dvd_pow _ hl)
      (order_vertical hw ht ho (ordinary_map σ ho) hv (vertical_map σ hv))
  | extra hw ht ho hl =>
    refine dvd_trans (pow_dvd_pow _ hl) (order_heavy hw ht ho
      ⟨ordinary_map σ ho.1,vertical_map σ ho.2.1,?_⟩)
    rw [coeff_map]
    simpa using map_dvd (mapRingHom σ) ho.2.2

theorem Stamp.price (σ : K →+* K) (ha : σ a=a) (hb : σ b=b)
    (hq : P.natDegree=q) (h : Stamp (moved a b P) q n) (U : K[X]) :
    («X» - C a)^(2*q*U.rootMultiplicity a + n) ∣
      resultant (C U * P) ((C U * P).map (mapRingHom σ)) q q := by
  have h₁ : («X»-C a)^U.rootMultiplicity a ∣ U := pow_rootMultiplicity_dvd U a
  have h₂ := map_dvd (mapRingHom σ) h₁
  simp only [map_pow,map_sub] at h₂
  have h' : («X»-C a)^U.rootMultiplicity a ∣ (mapRingHom σ) U := by simpa [ha] using h₂
  have hr : («X»-C a)^n ∣ resultant P (P.map (mapRingHom σ)) q q := by
    rw [←xd_taylor]
    have ht := moved_resultant (R:=P) a b (P:=P.map (mapRingHom σ))
      (natDegree_map_le.trans hq.le)
    rw [hq,moved_map σ ha hb] at ht
    rw [←ht]
    exact h.order σ
  rw [Polynomial.map_mul,map_C,resultant_C_mul_left,resultant_C_mul_right,
    show 2*q*U.rootMultiplicity a + n =
      U.rootMultiplicity a*q + (U.rootMultiplicity a*q + n) by ring,
    pow_add,pow_add,pow_mul]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd h₁ q) (mul_dvd_mul (pow_dvd_pow_of_dvd h' q) hr)
end
section
open Tensor Koala29.Contact.Syl Finset
variable {K : Type} [Field K] {P : K[X][X]} {w q N z : ℕ} {W U : K[X]}
    {ι : Type*} {I : Finset ι} {site value : ι → K} {m : ι → ℕ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
theorem charge_less {F : K[X]} (hf : F≠0) (hi : Set.InjOn site ↑I)
    (hd : ∀i∈I,(«X»-C (site i))^(m i) ∣ F)
    (hv : ∀i∈I,W.eval (site i)≠0) (hu : W^q ∣ F) :
    q*W.natDegree + ∑ i∈I,m i ≤ F.natDegree := by
  obtain ⟨R,hR⟩ := hu
  rw [hR] at hf hd ⊢
  rw [natDegree_mul (left_ne_zero_of_mul hf) (right_ne_zero_of_mul hf),natDegree_pow]
  refine Nat.add_le_add_left (charge_length (right_ne_zero_of_mul hf) hi ?_) _
  intro i hx
  have hc : IsCoprime («X» - C (site i)) W :=
    (prime_X_sub_C _).coprime_iff_not_dvd.mpr (fun e => hv i hx (dvd_iff_isRoot.mp e))
  exact hc.pow.dvd_of_dvd_mul_left (hd i hx)

theorem residual_price (σ : K →+* K) (hσ : ∀ i∈I, σ (site i)=site i ∧ σ (value i)=value i)
    (hi : Set.InjOn site ↑I) (hq : P.natDegree=q)
    (hw : weighted (C U*P) N (q*N+z)) (hh : w≤W.natDegree)
    (hv : ∀i∈I,W.eval (site i)≠0) (hu : Wedge (C U*P) ((C U*P).map (mapRingHom σ)) W)
    (hf : resultant (C U*P) ((C U*P).map (mapRingHom σ)) q q ≠ 0)
    (hm : ∀i∈I,Stamp (moved (site i) (value i) P) q (m i)) :
    q*w + ∑ i∈I,(2*q*U.rootMultiplicity (site i)+m i) ≤ q^2*N + 2*q*z := by
  have hw' : weighted ((C U*P).map (mapRingHom σ)) N (q*N+z) := by
    intro j hj
    rw [coeff_map] at hj ⊢
    have hn : (C U*P).coeff j ≠ 0 := by
      intro hh
      exact hj (by rw [hh,map_zero])
    change ((C U*P).coeff j |>.map σ).natDegree + j*N ≤ _
    exact (Nat.add_le_add_right natDegree_map_le _).trans (hw j hn)
  refine (Nat.add_le_add_right (Nat.mul_le_mul_left q hh) _).trans ?_
  refine (charge_less hf hi (fun i hx =>
    (hm i hx).price σ (hσ i hx).1 (hσ i hx).2 hq U)
    hv (hu.result ((natDegree_C_mul_le ..).trans hq.le))).trans ?_
  exact (degree_resultant hw hw').trans (by exact le_of_eq (by ring))
end
end
section
set_option backward.isDefEq.respectTransparency false
open Polynomial Filter
open scoped Classical
open Tensor Koala29.Contact.Syl Finset
variable {k : Type} [Field k] [Infinite k] {B : Form4 k} {T : Fin 4 → Fin 4 → k[X]} {w : ℕ}
    {ι : Type*} {I : Finset ι} {site : ι → k}
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
theorem Plucker.square (h : Plucker B T w)
    (hb : MvPolynomial.degreeOf 2 B ≤ 1 ∧ MvPolynomial.degreeOf 3 B ≤ 1) (hi : Set.InjOn site ↑I) :
    ∃ (H : k[X][X]) (P : (R k)[X]) (U : R k), (liftPlane H).IsPrimitive ∧
      P.IsPrimitive ∧ U ≠ 0 ∧ P.natDegree≠0 ∧ polar k B = C U * (liftPlane H * P) ∧
      ∀ (value : ι → k) (m : ι → ℕ) (N z : ℕ),
        weighted (C U*P) N (P.natDegree*N+z) →
        (∀i∈I,Stamp (moved (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i)) P) P.natDegree (m i)) →
        P.natDegree*w + ∑i∈I,
          (2*P.natDegree*U.rootMultiplicity (Aster71.Plane.Cramer.incl k (site i)) + m i) ≤
          P.natDegree^2*N + 2*P.natDegree*z := by
  obtain ⟨H,D,hh,hD,hg⟩ := h.slice hb
  obtain ⟨W,σ,hσ,hw,hd,hI,hu,hv⟩ := h.pair (I.image site) hb
  obtain ⟨hn,hr⟩ := hg σ hσ hv
  have hn' : D ≠ 0 := by intro e;exact hn (by rw [e,natDegree_zero])
  rw [hD,Polynomial.map_mul,lift_fixed _ hσ] at hu
  have hu' := hu.strip hh hw
  refine ⟨H,D.primPart,D.content,hh,D.isPrimitive_primPart,mt content_eq_zero_iff.mp hn',
    (by rwa [natDegree_primPart]),?_,?_⟩
  · exact hD.trans ((congrArg (liftPlane H * ·) D.eq_C_content_mul_primPart).trans (mul_left_comm (liftPlane H) (C D.content) D.primPart))
  intro value m N z hwt hm
  have hi' : Set.InjOn (fun i => Aster71.Plane.Cramer.incl k (site i)) ↑I :=
    fun _ hx _ hy hxy => hi hx hy ((Aster71.Plane.Cramer.incl k).injective hxy)
  refine residual_price (U:=D.content) (value:=fun i => Aster71.Plane.Cramer.incl k (value i)) (m:=m) σ
    (fun i _ => ⟨hσ (site i),hσ (value i)⟩) hi' rfl hwt hd
    (fun i hI' => hI _ (mem_image_of_mem _ hI')) ?_ ?_ hm
  · rwa [←D.eq_C_content_mul_primPart]
  · rwa [←D.eq_C_content_mul_primPart,natDegree_primPart]
end
section
open Polynomial Filter
open scoped Classical
open Tensor Koala29.Contact.Syl Finset
variable {K : Type} [Field K] {P Q : K[X][X]} {U : K[X]} {a b : K}
    {s r v l p q e u t : ℕ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
structure At (P : K[X][X]) (s v : ℕ) : Prop where
  ord : ExactAt P s
  vert : v = (fiber P).rootMultiplicity 0

theorem At.vertical (h : At P s v) : vertical_order P v := by
  rw [vertical_equiv,h.vert]
  simpa using pow_rootMultiplicity_dvd (fiber P) 0

theorem At.bounds (h : At P s v) (hf : fiber P ≠ 0) :
    s ≤ v ∧ v ≤ P.natDegree ∧ (s=0 → v=0) := by
  have hv := vertical_equiv.mp h.vertical
  have hw := natDegree_le_of_dvd hv hf
  rw [natDegree_X_pow] at hw
  refine ⟨?_,hw.trans natDegree_map_le,?_⟩
  · rw [h.vert,le_rootMultiplicity_iff hf,map_zero,sub_zero]
    exact ordinary_fiber h.ord.low
  intro hz
  by_contra hn
  apply h.ord.high
  rw [hz,zero_add]
  intro j
  by_cases hj : j=0
  · simpa [hj] using h.vertical 0 (by omega)
  simp [show 1-j=0 by omega]

structure Spot (p q u s r v l t : ℕ) : Prop where
  stat : s≤v ∧ v≤p ∧ (s=0 → v=0)
  dyn : r≤l ∧ l≤q ∧ (r=0 → l=0)
  ord : u-1 ≤ s+r+t
  vert : t=0 → u ≤ v+l

def angle (e u s r t : ℕ) : ℕ :=
  if t=0 ∧ u=e ∧ s+r=e-1 then 1 else 0

theorem spot (hd : P.natDegree=p) (he : Q.natDegree=q) (hm : 2≤p+q)
    (hf : P.IsPrimitive) (hg : Q.IsPrimitive) (hu : U≠0)
    (hp : At (moved a b P) s v) (hq : At (moved a b Q) r l)
    (ho : Koala29.Contact.Syl.ordinary (moved a b (C U*(P*Q))) (u-1))
    (hv : vertical_order (moved a b (C U*(P*Q))) u) :
    Spot p q u s r v l (U.rootMultiplicity a) ∧
    angle (p+q) u s r (U.rootMultiplicity a) ≤
      if eligible (P*Q) U a b u then 1 else 0 := by
  rw [map_mul,moved_cast] at ho hv
  have hp' := hp.bounds (moved_full a b hf)
  have hq' := hq.bounds (moved_full a b hg)
  rw [moved_natDegree,hd] at hp'
  rw [moved_natDegree,he] at hq'
  have hh : ExactAt (moved a b (P*Q)) (s+r) := by rw [map_mul];exact hp.ord.mul hq.ord
  have hw := exact_le hh (ordinary_scalar hu ho)
  constructor
  · refine ⟨hp',hq',by omega,fun h => ?_⟩
    have h' := vertical_scalar hu hv h
    rw [map_mul,vertical_equiv,fiber_mul] at h'
    have hk := mul_ne_zero (moved_full a b hf) (moved_full a b hg)
    rw [hp.vert,hq.vert,←rootMultiplicity_mul hk,le_rootMultiplicity_iff hk,map_zero,sub_zero]
    exact h'
  unfold angle
  split
  · rename_i h
    have hv' := vertical_scalar hu hv h.1
    have el : eligible (P*Q) U a b u := by
      refine ⟨h.1,by omega,?_,hv',?_,?_⟩
      · rw [show u-1=s+r by omega]
        exact hh.low
      · rw [show u=s+r+1 by omega]
        exact hh.high
      intro hw
      have hc := vertical_cap (P:=moved a b (P*Q))
        (show (moved a b (P*Q)).natDegree≤p+q by
          rw [moved_natDegree,natDegree_mul hf.ne_zero hg.ne_zero,hd,he])
        (prim_moved (hf.mul hg) a b) hw.2.1
      omega
    rw [if_pos el]
  exact Nat.zero_le _
end
end Aster71.Plane.Cramer.Flux
end
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
noncomputable section
namespace Aster71.Plane.Cramer.Flux
section
open Polynomial Filter
open scoped Classical
section
open Finset
section
structure Mark where
  s : ℕ
  r : ℕ
  v : ℕ
  l : ℕ
  t : ℕ

def Mark.fee (a : Mark) : ℕ := (a.s-1)*a.s + (a.v-a.s)
def Mark.price (a : Mark) : ℕ := a.r*a.r + (a.l-a.r)
def Mark.top (a : Mark) : ℕ := if a.v=3 ∧ a.r=1 then 1 else 0
def Mark.turn (a : Mark) (e u : ℕ) : ℕ := angle e u a.s a.r a.t
def Mark.good (a : Mark) (p q u : ℕ) : Prop := Spot p q u a.s a.r a.v a.l a.t

structure Docket {ι : Type*} (I : Finset ι) (μ : ι → ℕ) (p q N h m : ℕ)
    (a : ι → Mark) (x y w : ℕ) : Prop where
  site : ∀i∈I, (a i).good p q (μ i)
  space : x+y+(∑i∈I,(a i).t) ≤ N+h
  static : (∑i∈I,(a i).fee) ≤ (p-1)*(p*N+2*x)
  dynamic : q*w+(∑i∈I,(a i).price) ≤ q^2*N+2*q*y
  turn : (q=1 ∨ p≤1) → (∑i∈I,(a i).turn (p+q) (μ i)) ≤ m+(p+q)*w
  line : p=1 → (∑i∈I,μ i*(a i).s) ≤ (p+q+2)*N+h+(p+q+2)*x
  top : p=3 → q=1 → (∑i∈I,(a i).top) ≤ N+x+y

def Paid {ι : Type*} (I : Finset ι) (μ : ι → ℕ) (p q N h m : ℕ) :=
  ∃ (a : ι → Mark) (x y w : ℕ), Docket I μ p q N h m a x y w
end
section
structure RateCard where
  t : ℕ
  c : ℕ
  d : ℕ
  f : ℕ
  j : ℕ
  k : ℕ

def RateCard.cost (b : RateCard) (e u : ℕ) (a : Mark) :=
  b.t*a.t + b.c*a.fee + b.d*a.price + b.f*(u*a.s) + b.j*a.top + b.k*a.turn e u

abbrev RateCard.valid (b : RateCard) (p q : ℕ) :=
  b.c*(p-1)*2 + b.f*(p+q+2) + b.j ≤ b.t ∧
  b.d*(2*q)+b.j ≤ b.t ∧ b.k*(p+q) ≤ b.d*q ∧
  (b.f=0 ∨ p=1) ∧ (b.j=0 ∨ p=3 ∧ q=1) ∧ (b.k=0 ∨ q=1 ∨ p≤1)

def RateCard.cap (b : RateCard) (p q N h m : ℕ) :=
  b.t*(N+h)+b.c*((p-1)*(p*N))+b.d*(q^2*N)+b.f*((p+q+2)*N+h)+b.j*N+b.k*m

variable {ι : Type} {I : Finset ι} {μ : ι → ℕ} {a : ι → Mark} {b : RateCard}
    {p q N h m w x y : ℕ}

theorem Docket.total (z : Docket I μ p q N h m a x y w) (hb : b.valid p q) :
    (∑i∈I,b.cost (p+q) (μ i) (a i)) ≤ b.cap p q N h m := by
  obtain ⟨hx,hy,hw,hf,hj,hk⟩ := hb
  have hf' : b.f*(∑i∈I, μ i*(a i).s) ≤ b.f*((p+q+2)*N+h+(p+q+2)*x) := by
    rcases hf with h|h
    · simp [h]
    exact Nat.mul_le_mul_left b.f (z.line h)
  have hj' : b.j*(∑i∈I,(a i).top) ≤ b.j*(N+x+y) := by
    rcases hj with h|⟨h,g⟩
    · simp [h]
    exact Nat.mul_le_mul_left b.j (z.top h g)
  have hk' : b.k*(∑i∈I,(a i).turn (p+q) (μ i)) ≤ b.k*(m+(p+q)*w) := by
    rcases hk with h|h
    · simp [h]
    exact Nat.mul_le_mul_left b.k (z.turn h)
  have h₁ := Nat.mul_le_mul_right x hx
  have h₂ := Nat.mul_le_mul_right y hy
  have h₃ := Nat.mul_le_mul_right w hw
  have h₄ := Nat.mul_le_mul_left b.t z.space
  have h₅ := Nat.mul_le_mul_left b.c z.static
  have h₆ := Nat.mul_le_mul_left b.d z.dynamic
  simp only [RateCard.cost,RateCard.cap,sum_add_distrib,←mul_sum]
  simp only [mul_add,add_mul,←mul_assoc] at h₁ h₂ h₃ h₄ h₅ h₆ hf' hj' hk' ⊢
  omega

def minimumT (u s r : ℕ) (b : Bool) := if b then 0 else max 1 (u-1-s-r)

abbrev Check (b : RateCard) (p q : ℕ) (v : ℕ → ℕ) :=
  ∀ u : Fin (p+q+3), ∀ s l : Fin (p+1), ∀ r j : Fin (q+1), ∀ z : Bool,
    s.val ≤ l.val → (s.val=0 → l.val=0) → r.val ≤ j.val → (r.val=0 → j.val=0) →
    (z=true → u.val-1 ≤ s.val+r.val ∧ u.val ≤ l.val+j.val) →
    v u.val ≤ b.cost (p+q) u.val ⟨s,r,l,j,minimumT u s r z⟩

theorem Check.le {v : ℕ → ℕ} (hc : Check b p q v) {u : ℕ} {a : Mark}
    (hu : u ≤ p+q+2) (ha : a.good p q u) :
    v u ≤ b.cost (p+q) u a := by
  obtain ⟨⟨h₁,h₂,h₃⟩,⟨h₄,h₅,h₆⟩,h₇,h₈⟩ := ha
  specialize hc ⟨u,by omega⟩ ⟨a.s,by omega⟩ ⟨a.v,by omega⟩
    ⟨a.r,by omega⟩ ⟨a.l,by omega⟩
  dsimp only at hc
  by_cases ht : a.t=0
  · have hh := hc true h₁ h₃ h₄ h₆ (fun _ => ⟨by omega,h₈ ht⟩)
    simpa only [minimumT,if_true,← ht] using hh
  have hh := hc false h₁ h₃ h₄ h₆ (by simp)
  have h' : minimumT u a.s a.r false ≤ a.t := by simp [minimumT];omega
  have hn : minimumT u a.s a.r false ≠ 0 := by simp [minimumT]
  refine hh.trans ?_
  simp only [RateCard.cost,Mark.fee,Mark.price,Mark.top,Mark.turn,angle,ht,hn,
    false_and,if_false]
  have h := Nat.mul_le_mul_left b.t h'
  omega
end
end
section
open Finset Lens Lens.Sieve.River
variable {ι : Type} {I : Finset ι} {μ : ι → ℕ} {b : RateCard} {p q N h m c f g : ℕ}
    {F G v : ℕ → ℕ}
theorem Paid.dual (hz : Paid I μ p q N h m) (hu : ∀i∈I,μ i≤p+q+2)
    (hb : b.valid p q) (hc : Check b p q v)
    (hr : ∀u:ℕ,u≤p+q+2 → f * F u + g * G u ≤ v u + c) :
    f * (∑i∈I,F (μ i)) + g * (∑i∈I,G (μ i)) ≤ b.cap p q N h m + I.card*c := by
  obtain ⟨a,x,y,w,ha⟩ := hz
  rw [mul_sum,mul_sum,←sum_add_distrib]
  have h' (i : ι) (hi : i∈I) : f * F (μ i) + g * G (μ i) ≤ b.cost (p+q) (μ i) (a i) + c :=
    (hr (μ i) (hu i hi)).trans (Nat.add_le_add_right (hc.le (hu i hi) (ha.site i hi)) _)
  refine (sum_le_sum h').trans ?_
  rw [sum_add_distrib,sum_const,smul_eq_mul]
  exact Nat.add_le_add_right (ha.total hb) _
end
end
section
set_option backward.isDefEq.respectTransparency false
open Polynomial Filter
open scoped Classical
open Tensor Koala29.Contact.Syl Finset
variable {k : Type} [Field k] [Infinite k] {P : (R k)[X]} {H : k[X][X]} {U : R k}
    {B : Form4 k} {T : Fin 4 → Fin 4 → k[X]} {w : ℕ}
    {N x y : ℕ} {ι : Type*} {I : Finset ι} {site value : ι → Frozen k}
theorem Independent.lock {K : Type} [Field K] {P Q : K[X][X]} {u v : K[X]}
    (hu : u ≠ 0) (he : C u * P = C v * Q) (i j : ℕ) :
    P.coeff i * Q.coeff j - Q.coeff i * P.coeff j = 0 := by
  have hc (l : ℕ) : u * P.coeff l = v * Q.coeff l := by
    simpa only [coeff_C_mul] using congrArg (fun f : K[X][X] => f.coeff l) he
  apply mul_left_cancel₀ hu
  rw [mul_zero,mul_sub,←mul_assoc,hc,mul_comm (Q.coeff i),←mul_assoc,hc]
  ring

theorem Plucker.moving (h : Plucker B T w)
    (hb : MvPolynomial.degreeOf 2 B ≤ 1 ∧ MvPolynomial.degreeOf 3 B ≤ 1)
    (hB : polar k B = C U * (liftPlane H * P)) (hu : U≠0)
    {L : (R k)[X]} (hn : L≠0) (hl : ∀σ : Frozen k →+* Frozen k,
      (∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) → L.map (mapRingHom σ)=L)
    (hd : L.natDegree=P.natDegree) : ¬ P ∣ L := by
  rintro ⟨V,hV⟩
  have hg : P*V ≠ 0 := hV ▸ hn
  have hd' := natDegree_mul (left_ne_zero_of_mul hg) (right_ne_zero_of_mul hg)
  rw [←hV] at hd'
  have he := eq_C_of_natDegree_eq_zero (show V.natDegree=0 by omega)
  rw [he,mul_comm P] at hV
  have hv : V.coeff 0 ≠ 0 := by
    intro hz
    exact hn (by rw [hV,hz,map_zero,zero_mul])
  obtain ⟨W,σ,hs,_,_,_,_,i,j,hij⟩ := h.pair ∅ hb
  apply hij
  have hv' : C (mapRingHom σ (V.coeff 0)) * P.map (mapRingHom σ) = L := by
    rw [←map_C,←Polynomial.map_mul,←hV,hl σ hs]
  have hu' : mapRingHom σ U ≠ 0 := Polynomial.map_ne_zero hu
  apply Independent.lock (mul_ne_zero hv hu') (v:=mapRingHom σ (V.coeff 0)*U)
  rw [hB,Polynomial.map_mul,Polynomial.map_mul,map_C,lift_fixed _ hs,
    map_mul,map_mul]
  calc
    _ = C U * C (mapRingHom σ U) * liftPlane H * L := by rw [hV];ring
    _ = _ := by rw [←hv'];ring

theorem Plucker.target (h : Plucker B T w)
    (hb : MvPolynomial.degreeOf 2 B ≤ 1 ∧ MvPolynomial.degreeOf 3 B ≤ 1)
    (hB : polar k B = C U * (liftPlane H * P)) (hu : U≠0)
    (hp : P.natDegree=1) (hf : P.IsPrimitive) (hh : (liftPlane H).natDegree=3)
    (hc : ((3:ℕ):Frozen k)≠0) (ha : weighted (liftPlane H) N (3*N+x))
    (hy : weighted P N (1*N+y)) (hi : Set.InjOn site ↑I)
    (hm : ∀i∈I,vertical_order (moved (site i) (value i) (liftPlane H)) 3 ∧
      Koala29.Contact.Syl.ordinary (moved (site i) (value i) P) 1) :
    I.card ≤ N+x+y := by
  let L := hasseDeriv 2 (liftPlane H)
  have hl : L.natDegree=1 := center_line (e:=2) hh hc
  have hn : L≠0 := ne_zero_of_natDegree_gt (by omega : 0<L.natDegree)
  have hx : IsRelPrime P L := by
    apply (line_prim_irred hp hf).isRelPrime_iff_not_dvd.mpr
    apply h.moving hb hB hu hn _ (hl.trans hp.symm)
    intro σ hσ
    rw [show L = hasseDeriv 2 (liftPlane H) by rfl,←hasseDeriv_map,lift_fixed _ hσ]
  have hr := Koala29.Contact.resultant_ne_of_isRelPrime (by omega : 0<P.natDegree) hl.le hx
  have ht := line_charge hp hl.le hr hy (center_weight (e:=2) ha) hi
    (u:=1) (value:=value) fun i hi => ⟨(hm i hi).2,center_pass (e:=2) (hm i hi).1⟩
  omega
end
section
open Polynomial Filter
open scoped Classical
section
open Tensor Koala29.Contact.Syl Finset
section
variable {K : Type} [Field K] {P Q A : K[X][X]} {U : K[X]} {p q d N h x : ℕ}
    {ι : Type} {I : Finset ι} {site value : ι → K} {μ : ι → ℕ} {a : ι → Mark}
def Records (I : Finset ι) (site value : ι → K) (P Q : K[X][X]) (U : K[X]) (a : ι → Mark) :=
  ∀ i∈I, At (moved (site i) (value i) P) (a i).s (a i).v ∧
    At (moved (site i) (value i) Q) (a i).r (a i).l ∧
    (a i).t = U.rootMultiplicity (site i)

theorem records (hp : P.IsPrimitive) (hq : Q.IsPrimitive) (I : Finset ι)
    (site value : ι → K) (U : K[X]) : ∃ a, Records I site value P Q U a := by
  choose s hs using fun i => pick_exact (moved_full (site i) (value i) hp)
  choose r hr using fun i => pick_exact (moved_full (site i) (value i) hq)
  refine ⟨fun i => ⟨s i,r i,(fiber (moved (site i) (value i) P)).rootMultiplicity 0,
    (fiber (moved (site i) (value i) Q)).rootMultiplicity 0,U.rootMultiplicity (site i)⟩,?_⟩
  exact fun i _ => ⟨⟨(hs i).1,rfl⟩,⟨(hr i).1,rfl⟩,rfl⟩

theorem Records.stat (z : Records I site value P Q U a)
    (hi : Set.InjOn site ↑I) (hp : P.IsPrimitive) (hd : P.natDegree=p)
    (hw : weighted P N (p*N+x))
    (hc : 2≤p → (p:K)≠0) (hf : 2≤p → IsRelPrime P P.derivative) :
    (∑i∈I,(a i).fee) ≤ (p-1)*(p*N+2*x) := by
  have h (i : ι) (hh : i∈I) : (a i).s ≤ (a i).v ∧ (a i).v ≤ p ∧
      ((a i).s=0 → (a i).v=0) := by
    have hb := (z i hh).1.bounds (moved_full (site i) (value i) hp)
    rwa [moved_natDegree,hd] at hb
  by_cases h' : 2 ≤ p
  · obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p≠0)
    have hn := (simple_axis h' hd (hc h') (hf h')).2.1
    rw [Nat.succ_sub_one]
    refine (charge_length hn hi ?_).trans (polarDisc_height (e:=e) hw)
    intro i hI
    obtain ⟨h₁,h₂,h₃⟩ := h i hI
    rw [←xd_taylor,← polarDisc_moved (e:=e) (site i) (value i) hd (hc h')]
    exact polarDisc_order h₁ h₂ (by omega) (z i hI).1.ord.low (z i hI).1.vertical
  have hh : ∀i∈I,(a i).fee=0 := by
    intro i hI
    obtain ⟨h₁,h₂,h₃⟩ := h i hI
    simp [Mark.fee,show (a i).s-1=0 by omega,show (a i).v-(a i).s=0 by omega]
  rw [sum_eq_zero hh]
  exact Nat.zero_le _

theorem Records.line (z : Records I site value P Q U a)
    (hi : Set.InjOn site ↑I) (hp : P.IsPrimitive) (hd : P.natDegree=1)
    (hw : weighted P N (1*N+x)) (hq : Q.natDegree+2≤d)
    (ha : A.natDegree≤d) (hA : weighted A N (d*N+h)) (hr : IsRelPrime P A)
    (hc : gates I site value μ A (C U*(P*Q))) :
    (∑i∈I,μ i*(a i).s) ≤ d*N+h+d*x := by
  have hn := Koala29.Contact.resultant_ne_of_isRelPrime (by omega : 0<P.natDegree) ha hr
  rw [hd] at hn
  have hb := degree_resultant hw hA
  rw [one_mul] at hb
  refine (charge_length hn hi ?_).trans hb
  intro i hI
  have hs := (z i hI).1.bounds (moved_full (site i) (value i) hp)
  rw [moved_natDegree,hd] at hs
  have ht := moved_resultant (R:=P) (site i) (value i) ha
  rw [hd] at ht
  rw [←xd_taylor,←ht]
  refine linear_result (V:=moved (site i) (value i) (C U*Q))
    (by rw [moved_natDegree,hd]) (by rw [moved_natDegree];exact (Nat.add_le_add_right
      (natDegree_C_mul_le ..) _).trans hq) (by omega) (z i hI).1.ord.low ?_
  intro hu
  rw [←map_mul,mul_left_comm]
  exact (hc i hI).2.2 hu
end
section
variable {K : Type} [Field K] {P Q A : K[X][X]} {U : K[X]} {p q N h x y w m : ℕ}
    {ι : Type} {I : Finset ι} {site value : ι → K} {μ : ι → ℕ} {a : ι → Mark}
def D2 (I : Finset ι) (site value : ι → K) (Q : K[X][X]) (U : K[X]) (q w : ℕ) :=
  ∀ (m : ι → ℕ) (N z : ℕ),
    weighted (C U*Q) N (q*N+z) →
    (∀i∈I,Stamp (moved (site i) (value i) Q) q (m i)) →
    q*w + ∑i∈I,(2*q*U.rootMultiplicity (site i)+m i) ≤ q^2*N + 2*q*z

theorem Records.inspect (z : Records I site value P Q U a)
    (hp : P.IsPrimitive) (hq : Q.IsPrimitive) (hd : P.natDegree=p) (he : Q.natDegree=q)
    (hu : U≠0) (hl : 2≤p+q) (hc : gates I site value μ A (C U*(P*Q))) :
    (∀i∈I,(a i).good p q (μ i)) ∧
    (∑i∈I,(a i).turn (p+q) (μ i)) ≤
      (I.filter fun i => eligible (P*Q) U (site i) (value i) (μ i)).card := by
  have h (i : ι) (hi : i∈I) : (a i).good p q (μ i) ∧
      (a i).turn (p+q) (μ i) ≤
        if eligible (P*Q) U (site i) (value i) (μ i) then 1 else 0 := by
    obtain ⟨h₁,h₂,ht⟩ := z i hi
    unfold Mark.good Mark.turn
    rw [ht]
    exact spot hd he hl hp hq hu h₁ h₂ (hc i hi).2.1 (vertical_contact (hc i hi).2.2)
  refine ⟨fun i hi => (h i hi).1,?_⟩
  have hh := sum_le_sum (s:=I) fun i hi => (h i hi).2
  simpa only [←sum_filter,sum_const,smul_eq_mul,mul_one] using hh

theorem Records.collect (z : Records I site value P Q U a)
    (hi : Set.InjOn site ↑I) (hp : P.IsPrimitive) (hq : Q.IsPrimitive)
    (hd : P.natDegree=p) (he : Q.natDegree=q) (hu : U≠0) (hl : 2≤p+q)
    (hc : gates I site value μ A (C U*(P*Q)))
    (ha : A.natDegree≤p+q+2) (hw : weighted A N ((p+q+2)*N+h))
    (hr : IsRelPrime P A) (hb : ∀j:ℕ, 0<j → j≤p+q → (j:K)≠0)
    (hf : 2≤p → IsRelPrime P P.derivative)
    (hx : weighted P N (p*N+x)) (hy : weighted (C U*Q) N (q*N+(y+U.natDegree)))
    (hh : x+y+U.natDegree ≤ N+h) (hD : D2 I site value Q U q w)
    (he' : (q=1 ∨ p≤1) →
      (I.filter fun i => eligible (P*Q) U (site i) (value i) (μ i)).card ≤ m+(p+q)*w)
    (ht : p=3 → q=1 → (∑i∈I,(a i).top) ≤ N+x+y) :
    Paid I μ p q N h m := by
  obtain ⟨h₁,h₂⟩ := z.inspect hp hq hd he hu hl hc
  have hs : (∑i∈I,(a i).t) ≤ U.natDegree := by
    refine charge_length hu hi (fun i h => ?_)
    rw [(z i h).2.2]
    exact pow_rootMultiplicity_dvd U _
  let b := U.natDegree - (∑i∈I,(a i).t)
  refine ⟨a,x,y+b,w,h₁,by unfold b;omega,z.stat hi hp hd hx (fun _ => hb p (by omega) (by omega)) hf,
    ?_,fun h => h₂.trans (he' h),?_,fun h₃ h₄ => (ht h₃ h₄).trans (by omega)⟩
  · have hq' := hD (fun i => (a i).price) N _ hy (fun i h =>
      Stamp.basic (h₁ i h).dyn.1 (h₁ i h).dyn.2.1 (z i h).2.1.ord.low (z i h).2.1.vertical le_rfl)
    have hE : ∑i∈I,U.rootMultiplicity (site i) = ∑i∈I,(a i).t :=
      sum_congr rfl fun i h => (z i h).2.2.symm
    rw [sum_add_distrib,←mul_sum,hE] at hq'
    have hb' := Nat.add_sub_of_le hs
    have ht' : (∑i∈I,(a i).t)+b = U.natDegree := hb'
    rw [← ht',mul_add,mul_add] at hq'
    rw [mul_add (2*q)]
    omega
  intro hp'
  exact z.line hi hp (hd.trans hp') (hp' ▸ hx) (by omega) ha hw hr hc
end
section
variable {K : Type} [Field K] {P Q : K[X][X]} {U : K[X]} {p q N h : ℕ}
theorem divide_weight (hp : P≠0) (hq : Q≠0) (hu : U≠0)
    (hd : P.natDegree=p) (he : Q.natDegree=q)
    (hw : weighted (C U*(P*Q)) N ((p+q+2)*N+h-N)) :
    ∃ x y, weighted P N (p*N+x) ∧ weighted Q N (q*N+y) ∧
      weighted (C U*Q) N (q*N+(y+U.natDegree)) ∧ x+y+U.natDegree ≤ N+h := by
  have hc : crest N (C U) = U.natDegree := by
    apply le_antisymm _ (crest_scalar N hu)
    apply crest_weighted_iff.mpr
    intro i hi
    by_cases hz : i=0
    · simp [hz]
    simp [coeff_C,hz] at hi
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hp)
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hq)
  rw [hd] at hx
  rw [he] at hy
  refine ⟨x,y,crest_weighted_iff.mp hx.le,crest_weighted_iff.mp hy.le,?_,?_⟩
  · rw [←crest_weighted_iff,crest_mul (C_ne_zero.mpr hu) hq,hc,hy]
    omega
  rw [←crest_weighted_iff,crest_mul (C_ne_zero.mpr hu) (mul_ne_zero hp hq),
    crest_mul hp hq,hc,hx,hy,add_mul,add_mul] at hw
  omega

variable {k : Type} [Field k] [Infinite k] {B : Form4 k} {T : Fin 4 → Fin 4 → k[X]} {w : ℕ}
    {ι : Type} {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}
    {H : k[X][X]} {D A : (R k)[X]} {F : R k} {m : ℕ}

structure Parts (I : Finset ι) (site value : ι → k) (B : Form4 k)
    (w : ℕ) (H : k[X][X]) (D : (R k)[X]) (F : R k) : Prop where
  hp : (liftPlane H).IsPrimitive
  hq : D.IsPrimitive
  hu : F ≠ 0
  hpos : D.natDegree ≠ 0
  eq : polar k B = C F*(liftPlane H * D)
  d2 : D2 I (fun i => Aster71.Plane.Cramer.incl k (site i)) (fun i => Aster71.Plane.Cramer.incl k (value i)) D F D.natDegree w

theorem Plucker.parts (h : Plucker B T w)
    (hb : MvPolynomial.degreeOf 2 B ≤ 1 ∧ MvPolynomial.degreeOf 3 B ≤ 1)
    (hi : Set.InjOn site ↑I) (value : ι → k) :
    ∃ H D F, Parts I site value B w H D F := by
  obtain ⟨H,D,F,h₁,h₂,h₃,h₄,h₅,h₆⟩ := h.square hb hi
  exact ⟨H,D,F,h₁,h₂,h₃,h₄,h₅,h₆ value⟩

theorem Parts.top {a : ι → Mark} {x y : ℕ}
    (z : Parts I site value B w H D F) (h : Plucker B T w)
    (hb : MvPolynomial.degreeOf 2 B ≤ 1 ∧ MvPolynomial.degreeOf 3 B ≤ 1)
    (hi : Set.InjOn site ↑I)
    (ha : Records I (fun i => Aster71.Plane.Cramer.incl k (site i)) (fun i => Aster71.Plane.Cramer.incl k (value i)) (liftPlane H) D F a)
    (hc : ((3:ℕ):Frozen k)≠0) (hd : (liftPlane H).natDegree=3) (he : D.natDegree=1)
    (hx : weighted (liftPlane H) N (3*N+x)) (hy : weighted D N (1*N+y)) :
    (∑i∈I,(a i).top) ≤ N+x+y := by
  simp only [Mark.top,←sum_filter,sum_const,smul_eq_mul,mul_one]
  apply h.target (N:=N) (x:=x) (y:=y) (site:=fun i => Aster71.Plane.Cramer.incl k (site i))
    (value:=fun i => Aster71.Plane.Cramer.incl k (value i)) hb z.eq z.hu he z.hq hd hc hx hy
  · exact fun i hi' j hj' h => hi (mem_filter.mp hi').1 (mem_filter.mp hj').1
      ((Aster71.Plane.Cramer.incl k).injective h)
  intro i hI
  obtain ⟨hI',hv,hr⟩ := mem_filter.mp hI
  exact ⟨hv ▸ (ha i hI').1.vertical,hr ▸ (ha i hI').2.1.ord.low⟩
end
end
section
open Finset
variable {K : Type} [Field K] {P Q : K[X][X]} {m n w : ℕ}
def Rate (w n : ℕ) (P : K[X][X]) : Prop := ∀i, (P.coeff i).natDegree ≤ n+i*w

theorem Rate.const (w : ℕ) {x : K[X]} (h : x.natDegree ≤ n) : Rate w n (C x) := by
  intro i
  by_cases hi : i=0
  · simpa [hi] using h
  simp [coeff_C_of_ne_zero hi]

theorem Rate.one (w : ℕ) : Rate w 0 (1 : K[X][X]) := by
  simpa using const w (show (1:K[X]).natDegree ≤ 0 by simp)

theorem Rate.weaken (hp : Rate w n P) (h : n ≤ m) : Rate w m P :=
  fun i => le_trans (hp i) (by omega)

theorem Rate.add (hp : Rate w n P) (hq : Rate w n Q) : Rate w n (P+Q) := by
  intro i
  rw [coeff_add]
  exact natDegree_add_le_of_degree_le (hp _) (hq _)

theorem Rate.mul (hp : Rate w n P) (hq : Rate w m Q) : Rate w (n+m) (P*Q) := by
  intro i
  rw [coeff_mul]
  apply natDegree_sum_le_of_forall_le
  rintro ⟨a,b⟩ h
  have he := mem_antidiagonal.mp h
  change a+b=i at he
  refine natDegree_mul_le.trans ((Nat.add_le_add (hp a) (hq b)).trans ?_)
  rw [←he,add_mul]
  omega

theorem Rate.mul_zero (hp : Rate w n P) (hq : Rate w 0 Q) : Rate w n (P*Q) := by
  simpa using hp.mul hq

theorem Rate.linear {x : K[X]} (hx : x.natDegree ≤ w) : Rate w 0 (C x * «X») := by
  intro i
  rw [coeff_C_mul,coeff_X]
  by_cases hi : i=1
  · simpa [hi] using hx
  simp [hi,Ne.symm hi]

theorem Rate.peel (hp : Rate w n (P*Q)) (hq : Rate w 0 Q) (he : Q.eval 0=1) :
    Rate w n P := by
  rw [←coeff_zero_eq_eval_zero] at he
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    let f := fun x : ℕ × ℕ => P.coeff x.1 * Q.coeff x.2
    let s := (antidiagonal i).erase (i,0)
    have hs : (∑ x∈s, f x).natDegree ≤ n + i*w := by
      apply natDegree_sum_le_of_forall_le
      rintro ⟨a,b⟩ h
      obtain ⟨hn,hc⟩ := mem_erase.mp h
      have hb : a+b=i := mem_antidiagonal.mp hc
      have ha : a < i := by
        by_contra hw
        exact hn (Prod.ext (by change a=i;omega) (by change b=0;omega))
      refine natDegree_mul_le.trans ((Nat.add_le_add (ih a ha) (hq b)).trans ?_)
      rw [←hb,add_mul]
      omega
    have ht : P.coeff i = (P*Q).coeff i - ∑x∈s,f x := by
      rw [coeff_mul]
      have h : (i,0)∈antidiagonal i := mem_antidiagonal.mpr (by simp)
      change P.coeff i = (∑x∈antidiagonal i,f x) - _
      rw [←add_sum_erase _ f h,add_sub_cancel_right]
      simp [f,he]
    rw [ht]
    exact (natDegree_sub_le ..).trans (max_le (hp _) hs)
end
end
end Aster71.Plane.Cramer.Flux
end
