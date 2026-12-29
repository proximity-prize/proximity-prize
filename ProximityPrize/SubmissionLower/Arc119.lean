import ProximityPrize.SubmissionLower.Arc118
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
/- AsterCoastTrace71 -/
section
/-! Construct each regular contact triangle with its own set of designated grid hits. -/
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

structure Trace (ρ : K →+* k) (fam : Family) (D : Polynomial k) (S : Axis k) : Prop where
  positive : 0<D.natDegree
  tight : D.natDegree≤1007
  fits : Contact.Fits fam (131071+D.natDegree)
  sites : ∀ i,IsCoprime D (localX (grid ρ i))
  clean : IsCoprime D S.determinant
  residue : ∀ z∈fam.labels,S.residue D (ρ z) ((fam.g z).map ρ)

namespace Trace
variable (τ : Trace ρ fam D S)
include τ

theorem short : D.natDegree≤1007 := τ.tight.trans (by decide)
theorem wide : D.natDegree≤1007 := τ.short.trans (by decide)
theorem nonzero : D≠0 := fun he => τ.positive.ne' (by rw [he,Polynomial.natDegree_zero])

theorem hit (hz : z∈fam.labels) (hμ : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hv : eval (state ((fam.g z).map ρ)) H=0)
    (hr : eval (state ((fam.g z).map ρ)) (pderiv 3 H)≠0) :
    ∃ J : Finset I,∃ δ : ℕ,J.card=178324 ∧
      Sprig.Hit (grid ρ) (word ρ fam) J μ H ((fam.g z).map ρ) (locator (grid ρ) J*D)
        (131071+D.natDegree) (178324-(131071+D.natDegree)) δ 47253 := by
  obtain ⟨J,hJ,hits⟩ := chosen ρ fam hz
  have hp : ((fam.g z).map ρ).natDegree ≤ 131071+D.natDegree := (Polynomial.natDegree_map_le ..).trans (τ.fits z hz)
  have hs := regular_sum (grid_inj ρ) hp hits hμ hr
  change (∑ i ∈ J,μ i)+(131071+D.natDegree) ≤ altitude (131071+D.natDegree) H+J.card at hs
  have hn := τ.short
  have hh : (∑ i ∈ J,μ i)≤altitude (131071+D.natDegree) H+(178324-(131071+D.natDegree)) := by
    omega
  obtain ⟨δ,he⟩ := Nat.exists_eq_add_of_le hh
  refine ⟨J,δ,hJ,grid_inj ρ,by omega,hp,?_,hits,?_,hμ,he.symm,hv,hr⟩
  · refine (Polynomial.natDegree_mul_le ..).trans ?_
    rw [locator_degree,hJ]
    omega
  · intro i hi
    rw [Polynomial.eval_mul,(locator_eval _ _ (grid_inj ρ) i).mpr hi,zero_mul]

theorem cost_eq (ha : Biv.allowed (131071+D.natDegree)
    (altitude (131071+D.natDegree) H) m e) (hc : J.card=178324) (a : ℕ) :
    limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e + D.natDegree*a +
      e*(altitude (131071+D.natDegree) H+(178324-(131071+D.natDegree))) =
      m*J.card+D.natDegree*a := by
  rw [hc,←Nat.add_sub_assoc ha.1]
  unfold limitAt
  have h := ha.fee
  omega

end Trace
end Aster71.Swell
end
end

/- AsterCoastContact71 -/
section
/-! Read the rational-span interpolation output on the regular part of the common factor. -/
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

end Aster71.Swell
end
end

/- AsterCoastCorners71 -/
section
/-! Interpolate the pole surplus on the trapezoid of allowable heights and pole degrees. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

open Biv Banner Contact
variable {L δ i' h' k' : ℕ}

def Good (b u a w l m e δ c L h : ℕ) :=
  let n := limitAt (131071+h) L m e
  debit l a w b u n h δ c < credit l a w b u n L h

theorem Good.linear (hp : 0<p+q)
    (hj : OnLine p q i j k) (hh : OnLine p q i' h' k')
    (hi : allowed (131071+i') i m e) (hd : allowed (131071+h') j m e)
    (hk : allowed (131071+k') k m e)
    (h₀ : Good b u a w l m e δ c i i') (h₁ : Good b u a w l m e δ c k k') :
    Good b u a w l m e δ c j h' := by
  have ht := hj.limits ((OnLine.fixed p q 131071).add hh) hi hd hk
  have hr := ((((((ht.right (sizeBox (a-b) (w-u))).add
    (OnLine.fixed p q (131071*degBox a w))).add (hh.right (derBox a w))).add
    (OnLine.fixed p q (262144*δ))).add (OnLine.fixed p q c)).scale (l+1)).add
    (hh.right (poleBox a w))
  have hs := (((((ht.right (sizeBox a w)).add (hj.right (sizeBox (a-b) (w-u)))).add
    (OnLine.fixed p q (131071*degBox (a-b) (w-u)))).add
    (hh.right (derBox (a-b) (w-u)))).scale (l+1)).add (hh.right (poleBox (a-b) (w-u)))
  exact hr.below.strict hs hp h₀ h₁

theorem allowed_down (ha : allowed 131071 j m e) (hl : L≤j) (hh : h≤1007) :
    allowed (131071+h) L m e := by
  have hx := Nat.mul_le_mul_left e (show L+178324-(131071+h)≤j+178324-131071 by omega)
  exact ⟨by omega,(Nat.add_le_add hx hl).trans ha.2⟩

theorem lower_line (hh : h≤1007) (hline : OnLine p q 0 h 1007) (hi : i=131071*b ∨ 132078*b≤ i) :
    OnLine p q i (max i ((131071+h)*b)) (max i (132078*b)) := by
  rcases hi with hi|hi
  · rw [hi,max_eq_right (Nat.mul_le_mul_right b (Nat.le_add_right ..)),
      max_eq_right (Nat.mul_le_mul_right b (by decide : 131071≤132078))]
    exact ((OnLine.fixed p q 131071).add hline).right b
  · have hx := (Nat.mul_le_mul_right b (show 131071+h≤132078 by omega)).trans hi
    rw [max_eq_left hx,max_eq_left hi]
    exact OnLine.fixed ..

theorem allowed_page (ha : allowed 131071 j m e) (hl : L≤j) (hh : h≤1007) :
    allowed (131071+h) L m e := by
  have hx := Nat.mul_le_mul_left e (show L+178324-(131071+h)≤j+178324-131071 by omega)
  exact ⟨by omega,(Nat.add_le_add hx hl).trans ha.2⟩

theorem page_line (hh : h≤1007) (hline : OnLine p q 0 h 1007) (hi : i=131071*b ∨ 132078*b≤ i) :
    OnLine p q i (max i ((131071+h)*b)) (max i (132078*b)) := by
  rcases hi with hi|hi
  · rw [hi,max_eq_right (Nat.mul_le_mul_right b (Nat.le_add_right ..)),
      max_eq_right (Nat.mul_le_mul_right b (by decide : 131071≤132078))]
    exact ((OnLine.fixed p q 131071).add hline).right b
  · have hx := (Nat.mul_le_mul_right b (show 131071+h≤132078 by omega)).trans hi
    rw [max_eq_left hx,max_eq_left hi]
    exact OnLine.fixed ..

end Aster71.Swell
end
end

/- AsterCoastTrapezoid71 -/
section
/-! Four verified corners imply all integer heights on each step. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

open Biv Banner Contact
variable {L δ : ℕ}

theorem Good.trapezoid (hs : allowed 131071 j m e)
    (hi : i=131071*b ∨ 132078*b≤ i) (hj : max i (132078*b)≤j)
    (h₀ : Good b u a w l m e δ c i 0) (h₁ : Good b u a w l m e δ c (max i (132078*b)) 1007)
    (h₂ : Good b u a w l m e δ c j 0) (h₃ : Good b u a w l m e δ c j 1007)
    (hh : h≤1007) (hl : i≤L) (hr : L≤j) (hd : (131071+h)*b≤L) :
    Good b u a w l m e δ c L h := by
  obtain ⟨p,q,hp,hq⟩ := weights (Nat.zero_le _) hh
  have hh₀ := (max_le hl hd)
  have hx := allowed_down hs (hh₀.trans hr) hh
  have hy := allowed_down hs le_rfl hh
  have hA := Good.linear hp (lower_line hh hq hi) hq
    (allowed_down hs (hl.trans hr) (by decide)) hx
    (allowed_down hs hj le_rfl) h₀ h₁
  have hB := Good.linear hp (OnLine.fixed p q j) hq
    (allowed_down hs le_rfl (by decide)) hy
    (allowed_down hs le_rfl le_rfl) h₂ h₃
  obtain ⟨r,s,hp,hr'⟩ := weights hh₀ hr
  exact Good.linear hp hr' (OnLine.fixed r s h) hx (allowed_down hs hr hh) hy hA hB

def corner (b u a w l m e δ c L h : ℕ) :=
  let n := limitAt (131071+h) L m e
  decide ((l+1)*(n*massFast (a-b) (w-u)+131071*degFast a w+h*derFast a w+262144*δ+c)
    +h*poleFast a w <
    (l+1)*(n*massFast a w+L*massFast (a-b) (w-u)+131071*degFast (a-b) (w-u)+
      h*derFast (a-b) (w-u))+h*poleFast (a-b) (w-u))

theorem corner_sound (ha : w≤a) (ht : w-u≤a-b) (hc : corner b u a w l m e δ c L h=true) :
    Good b u a w l m e δ c L h := by
  unfold Good
  dsimp only [debit,credit]
  rw [mass_fast ha,mass_fast ht,deg_fast ha,deg_fast ht,der_fast ha,der_fast ht,
    pole_fast ha,pole_fast ht]
  exact of_decide_eq_true hc

end Aster71.Swell
end
end

/- AsterCoastFinance71 -/
section
/-! Check a finite list of pole interpolation intervals together with its common tail budget. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

open Biv Banner Contact
variable {L δ : ℕ}

structure Block where
  depth : ℕ
  scale : ℕ
  top : ℕ
  charge : ℕ

def Block.passes (b u a w l d c i : ℕ) (x : Block) :=
  let m := x.depth
  let e := x.scale
  let j := x.top
  let δ := x.charge
  decide (d≤e ∧ (i=131071*b ∨ 132078*b≤ i) ∧ max i (132078*b)≤j ∧
    e*(j+178324-131071)+j+131071*(a-b)≤m*178324) &&
    corner b u a w l m e δ c i 0 && corner b u a w l m e δ c (max i (132078*b)) 1007 &&
    corner b u a w l m e δ c j 0 && corner b u a w l m e δ c j 1007 &&
    meterTest b u a w m e δ

def Funds (b u a w l d c L h : ℕ) :=
  ∃ m e δ,d≤e ∧ allowed (131071+h) L m e ∧ Funding b u L h l a w m e δ c

theorem Block.sound {x : Block} (p : Page b u a w l d c)
    (hx : x.passes b u a w l d c i=true) (hh : h≤1007) (hl : i≤L) (hr : L≤x.top)
    (hd : (131071+h)*b≤L) :
    Funds b u a w l d c L h := by
  rcases x with ⟨m,e,j,δ⟩
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq] at hx
  obtain ⟨⟨⟨⟨⟨⟨he,hi,hj,hk⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩ := hx
  change L≤j at hr
  have ha : allowed 131071 j m e := ⟨by decide,(Nat.le_add_right ..).trans hk⟩
  have hw : L+131071*(a-b)≤limitAt (131071+h) L m e := by
    have hv := Nat.mul_le_mul_left e (show L+178324-(131071+h)≤j+178324-131071 by omega)
    unfold limitAt
    omega
  exact ⟨m,e,δ,he,allowed_down ha hr hh,meter_sound hm,p.large,p.residual,p.labels,hw,
    Good.trapezoid ha hi hj (corner_sound p.large p.residual h₀)
      (corner_sound p.large p.residual h₁) (corner_sound p.large p.residual h₂)
      (corner_sound p.large p.residual h₃) hh hl hr hd⟩

def finance (b u a w l d c : ℕ) : ℕ → List Block → Bool
  | i,[] => decide ((b+u)*178324< i)
  | i,x::xs => x.passes b u a w l d c i && finance b u a w l d c (x.top+1) xs

def Plan (b u : ℕ) := ∃ a w l d c,Page b u a w l d c ∧
  ∀ h L,h≤1007 → (131071+h)*b≤L → L≤(b+u)*178324 → Funds b u a w l d c L h

end Aster71.Swell
end
end

/- AsterCoastClosure71 -/
section
/-! Fund the simultaneous interpolant and eliminate all possible tails. -/
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

end Aster71.Swell
end
end

/- AsterCoastChord71 -/
section
/-! Pass a chord to a split divisor of degree exactly equal to the gap. -/
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

open Koala73.Slices Koala73.Slices.Orbit

theorem split_factor [IsAlgClosed k] (hn : n≤P.natDegree) :
    ∃ D : Polynomial k,D∣P ∧ D.natDegree=n := by
  induction n generalizing P with
  | zero => exact ⟨1,one_dvd _,Polynomial.natDegree_one⟩
  | succ n ih =>
    have hp : P.natDegree≠0 := by omega
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_root P (Polynomial.degree_ne_of_natDegree_ne hp)
    have he : P≠0 := fun hz => hp (by rw [hz,Polynomial.natDegree_zero])
    obtain ⟨Q,hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hx
    rw [hQ] at he hn
    rw [Polynomial.natDegree_mul (left_ne_zero_of_mul he) (right_ne_zero_of_mul he),
      Polynomial.natDegree_X_sub_C] at hn
    obtain ⟨D,hD,hf⟩ := ih (P:=Q) (by omega)
    have hd : D≠0 := ne_zero_of_dvd_ne_zero (right_ne_zero_of_mul he) hD
    refine ⟨(Polynomial.X-Polynomial.C x)*D,?_,?_⟩
    · rw [hQ]
      exact mul_dvd_mul_left _ hD
    rw [Polynomial.natDegree_mul (left_ne_zero_of_mul he) hd,
      Polynomial.natDegree_X_sub_C,hf,add_comm]

def axis (ρ : K →+* k) (F : Decoders) (V : Polynomial K) (w : K) : Axis k :=
  ⟨(F 0).map ρ,(F 1-F 0).map ρ,V.map ρ,ρ w⟩

variable {B V : Polynomial K} {F : Decoders} {w₀ : K}

end Aster71.Swell
end
end

/- AsterCoastRunning71 -/
section
/-! Evaluate each secant only on its own interval of rows. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

def stop (w u q j : ℕ) := min (w+1) (((j+1)*(6*radius u)-1)/q+1)

theorem stop_mono (hi : i≤j) : stop w u q i≤stop w u q j := by
  exact min_le_min le_rfl (Nat.add_le_add_right
    (Nat.div_le_div_right (Nat.sub_le_sub_right
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right hi _)) _)) _)

theorem stop_iff (hq : 0<q) (ht : t<w+1) :
    t<stop w u q j ↔ q*t/(6*radius u)≤j := by
  have hr : 0<6*radius u := by unfold radius;split <;> decide
  have hp := Nat.mul_pos (Nat.succ_pos j) hr
  rw [stop,lt_min_iff,and_iff_right ht,Nat.lt_succ_iff,Nat.le_div_iff_mul_le hq,
    ←Nat.lt_succ_iff (n:=j),Nat.div_lt_iff_lt_mul hr,Nat.mul_comm t q]
  simp only [Nat.succ_eq_add_one] at hp ⊢
  omega

def run (a w b u q r i x : ℕ) : List Node → ℕ
  | [] => Contact.loop (fun n => count a w b u q (r+n)*x) (w+1-r)
  | ⟨j,y⟩ :: xs =>
    let s := stop w u q j
    Contact.loop (fun n =>
      let t := r+n
      count a w b u q t * (x+(q*t/(6*radius u)-i)*(y-x)/(j-i))) (s-r) +
      run a w b u q s j y xs

variable {x : ℕ} {xs : List Node}

theorem run_eq (hq : 0<q) (hr : r≤stop w u q i)
    (h : chain b u a w l e i x xs=true) :
    run a w b u q r i x xs =
      ∑ t ∈ Ico r (w+1),count a w b u q t*bdr u q i x xs t := by
  induction xs generalizing r i x with
  | nil =>
    rw [run,Contact.loop_eq,sum_Ico_eq_sum_range]
    rfl
  | cons p xs ih =>
    rcases p with ⟨j,y⟩
    rw [chain,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    have hi : r≤stop w u q j := hr.trans (stop_mono h.1.1.1.le)
    have hs : stop w u q j≤w+1 := min_le_left ..
    rw [run,←sum_Ico_consecutive _ hi hs,ih le_rfl h.2,Contact.loop_eq]
    refine congrArg₂ (·+·) ?_ ?_
    · rw [sum_Ico_eq_sum_range]
      refine sum_congr rfl fun n hn => ?_
      have ht : r+n<stop w u q j := by rw [mem_range] at hn;omega
      rw [bdr,march,ite_eq_left ((stop_iff hq (ht.trans_le hs)).mp ht)]
    · refine sum_congr rfl fun t ht => ?_
      obtain ⟨hs,ht⟩ := mem_Ico.mp ht
      simp only [bdr,march,ite_eq_right (mt (stop_iff hq ht).mpr (not_lt.mpr hs))]

theorem run_page (h : pageTest b u a w l e i x xs=true)
    (hs : ∀ q,start u≤q → q≤u → run a w b u q 0 i x xs≤c) :
    Page b u a w l e c := by
  refine page h fun q hi hq => ?_
  have hp : 0<q := by unfold start at hi;split at hi <;> omega
  rw [pageTest,Bool.and_eq_true] at h
  have he := hs q hi hq
  rw [run_eq hp (Nat.zero_le _) h.2,←range_eq_Ico] at he
  rw [total,Contact.loop_eq]
  exact he

end Aster71.Swell
end
end

/- AsterCoastGroups71 -/
section
/-! Split lengthy lists of interpolation intervals into bounded kernel checks. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

def Coverage (b u a w l d c i j : ℕ) :=
  ∀ h L,h≤1007 → (131071+h)*b≤L → i≤L → L<j → Funds b u a w l d c L h

def pack (b u a w l d c j : ℕ) : ℕ → List Block → Bool
  | i,[] => decide (j≤ i)
  | i,x::xs => x.passes b u a w l d c i && pack b u a w l d c j (x.top+1) xs

theorem agree {xs : List Block} (p : Page b u a w l d c)
    (hx : pack b u a w l d c j i xs=true) : Coverage b u a w l d c i j := by
  induction xs generalizing i with
  | nil =>
    rw [pack,decide_eq_true_eq] at hx
    intro h L hh hd hl hr
    omega
  | cons x xs ih =>
    rw [pack,Bool.and_eq_true] at hx
    intro h L hh hd hl hr
    by_cases he : L≤x.top
    · exact x.sound p hx.1 hh hl he hd
    exact ih hx.2 h L hh hd (by omega) hr

theorem Coverage.join (h₀ : Coverage b u a w l d c i j) (h₁ : Coverage b u a w l d c j k) :
    Coverage b u a w l d c i k := by
  intro h L hh hd hl hr
  rcases lt_or_ge L j with he|he
  · exact h₀ h L hh hd hl he
  exact h₁ h L hh hd he hr

theorem assemble (p : Page b u a w l d c)
    (hg : Coverage b u a w l d c (131071*b) ((b+u)*178324+1)) : Plan b u := by
  refine ⟨a,w,l,d,c,p,fun h L hh hd hr => hg h L hh hd ?_ (Nat.lt_succ_of_le hr)⟩
  exact (Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd

end Aster71.Swell
end
end
