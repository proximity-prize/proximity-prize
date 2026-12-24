-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.AsterPack03371
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

set_option Elab.async false
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false

/- AsterWeightedPoints71 -/
section
/-! Arithmetic of integral affine and convex interpolation along a closed interval. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def OnLine (p q a b c : ℕ) := (p+q)*b=p*a+q*c
def BelowLine (p q a b c : ℕ) := (p+q)*b≤p*a+q*c

theorem weights (hl : a≤b) (hh : b≤c) : ∃ p q,0<p+q ∧ OnLine p q a b c := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hl
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hh
  by_cases hz : 0<t+s
  · exact ⟨t,s,hz,by unfold OnLine;ring⟩
  exact ⟨1,0,by decide,by unfold OnLine;simp;omega⟩

theorem OnLine.below (h : OnLine p q a b c) : BelowLine p q a b c := h.le

theorem OnLine.fixed (p q u : ℕ) : OnLine p q u u u := Nat.add_mul _ _ _

theorem OnLine.add (h : OnLine p q a b c) (k : OnLine p q i j l) :
    OnLine p q (a+i) (b+j) (c+l) := by
  unfold OnLine at *
  rw [Nat.mul_add,h,k]
  ring

theorem OnLine.scale (h : OnLine p q a b c) (v : ℕ) :
    OnLine p q (v*a) (v*b) (v*c) := by
  unfold OnLine at *
  rw [mul_left_comm,h]
  ring

theorem OnLine.sub (h : OnLine p q a b c) (k : OnLine p q i j l)
    (ha : i≤a) (hb : j≤b) (hc : l≤c) :
    OnLine p q (a-i) (b-j) (c-l) := by
  unfold OnLine at *
  have hp := Nat.mul_le_mul_left p ha
  have hq := Nat.mul_le_mul_left q hc
  rw [Nat.mul_sub,h,k,Nat.mul_sub,Nat.mul_sub]
  omega

theorem OnLine.cut (h : OnLine p q a b c) (k : OnLine p q i j l) :
    BelowLine p q (a-i) (b-j) (c-l) := by
  unfold BelowLine
  rw [Nat.mul_sub,h,k,Nat.mul_sub,Nat.mul_sub]
  omega

theorem BelowLine.add (h : BelowLine p q a b c) (k : BelowLine p q i j l) :
    BelowLine p q (a+i) (b+j) (c+l) := by
  unfold BelowLine at *
  rw [Nat.mul_add,Nat.mul_add p,Nat.mul_add q]
  omega

theorem BelowLine.strict (h : BelowLine p q a b c) (k : OnLine p q i j l)
    (hp : 0<p+q) (ha : a < i) (hc : c < l) : b < j := by
  have h₁ := Nat.mul_le_mul_left p ha
  have h₂ := Nat.mul_le_mul_left q hc
  rw [Nat.mul_succ] at h₁ h₂
  refine Nat.lt_of_mul_lt_mul_left (show (p+q)*b < (p+q)*j from ?_)
  unfold OnLine at k
  unfold BelowLine at h
  omega

end Aster71.Biv
end
end

/- AsterSecant71 -/
section
/-! The smaller-box column cost is convex under affine change of height. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

variable {L D P Q : ℕ}

theorem OnLine.right (h : OnLine p q a b c) (d : ℕ) :
    OnLine p q (a*d) (b*d) (c*d) := by simpa only [mul_comm d] using h.scale d

theorem OnLine.columns (h : OnLine p q i j l) (a w d : ℕ) :
    BelowLine p q (Contact.columns a w w d i) (Contact.columns a w w d j)
      (Contact.columns a w w d l) := by
  simp only [Contact.columns,BelowLine,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun x _ => h.cut (OnLine.fixed p q (d*x.degree))

def allowed (d L m e : ℕ) :=
  d≤178469 ∧ e*(L+178469-d)+L≤m*178469

theorem allowed.mono (h : allowed d L m e) (hi : i≤L) : allowed d i m e := by
  exact ⟨h.1,(Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
    (Nat.add_le_add_right hi _) _)) hi).trans h.2⟩

theorem allowed.fee (h : allowed d L m e) : e*(L+178469-d)≤m*178469 :=
  (Nat.le_add_right _ _).trans h.2

theorem allowed.limit (h : allowed d L m e) : L≤Contact.limitAt d L m e := by
  have := h.2
  unfold Contact.limitAt
  omega

theorem OnLine.limits (h : OnLine p q i j l) (g : OnLine p q a b c)
    (hi : allowed a i m e) (hj : allowed b j m e) (hl : allowed c l m e) :
    OnLine p q (Contact.limitAt a i m e) (Contact.limitAt b j m e) (Contact.limitAt c l m e) := by
  have he := (h.add (OnLine.fixed p q 178469)).sub g (hi.1.trans (Nat.le_add_left _ _))
    (hj.1.trans (Nat.le_add_left _ _)) (hl.1.trans (Nat.le_add_left _ _))
  exact (OnLine.fixed p q _).sub (he.scale e) hi.fee hj.fee hl.fee

def relaxed (d L b u a w m e δ : ℕ) :=
  let n := Contact.limitAt d L m e
  262144*δ+Contact.columns (a-b) (w-u) (w-u) d (n-L)+d*degBox a w < n*sizeBox a w

theorem relaxed.sound {δ : ℕ} (h : relaxed d L b u a w m e δ) :
    Contact.Gain d L b u a w m e δ :=
  Nat.lt_of_add_lt_add_right (lt_of_lt_of_le h (linear_lower a w d _))

theorem interpolate {δ : ℕ} (h₁ : relaxed d i b u a w m e δ)
    (h₂ : relaxed d l b u a w m e δ) (h₃ : allowed d l m e) (hi : i≤j) (hl : j≤l) :
    Contact.Gain d j b u a w m e δ := by
  obtain ⟨p,q,hp,hg⟩ := weights hi hl
  have ha := h₃.mono (hi.trans hl)
  have hb := h₃.mono hl
  have hx := hg.limits (OnLine.fixed p q d) ha hb h₃
  have he := hx.sub hg ha.limit hb.limit h₃.limit
  have hr := (((OnLine.fixed p q (262144*δ)).below.add
    (he.columns (a-b) (w-u) d)).add (OnLine.fixed p q (d*degBox a w)).below)
  exact relaxed.sound (hr.strict (hx.right _) hp h₁ h₂)

end Aster71.Biv
end
end

/- AsterCoastTrace71 -/
section
/-! Construct each regular contact triangle with its own set of designated grid hits. -/
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Coast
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
  short : D.natDegree≤880
  fits : Contact.Fits fam (131071+D.natDegree)
  sites : ∀ i,IsCoprime D (localX (grid ρ i))
  clean : IsCoprime D S.determinant
  residue : ∀ z∈fam.labels,S.residue D (ρ z) ((fam.g z).map ρ)

namespace Trace
variable (τ : Trace ρ fam D S)
include τ

theorem nonzero : D≠0 := fun he => τ.positive.ne' (by rw [he,Polynomial.natDegree_zero])

theorem hit (hz : z∈fam.labels) (hμ : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hv : eval (state ((fam.g z).map ρ)) H=0)
    (hr : eval (state ((fam.g z).map ρ)) (pderiv 3 H)≠0) :
    ∃ J : Finset I,∃ δ : ℕ,J.card=178469 ∧
      Sprig.Hit (grid ρ) (word ρ fam) J μ H ((fam.g z).map ρ) (locator (grid ρ) J*D)
        (131071+D.natDegree) (178469-(131071+D.natDegree)) δ 47398 := by
  obtain ⟨J,hJ,hits⟩ := chosen ρ fam hz
  have hp : ((fam.g z).map ρ).natDegree ≤ 131071+D.natDegree := (Polynomial.natDegree_map_le ..).trans (τ.fits z hz)
  have hs := regular_sum (grid_inj ρ) hp hits hμ hr
  change (∑ i ∈ J,μ i)+(131071+D.natDegree) ≤ altitude (131071+D.natDegree) H+J.card at hs
  have hn := τ.short
  have hh : (∑ i ∈ J,μ i)≤altitude (131071+D.natDegree) H+(178469-(131071+D.natDegree)) := by
    omega
  obtain ⟨δ,he⟩ := Nat.exists_eq_add_of_le hh
  refine ⟨J,δ,hJ,grid_inj ρ,by omega,hp,?_,hits,?_,hμ,he.symm,hv,hr⟩
  · refine (Polynomial.natDegree_mul_le ..).trans ?_
    rw [locator_degree,hJ]
    omega
  · intro i hi
    rw [Polynomial.eval_mul,(locator_eval _ _ (grid_inj ρ) i).mpr hi,zero_mul]

theorem cost_eq (ha : Biv.allowed (131071+D.natDegree)
    (altitude (131071+D.natDegree) H) m e) (hc : J.card=178469) (a : ℕ) :
    limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e + D.natDegree*a +
      e*(altitude (131071+D.natDegree) H+(178469-(131071+D.natDegree))) =
      m*J.card+D.natDegree*a := by
  rw [hc,←Nat.add_sub_assoc ha.1]
  unfold limitAt
  have h := ha.fee
  omega

end Trace
end Aster71.Coast
end
end

/- AsterCoastContact71 -/
section
/-! Read the rational-span interpolation output on the regular part of the common factor. -/
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Coast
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

theorem Trace.triangle (τ : Trace ρ fam D S)
    (hh : Terminal fam jets R H)
    (hμ : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hφ : principal φ (toE H))
    (ha : Biv.allowed (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e)
    (hy : y ∈ towerSpace φ (grid ρ) (word ρ fam) (fun i => m-e*μ i) H D
      (S.swap l) l a w (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a) r)
    (hz : z ∈ clearSet (toE H) jets (hits fam jets H))
    (h₁ : 47398*j+D.natDegree*i≤r) (h₂ : hazard (Raw.index H)*j≤e) :
    y ∈ Sprig.touch φ (jets z) (algebraMap E Φ (lifted E (ρ z))) i (j+1) := by
  obtain ⟨hz',hr⟩ := mem_filter.mp hz
  obtain ⟨hl,hv⟩ := mem_filter.mp hz'
  rw [pderiv_map] at hr
  obtain ⟨J,δ,hc,ctx⟩ := τ.hit hl hμ (read_zero.mp hv) (mt read_zero.mpr hr)
  have hε : hazard (Raw.index H)=1 ∧ Raw.index H≤5 ∨ hazard (Raw.index H)=2 := by
    unfold hazard
    split <;> omega
  have hzero : φ (toE H)=0 := (hφ _).mpr dvd_rfl
  have hne := mul_ne_zero (locator_ne (grid ρ) J) τ.nonzero
  exact ctx.triangle hne hzero (bounds hh.pair).2.2.2.1 hε τ.nonzero
    (dvd_mul_left ..) (fun i _ => τ.sites i) τ.clean (τ.residue z hl)
    (τ.cost_eq ha hc a) h₁ h₂ hy

end Aster71.Coast
end
end

/- AsterCoastCorners71 -/
section
/-! Interpolate the pole surplus on the trapezoid of allowable heights and pole degrees. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Coast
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

theorem allowed_down (ha : allowed 131071 j m e) (hl : L≤j) (hh : h≤880) :
    allowed (131071+h) L m e := by
  have hx := Nat.mul_le_mul_left e (show L+178469-(131071+h)≤j+178469-131071 by omega)
  exact ⟨by omega,(Nat.add_le_add hx hl).trans ha.2⟩

theorem lower_line (hh : h≤880) (hline : OnLine p q 0 h 880) (hi : i=131071*b ∨ 131951*b≤ i) :
    OnLine p q i (max i ((131071+h)*b)) (max i (131951*b)) := by
  rcases hi with hi|hi
  · rw [hi,max_eq_right (Nat.mul_le_mul_right b (Nat.le_add_right ..)),
      max_eq_right (Nat.mul_le_mul_right b (by decide : 131071≤131951))]
    exact ((OnLine.fixed p q 131071).add hline).right b
  · have hx := (Nat.mul_le_mul_right b (show 131071+h≤131951 by omega)).trans hi
    rw [max_eq_left hx,max_eq_left hi]
    exact OnLine.fixed ..

end Aster71.Coast
end
end

/- AsterCoastTrapezoid71 -/
section
/-! Four verified corners imply all integer heights on each step. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Coast
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

open Biv Banner Contact
variable {L δ : ℕ}

theorem Good.trapezoid (hs : allowed 131071 j m e)
    (hi : i=131071*b ∨ 131951*b≤ i) (hj : max i (131951*b)≤j)
    (h₀ : Good b u a w l m e δ c i 0) (h₁ : Good b u a w l m e δ c (max i (131951*b)) 880)
    (h₂ : Good b u a w l m e δ c j 0) (h₃ : Good b u a w l m e δ c j 880)
    (hh : h≤880) (hl : i≤L) (hr : L≤j) (hd : (131071+h)*b≤L) :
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

end Aster71.Coast
end
end

/- AsterCoastFinance71 -/
section
/-! Check a finite list of pole interpolation intervals together with its common tail budget. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Coast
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
  decide (d≤e ∧ (i=131071*b ∨ 131951*b≤ i) ∧ max i (131951*b)≤j ∧
    e*(j+178469-131071)+j+131071*(a-b)≤m*178469) &&
    corner b u a w l m e δ c i 0 && corner b u a w l m e δ c (max i (131951*b)) 880 &&
    corner b u a w l m e δ c j 0 && corner b u a w l m e δ c j 880 &&
    meterTest b u a w m e δ

def Funds (b u a w l d c L h : ℕ) :=
  ∃ m e δ,d≤e ∧ allowed (131071+h) L m e ∧ Funding b u L h l a w m e δ c

theorem Block.sound {x : Block} (p : Page b u a w l d c)
    (hx : x.passes b u a w l d c i=true) (hh : h≤880) (hl : i≤L) (hr : L≤x.top)
    (hd : (131071+h)*b≤L) :
    Funds b u a w l d c L h := by
  rcases x with ⟨m,e,j,δ⟩
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq] at hx
  obtain ⟨⟨⟨⟨⟨⟨he,hi,hj,hk⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩ := hx
  change L≤j at hr
  have ha : allowed 131071 j m e := ⟨by decide,(Nat.le_add_right ..).trans hk⟩
  have hw : L+131071*(a-b)≤limitAt (131071+h) L m e := by
    have hv := Nat.mul_le_mul_left e (show L+178469-(131071+h)≤j+178469-131071 by omega)
    unfold limitAt
    omega
  exact ⟨m,e,δ,he,allowed_down ha hr hh,meter_sound hm,p.large,p.residual,p.labels,hw,
    Good.trapezoid ha hi hj (corner_sound p.large p.residual h₀)
      (corner_sound p.large p.residual h₁) (corner_sound p.large p.residual h₂)
      (corner_sound p.large p.residual h₃) hh hl hr hd⟩

def finance (b u a w l d c : ℕ) : ℕ → List Block → Bool
  | i,[] => decide ((b+u)*178469< i)
  | i,x::xs => x.passes b u a w l d c i && finance b u a w l d c (x.top+1) xs

theorem finance_sound {xs : List Block} (p : Page b u a w l d c)
    (hx : finance b u a w l d c i xs=true) (hh : h≤880) (hl : i≤L) (hr : L≤(b+u)*178469)
    (hd : (131071+h)*b≤L) : Funds b u a w l d c L h := by
  induction xs generalizing i with
  | nil =>
    rw [finance,decide_eq_true_eq] at hx
    omega
  | cons x xs ih =>
    rw [finance,Bool.and_eq_true] at hx
    by_cases h : L≤x.top
    · exact x.sound p hx.1 hh hl h hd
    exact ih hx.2 (by omega)

def Plan (b u : ℕ) := ∃ a w l d c,Page b u a w l d c ∧
  ∀ h L,h≤880 → (131071+h)*b≤L → L≤(b+u)*178469 → Funds b u a w l d c L h

theorem plan {xs : List Block} (p : Page b u a w l d c)
    (hx : finance b u a w l d c (131071*b) xs=true) : Plan b u := by
  refine ⟨a,w,l,d,c,p,fun h L hh hd hr => finance_sound p hx hh ?_ hr hd⟩
  exact (Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd

end Aster71.Coast
end
end

/- AsterCoastClosure71 -/
section
/-! Fund the simultaneous interpolant and eliminate all possible tails. -/
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Coast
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

theorem lower_width (hh : Terminal fam jets R H) :
    start (Raw.index H) ≤ Banner.width (toE H) := by
  unfold start
  split
  · rename_i h
    exact Plane.mixed_width (hh.mixed h)
  exact Plane.partial_width hh.full.derivative

theorem Trace.close (τ : Trace ρ fam D S) (g : Source ρ fam R E)
    (hh : Terminal fam jets R H) (hp : Plan H.totalDegree (Raw.index H)) : False := by
  let d := 131071+D.natDegree
  have hd : d≤131951 := (Nat.add_le_add_left τ.short 131071)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178469 := by
    by_contra! he
    exact hh.high.not_ge (tall_cost hh.toRich g he.le hd τ.fits).le
  obtain ⟨a,w,l,d₀,c,p,hfund⟩ := hp
  obtain ⟨m,e,δ,he,hallow,hF⟩ := hfund D.natDegree (altitude d H)
    τ.short (altitude_degree d hh.prime.ne_zero) hL
  have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
  obtain ⟨r,hr,hs⟩ := p.supply _ (lower_width hh) hq
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Banner.interpolate hh.toAtom τ.positive
    (π:=S.swap l) (fun P hv => S.stable P hv) hμ IRSProfile.card_index hφ hF hr
  obtain ⟨table⟩ := g.table
  exact reject hh.full table hh.large hh.pair (hh.toAtom.short g.seed) hh.mixed hφ hf
    ρ h₀ hroof p (hs n hn) τ.short he
    (fun z hz i j h₁ h₂ => τ.triangle hh hμ hφ hallow hy hz h₁ h₂)

end Aster71.Coast
end
end

/- AsterCoastChord71 -/
section
/-! Pass a chord to a split divisor of degree exactly equal to the gap. -/
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Coast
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

theorem chord_trace [IsAlgClosed k] (ρ : K →+* k)
    (h : Chord fam.r fam.g fam.labels B V F a w₀)
    (lo : a+1≤B.natDegree) (hi : B.natDegree≤a+880) :
    ∃ D,Trace ρ fam D (axis ρ F V w₀) := by
  have ht : B.natDegree-a ≤ (B.map ρ).natDegree := by
    rw [Polynomial.natDegree_map]
    exact Nat.sub_le ..
  obtain ⟨D,hD,he⟩ := split_factor ht
  refine ⟨D,by omega,by omega,?_,?_,?_,?_⟩
  · intro z hz
    exact (h.degree z hz).trans (by omega)
  · intro i
    apply IsCoprime.of_isCoprime_of_dvd_left _ hD
    apply IsCoprime.symm
    refine (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr ?_
    intro hx
    have hv : (B.map ρ).eval (grid ρ i)=0 := Polynomial.dvd_iff_isRoot.mp hx
    rw [grid,Polynomial.eval_map_apply] at hv
    exact (h.sites i) (ρ.injective (hv.trans (map_zero ρ).symm))
  · have ha := (Polynomial.isCoprime_map ρ).mpr (h.clean w₀ h.anchor)
    rw [h.affine w₀,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C] at ha
    exact IsCoprime.of_isCoprime_of_dvd_left
      (((Polynomial.isCoprime_map ρ).mpr h.slope).mul_right ha) hD
  · intro z hz
    have ht := (Polynomial.map_dvd_map' ρ).mpr (h.residue z hz)
    rw [h.affine z,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,map_sub ρ,
      Polynomial.map_mul,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C] at ht
    unfold Axis.residue Axis.factorAt axis
    dsimp only
    apply hD.trans
    convert dvd_neg.mpr ht using 1
    rw [map_sub]
    ring

end Aster71.Coast
end
end

/- AsterCoastRunning71 -/
section
/-! Evaluate each secant only on its own interval of rows. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Coast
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

end Aster71.Coast
end
end

/- AsterCoastTest5From13To17WD71 -/
section
/-! Certified tail increments and pole radii for terminal surfaces. -/
set_option maxHeartbeats 16000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Coast
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

theorem pole5_13 : Page 13 5 9464 4130 63000 140 63695683810083250 := by
  refine run_page (i:=172) (x:=557796) (xs:=[
    ⟨268,584747⟩,
    ⟨365,633122⟩,
    ⟨559,749652⟩,
    ⟨752,879747⟩,
    ⟨946,1019862⟩,
    ⟨1139,1165913⟩,
    ⟨1333,1317625⟩,
    ⟨1720,1630298⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 5≤q at hi
  interval_cases q <;> decide +kernel

theorem pole5_14 : Page 14 5 9464 4277 63000 140 73979753521267090 := by
  refine run_page (i:=181) (x:=587668) (xs:=[
    ⟨281,615420⟩,
    ⟨381,665025⟩,
    ⟨581,784623⟩,
    ⟨981,1062814⟩,
    ⟨1381,1369618⟩,
    ⟨1782,1692854⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 5≤q at hi
  interval_cases q <;> decide +kernel

theorem pole5_15 : Page 15 5 9464 4424 63000 140 85533615534148540 := by
  refine run_page (i:=191) (x:=617514) (xs:=[
    ⟨294,646078⟩,
    ⟨397,696918⟩,
    ⟨604,820235⟩,
    ⟨1017,1106525⟩,
    ⟨1430,1422434⟩,
    ⟨1843,1754627⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 5≤q at hi
  interval_cases q <;> decide +kernel

theorem pole5_16 : Page 16 5 9464 4571 63000 140 98652865919503790 := by
  refine run_page (i:=200) (x:=647341) (xs:=[
    ⟨413,728803⟩,
    ⟨626,855209⟩,
    ⟨1052,1149519⟩,
    ⟨1478,1474490⟩,
    ⟨1904,1816433⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 5≤q at hi
  interval_cases q <;> decide +kernel

theorem pole5_17 : Page 17 5 9464 4718 63000 140 113109210548596910 := by
  refine run_page (i:=209) (x:=677151) (xs:=[
    ⟨318,706503⟩,
    ⟨428,760144⟩,
    ⟨648,890186⟩,
    ⟨867,1035716⟩,
    ⟨1087,1192532⟩,
    ⟨1306,1356311⟩,
    ⟨1526,1526573⟩,
    ⟨1965,1878270⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 5≤q at hi
  interval_cases q <;> decide +kernel

end Aster71.Coast
end
end

/- AsterCoastSum5From13To17WD71 -/
section
/-! Verified height intervals finance every required interpolation. -/
set_option maxHeartbeats 14000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Coast
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

theorem financing5_13 : Plan 13 5 :=
  plan (xs:=[
    ⟨9013,197,1820462,188164361824650⟩,
    ⟨9089,191,1949477,195248049158381⟩,
    ⟨9135,184,2069411,201818460964746⟩,
    ⟨9268,185,2185645,208452464141065⟩,
    ⟨9318,179,2309654,215235779697269⟩,
    ⟨9359,173,2432985,222014838588176⟩,
    ⟨9463,172,2554610,228888226144326⟩,
    ⟨9526,168,2682726,235946165990514⟩,
    ⟨9554,162,2813879,243127604319507⟩,
    ⟨9590,157,2945089,250372486495729⟩,
    ⟨9725,158,3077799,257916644541982⟩,
    ⟨9754,153,3212442,265322791488468⟩]) pole5_13 (by decide +kernel)

theorem financing5_14 : Plan 14 5 :=
  plan (xs:=[
    ⟨9298,196,2088801,218983107088458⟩,
    ⟨9302,182,2256127,228696252650582⟩,
    ⟨9483,183,2419167,238932887210394⟩,
    ⟨9565,177,2584525,248920696232483⟩,
    ⟨9638,171,2752082,259036579630258⟩,
    ⟨9719,166,2922462,269367862310470⟩,
    ⟨9794,161,3096749,279933086471498⟩,
    ⟨9861,156,3273043,290614118564930⟩,
    ⟨9869,151,3390911,297672076564141⟩]) pole5_14 (by decide +kernel)

theorem financing5_15 : Plan 15 5 :=
  plan (xs:=[
    ⟨9495,193,2303739,249701431445478⟩,
    ⟨9542,179,2533205,264357527225138⟩,
    ⟨9670,173,2753479,279013740745381⟩,
    ⟨9796,168,2969405,293436107406650⟩,
    ⟨9804,157,3188472,307555718371161⟩,
    ⟨9925,153,3412747,322499763824928⟩,
    ⟨9959,148,3569380,332815276277487⟩]) pole5_15 (by decide +kernel)

theorem financing5_16 : Plan 16 5 :=
  plan (xs:=[
    ⟨9656,189,2505155,282494856260964⟩,
    ⟨9754,176,2791445,302664818382610⟩,
    ⟨9813,164,3061722,321733935659527⟩,
    ⟨9989,160,3334064,341653226263347⟩,
    ⟨10032,150,3608824,361093239530465⟩,
    ⟨10044,145,3747849,371037945315449⟩]) pole5_16 (by decide +kernel)

theorem financing5_17 : Plan 17 5 :=
  plan (xs:=[
    ⟨9915,192,2705657,319764262402976⟩,
    ⟨9957,173,3049357,344995734341246⟩,
    ⟨10068,162,3379875,370481187001489⟩,
    ⟨10159,152,3710028,395972099241021⟩,
    ⟨10122,142,3926318,412293445462999⟩]) pole5_17 (by decide +kernel)

end Aster71.Coast
end
end

/- AsterCoastGroups71 -/
section
/-! Split lengthy lists of interpolation intervals into bounded kernel checks. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Coast
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

def Coverage (b u a w l d c i j : ℕ) :=
  ∀ h L,h≤880 → (131071+h)*b≤L → i≤L → L<j → Funds b u a w l d c L h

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
    (hg : Coverage b u a w l d c (131071*b) ((b+u)*178469+1)) : Plan b u := by
  refine ⟨a,w,l,d,c,p,fun h L hh hd hr => hg h L hh hd ?_ (Nat.lt_succ_of_le hr)⟩
  exact (Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd

end Aster71.Coast
end
end

/- AsterCoastTest6From2To8WD71 -/
section
/-! Certified tail increments and pole radii for terminal surfaces. -/
set_option maxHeartbeats 16000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Coast
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

theorem pole6_2 : Page 2 6 8376 3019 31000 118 35722044460652040 := by
  refine run_page (i:=144) (x:=462801) (xs:=[
    ⟨3019,2704685⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel

theorem pole6_3 : Page 3 6 8376 3050 31000 118 38053996607550750 := by
  refine run_page (i:=147) (x:=472099) (xs:=[
    ⟨3050,2733364⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel

theorem pole6_4 : Page 4 6 8376 3081 31000 118 40510656731943220 := by
  refine run_page (i:=150) (x:=481385) (xs:=[
    ⟨3081,2762047⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel

theorem pole6_5 : Page 5 6 8376 3112 31000 118 43097077047810360 := by
  refine run_page (i:=153) (x:=490659) (xs:=[
    ⟨3112,2790736⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel

theorem pole6_6 : Page 6 6 8376 3143 31000 118 43912504611364020 := by
  refine run_page (i:=156) (x:=499922) (xs:=[
    ⟨1649,1548857⟩,
    ⟨3143,2819869⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel

theorem pole6_7 : Page 7 6 8376 3174 31000 118 46654804202106090 := by
  refine run_page (i:=159) (x:=509174) (xs:=[
    ⟨1666,1566301⟩,
    ⟨3174,2849144⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel

theorem pole6_8 : Page 8 6 8376 3210 31000 118 50371090667708860 := by
  refine run_page (i:=170) (x:=545530) (xs:=[
    ⟨1690,1599541⟩,
    ⟨3210,2888912⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel

end Aster71.Coast
end
end

end
