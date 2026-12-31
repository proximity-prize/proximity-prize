import ProximityPrize.SubmissionLower.QuadLoomFluxScale51
import ProximityPrize.SubmissionLower.QuadLoomFluxScale71
import ProximityPrize.SubmissionLower.QuadLoomFluxScale72
import ProximityPrize.SubmissionLower.QuadLoomFluxScale73
import ProximityPrize.SubmissionLower.QuadLoomFluxScale74
import ProximityPrize.SubmissionLower.QuadLoomFluxScale75
import ProximityPrize.SubmissionLower.QuadLoomFluxScale76
import ProximityPrize.SubmissionLower.QuadLoomFluxScale62W
import ProximityPrize.SubmissionLower.QuadTensorPlait
import ProximityPrize.SubmissionLower.QuadPadExtend
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency true
open Polynomial Finset Cramer Cramer.Flux
open MvPolynomial (degreeOf)
open scoped Classical
variable {k ι : Type} [Field k] [CharP k 2130706433] [Infinite k]
    {Γ : Finset k} {g : k → k[X]} {S T : k → k} {I : Finset ι} {site value : ι → k}
    {A B : Form k} {e w : ℕ} {W : Fin 4 → Fin 4 → k[X]}
    {H : k[X][X]} {D E : (Flux.R k)[X]} {F : Flux.R k}
open Cross
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000
private theorem join7 {L : Type} [Field L] {f g h₀ : Polynomial (Polynomial L)}
    (h : IsRelPrime f h₀) (i : IsRelPrime g h₀) : IsRelPrime (f*g) h₀ := h.mul_left i


theorem Firm.flux_high7 (h : Firm Γ g S T I site value A B)
    (hd : 7=max (degreeOf 1 A) (degreeOf 1 B+1)) (hB : (polar k B).natDegree=6)
    (hp : Plucker B W w)
    (t : Flux.Track A B (energy A W) w) (ho : Operates A B W)
    (hD : plate B≠0) (hE : energy A W≠0) :
    ∃ H D F, Parts I site value B w H D F ∧ IsRelPrime D (energy A W) ∧
      ¬ IsRelPrime (liftPlane H) (energy A W) := by
  obtain ⟨H,D,F,z,hf⟩ := hp.pure_parts h.den.2 h.sites value
  have hr := ho.pure hp hD hE z.hq hf
  refine ⟨H,D,F,z,hr,?_⟩
  intro hn
  have h₃ := join7 hn hr
  have hk : (liftPlane H).natDegree+D.natDegree=6 := by
    rwa [z.eq,natDegree_C_mul z.hu,natDegree_mul z.hp.ne_zero z.hq.ne_zero] at hB
  obtain ⟨μ,r,m,hu,hl,hq,h₁,h₂⟩ := z.river h hp t (by decide : 4≤6) (by decide)
    hd hB h₃ ⟨65,59,10522,46,140,18⟩ ⟨232,226,10265,168,289,0⟩ (by decide) (by decide)
  have := z.hpos
  have hx : D.natDegree≤6 := by omega
  have hy : 1≤D.natDegree := by omega
  generalize hz : D.natDegree = q at hk hq hx hy
  interval_cases q
  · rw [show (liftPlane H).natDegree=5 by omega] at hq
    exact hq.scale71 hu hl h.size h₁ h₂
  · rw [show (liftPlane H).natDegree=4 by omega] at hq
    exact hq.scale72 hu hl h.size h₁ h₂
  · rw [show (liftPlane H).natDegree=3 by omega] at hq
    exact hq.scale73 hu hl h.size h₁ h₂
  · rw [show (liftPlane H).natDegree=2 by omega] at hq
    exact hq.scale74 hu hl h.size h₁ h₂
  · rw [show (liftPlane H).natDegree=1 by omega] at hq
    exact hq.scale75 hu hl h.size h₁ h₂
  · rw [show (liftPlane H).natDegree=0 by omega] at hq
    exact hq.scale76 hu hl h.size h₁ h₂

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cramer.Flux
section
open Polynomial Filter
open scoped Classical
section
open Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
def Mark.boost (a : Mark) (u : ℕ) :=
  if a.r<a.l ∧ a.t=0 ∧ 2≤u ∧ a.s+a.r+1=u ∧ a.v+a.l=u then 1 else 0

structure Draft {ι : Type*} (I : Finset ι) (μ : ι → ℕ) (p q N h m : ℕ)
    (a : ι → Mark) (x y w : ℕ) : Prop where
  site : ∀i∈I, (a i).good p q (μ i)
  space : x+y+(∑i∈I,(a i).t) ≤ h
  static : (∑i∈I,(a i).fee) ≤ (p-1)*(p*N+2*x)
  dynamic : q*w+(∑i∈I,(a i).price) ≤ q^2*N+2*q*y
  turn : (∑i∈I,(a i).boost (μ i)) ≤ m+q*w
  line : p=1 → (∑i∈I,μ i*(a i).s) ≤ (p+q+1)*N+h+(p+q+1)*x


def markNone : Benefit := ⟨fun _ _ _ => 0,0,0,0⟩
def markOne (d:ℕ) : Benefit := ⟨fun u s _ => u*s,d,1,d⟩
def markLow (d:ℕ) : Benefit := ⟨fun u _ v => if v=3 then u else 0,d,1,d⟩
def Award {ι:Type} (z : Benefit) (I : Finset ι) (μ : ι → ℕ)
    (p q N h m : ℕ) :=
  ∃ (a:ι → Mark) (x y w:ℕ), Draft I μ p q N h m a x y w ∧
    (∑i∈I,z.gain (μ i) (a i).s (a i).v) ≤ z.n*N + z.h*h + z.x*x

def Wage.extraD (b : Wage) (z : Benefit) (u : ℕ) (a : Mark) :=
  b.t*a.t + b.c*a.fee + b.d*a.price + b.f*z.gain u a.s a.v + b.k*a.boost u

abbrev Wage.soundD (b : Wage) (z : Benefit) (p q : ℕ) :=
  b.c*(p-1)*2 + b.f*z.x ≤ b.t ∧
  b.d*(2*q) ≤ b.t ∧ b.k*q ≤ b.d*q

variable {ι : Type} {I : Finset ι} {μ : ι → ℕ} {a : ι → Mark} {b : Wage} {g : Benefit}
    {p q N h m w x y : ℕ}

theorem Draft.added (z : Draft I μ p q N h m a x y w) (hb : b.soundD g p q)
    (h₀ : (∑i∈I,g.gain (μ i) (a i).s (a i).v) ≤ g.n*N+g.h*h+g.x*x) :
    (∑i∈I,b.extraD g (μ i) (a i)) ≤ b.top g p q N h m := by
  obtain ⟨hx,hy,hw⟩ := hb
  have hf' := Nat.mul_le_mul_left b.f h₀
  have hk' := Nat.mul_le_mul_left b.k z.turn
  have h₁ := Nat.mul_le_mul_right x hx
  have h₂ := Nat.mul_le_mul_right y hy
  have h₃ := Nat.mul_le_mul_right w hw
  have h₄ := Nat.mul_le_mul_left b.t z.space
  have h₅ := Nat.mul_le_mul_left b.c z.static
  have h₆ := Nat.mul_le_mul_left b.d z.dynamic
  simp only [Wage.extraD,Wage.top,sum_add_distrib,←mul_sum]
  simp only [mul_add,add_mul,←mul_assoc] at h₁ h₂ h₃ h₄ h₅ h₆ hf' hk' ⊢
  omega


abbrev InspectD (b : Wage) (g : Benefit) (p q : ℕ) (v : ℕ → ℕ) :=
  ∀ u : Fin (p+q+3), ∀ s l : Fin (p+1), ∀ r j : Fin (q+1), ∀ z : Bool,
    s.val ≤ l.val → (s.val=0 → l.val=0) → r.val ≤ j.val → (r.val=0 → j.val=0) →
    (z=true → u.val-1 ≤ s.val+r.val ∧ u.val ≤ l.val+j.val) →
    v u.val ≤ b.extraD g u.val ⟨s,r,l,j,minimumT u s r z⟩

theorem InspectD.le {v : ℕ → ℕ} (hc : InspectD b g p q v) {u : ℕ} {a : Mark}
    (hu : u ≤ p+q+2) (ha : a.good p q u) :
    v u ≤ b.extraD g u a := by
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
  simp only [Wage.extraD,Mark.fee,Mark.price,Mark.boost,ht,hn,
    false_and,and_false,if_false]
  have h := Nat.mul_le_mul_left b.t h'
  omega

section
variable {ι : Type} {I : Finset ι} {μ : ι → ℕ} {p q h m f g c : ℕ}
    {u v : Frame} {b : Wage} {r : ℕ → ℕ}

theorem Award.dual {a : Benefit} (z : Award a I μ p q 132162 h m)
    (hu : ∀i∈I,μ i≤p+q+2)
    (h₁ : u.draw I μ (p+q+1) h m) (h₂ : v.draw I μ (p+q+1) h m)
    (hb : b.soundD a p q) (hc : InspectD b a p q r)
    (hf : ∀ i:ℕ, i ≤ p+q+2 →
      f*u.right (p+q+1) i + g*v.right (p+q+1) i ≤
      f*u.left (p+q+1) i + g*v.left (p+q+1) i + r i + c) :
    f*u.start (p+q+1) h m I.card + g*v.start (p+q+1) h m I.card ≤
    f*u.finish (p+q+1) h I.card + g*v.finish (p+q+1) h I.card +
      b.top a p q 132162 h m + I.card*c := by
  obtain ⟨A,x,y,w,ha,hb'⟩ := z
  have ht := ha.added hb hb'
  have h₃ := sum_le_sum (s:=I) fun i hi => (hf _ (hu i hi)).trans
    (Nat.add_le_add_right (Nat.add_le_add_left (hc.le (hu i hi) (ha.site i hi)) _) _)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,←mul_sum] at h₃
  unfold Frame.draw at h₁ h₂
  have h₄ := Nat.mul_le_mul_left f h₁
  have h₅ := Nat.mul_le_mul_left g h₂
  simp only [mul_add] at h₄ h₅
  omega
end
end
section
open Tensor Koala29.Contact.Syl Finset
section
variable {K ι : Type} [Field K] {P Q A J G : (Polynomial K)[X]} {U : (Polynomial K)} {p q N h x y w m : ℕ}
    {I : Finset ι} {site value : ι → K} {μ : ι → ℕ} {a : ι → Mark}
set_option maxHeartbeats 1700000
set_option maxRecDepth 10000
theorem Records.low (z : Records I site value P Q U a)
    (hi : Set.InjOn site ↑I) (hp : P.IsPrimitive) (hd : P.natDegree=3) (hq : Q.natDegree=q)
    (hx : weighted P N (3*N+x)) (ha : A.natDegree≤(3+q+1)) (hw : weighted A N ((3+q+1)*N+h))
    (hr : IsRelPrime P A) (hc : gates I site value μ A (C U*(P*Q)))
    (hj : J.natDegree=1) (hg : G.natDegree=2) (he : P=J*G) :
    (∑i∈I,(markLow (3+q+1)).gain (μ i) (a i).s (a i).v) ≤ (3+q+1)*N+h+(3+q+1)*x := by
  have hJ := ne_zero_of_natDegree_gt (by omega : 0<J.natDegree)
  have hG := ne_zero_of_natDegree_gt (by omega : 0<G.natDegree)
  have h₁ := hr.of_dvd_left (show J∣P from ⟨G,he⟩)
  have hn := Koala29.Contact.resultant_ne_of_isRelPrime (by omega : 0<J.natDegree) ha h₁
  have h₂ := crest_floor (N:=N) hG
  rw [hg] at h₂
  have h₃ : weighted J N (1*N+x) := by
    rw [←crest_weighted_iff,he,crest_mul hJ hG] at hx
    rw [←crest_weighted_iff]
    omega
  rw [hj] at hn
  have hb := degree_resultant h₃ hw
  refine (charge_length hn hi ?_).trans (hb.trans (by omega))
  intro i hI
  have ht := moved_resultant (R:=J) (site i) (value i) ha
  rw [hj] at ht
  rw [←xd_taylor,←ht]
  simp only [markLow]
  split
  · rename_i hv
    have ha' := (z i hI).1
    rw [hv] at ha'
    rw [←mul_one (μ i)]
    refine linear_result (V:=moved (site i) (value i) (C U*(G*Q)))
      (by rw [moved_natDegree,hj]) ?_ (by decide) (ha'.linear _ _ hp hj hg he) ?_
    · rw [moved_natDegree]
      have h₄ := natDegree_C_mul_le U (G*Q)
      have h₅ := natDegree_mul_le (p:=G) (q:=Q)
      omega
    intro hu
    have h₄ := (hc i hI).2.2 hu
    rw [←map_mul,show J*(C U*(G*Q)) = C U*(P*Q) by rw [he];ring]
    exact h₄
  simp

theorem Records.call (z : Records I site value P Q U a)
    (hp : P.IsPrimitive) (hq : Q.IsPrimitive) (hd : P.natDegree=p) (he : Q.natDegree=q)
    (hu : U≠0) (hl : 2≤p+q) (hc : gates I site value μ A (C U*(P*Q))) :
    (∀i∈I,(a i).good p q (μ i)) ∧
    (∑i∈I,(a i).boost (μ i)) ≤
      (I.filter fun i => boundPoint (P*Q) Q U (site i) (value i) (μ i)).card := by
  have h (i : ι) (hi : i∈I) : (a i).good p q (μ i) ∧
      (a i).boost (μ i) ≤
        if boundPoint (P*Q) Q U (site i) (value i) (μ i) then 1 else 0 := by
    obtain ⟨h₁,h₂,ht⟩ := z i hi
    unfold Mark.good Mark.boost
    rw [ht]
    refine ⟨(spot hd he hl hp hq hu h₁ h₂ (hc i hi).2.1 (vertical_contact (hc i hi).2.2)).1,?_⟩
    split
    · rename_i h'
      obtain ⟨hr',h⟩ := h'
      have hv := mul_ne_zero (moved_full (site i) (value i) hp) (moved_full (site i) (value i) hq)
      rw [h₁.vert,h₂.vert,←rootMultiplicity_mul hv,←fiber_mul,←map_mul] at h
      have h₃ := h₁.ord.mul h₂.ord
      rw [←map_mul] at h₃
      have h₄ : fiber (moved (site i) (value i) (P*Q))≠0 := by rw [map_mul,fiber_mul];exact hv
      have hr : eligible (P*Q) U (site i) (value i) (μ i) := by
        refine ⟨h.1,h.2.1,?_,?_,?_,?_⟩
        · rw [show μ i-1=(a i).s+(a i).r by omega]
          exact h₃.low
        · rw [vertical_equiv,← h.2.2.2]
          simpa using pow_rootMultiplicity_dvd (fiber (moved (site i) (value i) (P*Q))) 0
        · rw [← h.2.2.1]
          exact h₃.high
        intro hh
        have hw := (le_rootMultiplicity_iff h₄).mpr
          (by rw [map_zero,sub_zero];exact vertical_equiv.mp hh.2.1 :
            («X»-C (0:K))^(μ i-1+2) ∣ fiber (moved (site i) (value i) (P*Q)))
        omega
      have he : boundPoint (P*Q) Q U (site i) (value i) (μ i) := by
        refine ⟨hr,(a i).r,h₂.ord,?_⟩
        rw [vertical_equiv]
        have hy : (a i).r+1 ≤ (fiber (moved (site i) (value i) Q)).rootMultiplicity 0 :=
          by rw [←h₂.vert]; omega
        simpa using (le_rootMultiplicity_iff (moved_full (site i) (value i) hq)).mp hy
      rw [if_pos he]
    exact Nat.zero_le _
  refine ⟨fun i hi => (h i hi).1,?_⟩
  have hh := sum_le_sum (s:=I) fun i hi => (h i hi).2
  simpa only [←sum_filter,sum_const,smul_eq_mul,mul_one] using hh

theorem Records.wrap (z : Records I site value P Q U a)
    (hi : Set.InjOn site ↑I) (hp : P.IsPrimitive) (hq : Q.IsPrimitive)
    (hd : P.natDegree=p) (he : Q.natDegree=q) (hu : U≠0) (hl : 2≤p+q)
    (hc : gates I site value μ A (C U*(P*Q)))
    (ha : A.natDegree≤p+q+1) (hw : weighted A N ((p+q+1)*N+h))
    (hr : IsRelPrime P A) (hb : ∀j:ℕ, 0<j → j≤p+q → (j:K)≠0)
    (hf : 2≤p → IsRelPrime P P.derivative)
    (hx : weighted P N (p*N+x)) (hy : weighted (C U*Q) N (q*N+(y+U.natDegree)))
    (hh : x+y+U.natDegree ≤ h) (hD : D2 I site value Q U q w)
    (he' :
      (I.filter fun i => boundPoint (P*Q) Q U (site i) (value i) (μ i)).card ≤ m+q*w)
    : ∃ y, Draft I μ p q N h m a x y w := by
  obtain ⟨h₁,h₂⟩ := z.call hp hq hd he hu hl hc
  have hs : (∑i∈I,(a i).t) ≤ U.natDegree := by
    refine charge_length hu hi (fun i h => ?_)
    rw [(z i h).2.2]
    exact pow_rootMultiplicity_dvd U _
  let b := U.natDegree - (∑i∈I,(a i).t)
  refine ⟨y+b,h₁,by unfold b;omega,z.stat hi hp hd hx (fun _ => hb p (by omega) (by omega)) hf,
    ?_,h₂.trans he',?_⟩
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
variable {p q N h : ℕ} {ι : Type}
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
structure GrantD (I : Finset ι) (μ : ι→ℕ) (p q N h m:ℕ) : Prop where
  base : Award markNone I μ p q N h m
  one : p=1 → Award (markOne (p+q+1)) I μ p q N h m
  two : p=2 → q=3 → Award mark2 I μ p q N h m
  three : p=3 → Award mark3 I μ p q N h m ∨ Award (markLow (p+q+1)) I μ p q N h m

variable {k : Type} [Field k] [Infinite k] [CharP k 2130706433] {B : Form4 k} {T : Fin 4 → Fin 4 → k[X]} {w : ℕ}
    {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}
    {H : k[X][X]} {D A : (R k)[X]} {F : R k} {m : ℕ}

theorem Parts.grantD (z : Parts I site value B w H D F) (g : Plucker B T w)
    (hb : MvPolynomial.degreeOf 2 B ≤ 1 ∧ MvPolynomial.degreeOf 3 B ≤ 1)
    (hi : Set.InjOn site ↑I) (hd : (liftPlane H).natDegree=p) (he : D.natDegree=q)
    (hl : 3≤p+q) (hc : gates I (fun i => Aster71.Plane.Cramer.incl k (site i)) (fun i => Aster71.Plane.Cramer.incl k (value i))
      μ A (polar k B))
    (ha : A.natDegree≤p+q+1) (hw : weighted A N ((p+q+1)*N+h))
    (hh : weighted (polar k B) N ((p+q+1)*N+h-N)) (hr : IsRelPrime A (polar k B))
    (ht : ∀j:ℕ, 0<j → j≤p+q → (j:Frozen k)≠0)
    (hf : 2≤p → IsRelPrime (liftPlane H) (liftPlane H).derivative)
    (hy :
      (I.filter fun i => boundPoint (liftPlane H * D) D F (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i))
        (μ i)).card ≤ m+q*w) :
    GrantD I μ p q N h m := by
  have hi' : Set.InjOn (fun i => Aster71.Plane.Cramer.incl k (site i)) ↑I :=
    fun _ hx _ hy hxy => hi hx hy ((Aster71.Plane.Cramer.incl k).injective hxy)
  rw [z.eq] at hc hh hr
  have hr' : IsRelPrime (liftPlane H) A :=
    fun L h₁ h₂ => hr h₂ (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h₁ D) (C F))
  obtain ⟨x,y,hx,hy',h₁,h₂⟩ := divide_weight1 z.hp.ne_zero z.hq.ne_zero z.hu hd he hh
  obtain ⟨a,ha'⟩ := records z.hp z.hq I (fun i => Aster71.Plane.Cramer.incl k (site i))
    (fun i => Aster71.Plane.Cramer.incl k (value i)) F
  have hp := z.d2
  rw [he] at hp
  obtain ⟨b,hb₀⟩ := Records.wrap ha' hi' z.hp z.hq hd he z.hu (by omega) hc ha hw hr' ht hf hx h₁ h₂ hp hy

  refine ⟨⟨a,x,b,w,hb₀,by simp [markNone]⟩,?_,?_,?_⟩
  · intro hp
    refine ⟨a,x,b,w,hb₀,?_⟩
    simpa only [markOne,one_mul] using hb₀.line hp
  · rintro hp hq
    rw [hp] at hd hx
    rw [hq] at he
    rw [hp,hq] at ha hw hb₀ ⊢
    refine ⟨a,x,b,w,hb₀,?_⟩
    exact Records.arc ha' hi' z.hp hd he hx ha hw hr' hc
  intro hp
  rw [hp] at hd hx ha hw hb₀ ⊢
  have ht' : H.natDegree=3 := (lift_nat H).symm.trans hd
  by_cases hx' : Solid H
  · left
    refine ⟨a,x,b,w,hb₀,?_⟩
    have hC : ((2+1:ℕ):k)≠0 := by
      rw [Ne,CharP.cast_eq_zero_iff k 2130706433]
      decide
    have hv := Records.center ha' z.hp (p:=2) ht' (by decide) hC (ht 3 (by decide) (by omega)) hi' hx hx'
    simpa only [mark3,zero_mul,add_zero,Mark.crux] using hv
  right
  refine ⟨a,x,b,w,hb₀,?_⟩
  unfold Solid at hx'
  push Not at hx'
  obtain ⟨J,G,hG,hj,hg⟩ := hx'
  have hh : J*G≠0 := hG ▸ ne_zero_of_natDegree_gt (by omega : 0<H.natDegree)
  rw [hG,natDegree_mul (left_ne_zero_of_mul hh) (right_ne_zero_of_mul hh)] at ht'
  have hp' : liftPlane H=liftPlane J*liftPlane G := by rw [hG,liftPlane,Polynomial.map_mul];rfl
  simp only [markLow,one_mul]
  exact Records.low ha' hi' z.hp hd he hx ha hw hr' hc
    (by rw [lift_nat];omega) (by rw [lift_nat];omega) hp'
end
end
section
open Koala29.Contact.Syl Tensor Finset
open MvPolynomial (degreeOf)
variable {k : Type} [Field k] [Infinite k] {A B : Form4 k}
    {E D : (R k)[X]} {H : k[X][X]} {r : ℕ} {U : R k} {w e d N : ℕ} {«Z» : k[X]}
    {ι : Type*} {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
theorem Track.extended (t : Track A B E w)
    (ha : degreeOf 2 A ≤ 1 ∧ degreeOf 3 A ≤ 1)
    (hb : degreeOf 2 B ≤ 1 ∧ degreeOf 3 B ≤ 1)
    (hB : polar k B = C U * (liftPlane H * D)) (hu : U ≠ 0)
    (hh : (polar k A).natDegree ≤ d) (he : e ≠ 0) (hp : (liftPlane H * D).natDegree=e)
    (hf : (liftPlane H).IsPrimitive)
    (hg : D.IsPrimitive) (hd₀ : D.natDegree=r) (hr₀ : r ≠ 0) (hn : IsRelPrime D E)
    (hr : resultant D (polar k A) r d ≠ 0)
    (hk : resultant (liftPlane H * D) (liftPlane H * D).derivative e (e-1) ≠ 0)
    (hz : «Z» ≠ 0) (hi : Set.InjOn site ↑I) (hs : I.card ≤ 2*N)
    (ht : ∀i∈I,MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B)) :
    ∃ q : R k, q ≠ 0 ∧ q ∣ resultant (liftPlane H * D) (polar k A) e d ∧
      IsCoprime (liftPlane H * D).leadingCoeff q ∧ IsCoprime (resultant (liftPlane H * D) (liftPlane H * D).derivative e (e-1)) q ∧
      IsCoprime U q ∧ IsCoprime («Z».map (Aster71.Plane.Cramer.incl k)) q ∧
      (I.filter fun i => boundPoint (liftPlane H * D) D U (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i)) (μ i)).card ≤
        min q.natDegree (2*N) + r*w := by
  letI : Infinite (Frozen k) := Infinite.of_injective _ (Aster71.Plane.Cramer.incl k).injective
  obtain ⟨o⟩ := t.orbit ha hb
  have hd := o.dash hh
  have hv : resultant D E r d ≠ 0 := by
    rw [←hd₀]
    exact Koala29.Contact.resultant_ne_of_isRelPrime (by omega) hd hn
  have hS : Set.InjOn (fun i => Aster71.Plane.Cramer.incl k (site i)) ↑I :=
    fun _ hx _ hy h => hi hx hy ((Aster71.Plane.Cramer.incl k).injective h)
  have hz' : «Z».map (Aster71.Plane.Cramer.incl k) ≠ 0 := Polynomial.map_ne_zero hz
  rw [hB] at o
  have hm : ∀ i∈I,
      Koala29.Contact.Syl.ordinary (moved (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i)) (polar k A)) (μ i-1) ∧
      (0<μ i → Koala29.Contact.Syl.ordinary (C «X» * moved (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i)) (polar k A) -
        «X»*moved (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i)) (C U * (liftPlane H * D))) (μ i+1)) ∧
      Koala29.Contact.Syl.ordinary (moved (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i)) E) (μ i) := by
    intro i hI
    obtain ⟨h₀,_,h₁⟩ := center_contact_pow (ht i hI)
    rw [hB] at h₁
    have hc (h : 0<μ i) := h₁ h
    refine ⟨h₀,fun hx => by simpa [show μ i-1+2=μ i+1 by omega] using hc hx,?_⟩
    by_cases h : μ i=0
    · rw [h]
      exact ordinary_zero _
    apply o.radial
    simpa [show μ i-1+2=μ i+1 by omega] using hc (by omega)
  have hgR : Glide (o.tangent «Z» d).act D :=
    (((o.cut hf.ne_zero).tangent «Z» d).fixed.split (o.cut hf.ne_zero).lift
      (mul_ne_zero (C_ne_zero.mpr hu) hg.ne_zero)).2
  obtain ⟨q,hq,hr',hc,hk',hu',hx,hw⟩ :=
    tangent_small (o.tangent «Z» d) hu he hp hg hgR hd₀ hr₀ rfl hh hd hr hv hk hz'
      ((o.cut hf.ne_zero).peak hu hr hv) hS
      (value:=fun i => Aster71.Plane.Cramer.incl k (value i)) hm
  refine ⟨q,hq,hr',hc,hk',hu',hx,?_⟩
  have hy := (card_filter_le I (fun i =>
    boundPoint (liftPlane H * D) D U (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i)) (μ i))).trans hs
  omega
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option linter.all false
open Polynomial Filter
open scoped Classical
open Tensor Koala29.Contact.Syl Finset
variable {k : Type} [Field k] [Infinite k] {B : Form4 k} {T : Fin 4 → Fin 4 → k[X]} {w : ℕ}
    {ι : Type} {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}
    {H : k[X][X]} {D A : (R k)[X]} {F : R k} {m N h p q : ℕ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
theorem Parts.extended (z : Parts I site value B w H D F) {A : Form4 k} {E : (R k)[X]}
    (t : Track A B E w)
    (ha : MvPolynomial.degreeOf 2 A ≤ 1 ∧ MvPolynomial.degreeOf 3 A ≤ 1)
    (hb : MvPolynomial.degreeOf 2 B ≤ 1 ∧ MvPolynomial.degreeOf 3 B ≤ 1)
    (hi : Set.InjOn site ↑I) (hd : (liftPlane H).natDegree=p) (he : D.natDegree=q)
    (hl : 3≤p+q) (hh : (polar k A).natDegree≤p+q+1)
    (hr : IsRelPrime (polar k A) (polar k B))
    (hcast : ((p+q:ℕ):Frozen k)≠0)
    (hk : IsRelPrime (liftPlane H * D) (liftPlane H * D).derivative)
    (hn : IsRelPrime D E) 
    {«Z» : k[X]} (hz : «Z»≠0) (hs : I.card≤2*N)
    (ht : ∀i∈I,MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B)) :
    let P := liftPlane H * D
    ∃ f : R k, f ≠ 0 ∧ f ∣ resultant P (polar k A) (p+q) (p+q+1) ∧
      IsCoprime P.leadingCoeff f ∧ IsCoprime (resultant P P.derivative (p+q) (p+q-1)) f ∧
      IsCoprime F f ∧ IsCoprime («Z».map (Aster71.Plane.Cramer.incl k)) f ∧
      (I.filter fun i => boundPoint P D F (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i)) (μ i)).card ≤
        min f.natDegree (2*N) + q*w := by
  have hp : (liftPlane H * D).natDegree=p+q := by
    rw [natDegree_mul z.hp.ne_zero z.hq.ne_zero,hd,he]
  have hi' := (simple_axis (by omega : 2≤p+q) hp hcast hk).2.2
  rw [z.eq] at hr
  have hu := Koala29.Contact.resultant_ne_of_isRelPrime
    (Nat.pos_of_ne_zero z.hpos) hh
    (hr.symm.of_dvd_left (show D∣C F*(liftPlane H*D) by
      exact dvd_mul_of_dvd_right (dvd_mul_left D (liftPlane H)) (C F)))
  rw [he] at hu
  exact t.extended ha hb z.eq z.hu hh (by omega) hp z.hp z.hq he (by have := z.hpos; omega) hn hu hi' hz hi hs ht
end
section
set_option backward.isDefEq.respectTransparency true
open Polynomial Finset Sieve
open MvPolynomial (degreeOf)
open QuadTaylor.Singular.Fine.Arrow (Firm)
open scoped Classical
variable {k ι : Type} [Field k] [CharP k 2130706433] [Infinite k]
    {Γ : Finset k} {g : k → k[X]} {S T : k → k} {I : Finset ι} {site value : ι → k}
    {A B : Form4 k} {e w r m p q : ℕ} {W : Fin 4 → Fin 4 → k[X]}
    {H : k[X][X]} {D E : (R k)[X]} {F : R k} {μ : ι → ℕ}
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000
theorem Parts.grantRiver (z : Parts I site value B w H D F)
    (h : Firm Γ g S T I site value A B) (hp : Plucker B W w)
    (t : Track A B E w) (he : 4≤e) (he' : e≤6)
    (hd : e+1=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hB : (polar k B).natDegree=e)
    (hn : IsRelPrime D E)
    (u v : Frame) (hu : u.ready e) (hv : v.ready e) :
    ∃ (μ : ι→ℕ) (r m : ℕ), (∀i∈I,μ i≤e+2) ∧ 178305≤I.card ∧
      GrantD I μ (liftPlane H).natDegree D.natDegree 132162 r m ∧
      u.draw I μ (e+1) r m ∧ v.draw I μ (e+1) r m := by
  have h₁ : liftPlane H * D ∣ polar k B :=
    z.eq.symm ▸ dvd_mul_left (liftPlane H * D) (Polynomial.C F)
  have h₂ := (dvd_mul_right (liftPlane H) D).trans h₁
  have hs := h.simple_all hd (by omega) (by omega) (by rw [hB]) h₁ (z.hp.mul z.hq)
  have hs' := h.simple_all hd (by omega) (by omega) (by rw [hB]) h₂ z.hp
  have hd' : (liftPlane H).natDegree+D.natDegree=e := by
    rwa [z.eq,natDegree_C_mul z.hu,natDegree_mul z.hp.ne_zero z.hq.ne_zero] at hB
  have hw' : (liftPlane H*D).natDegree=e :=
    (natDegree_mul z.hp.ne_zero z.hq.ne_zero).trans hd'
  have hA : (polar k A).natDegree≤e+1 := by rw [polar_natDegree];omega
  obtain ⟨μ,hμ⟩ := tube_powers site value (law_ne (A:=A) h.live)
  have hm := (contact_budget (value:=value) (μ:=μ) h.reduced h.live hd h.sites
    (fun i _ => (hμ i).1)).2
  have ht : (e+1)*132162≤altitude 132162 (law A B) := hd ▸ law_altitude A h.live 132162
  rw [mul_comm] at ht
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le ht
  have h₃ := z.extended t h.num.2 h.den.2 h.sites rfl rfl (by omega)
    (by rw [hd'];exact hA) (polar_prime h.reduced) (Tensor.small_degree (by omega) (by omega))
    hs hn (mul_ne_zero (u.bar_ne I site) (v.bar_ne I site))
    (h.size.trans (by decide : 262144≤2*132162)) (μ:=μ) (fun i _ => (hμ i).1)
  dsimp only at h₃
  rw [hd'] at h₃
  obtain ⟨f,hf,hq,hl,hk,hU,hZ,hc⟩ := h₃
  rw [Polynomial.map_mul,IsCoprime.mul_left_iff] at hZ
  have hu' : 178305≤I.card := by
    have := h.large
    obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0<Γ.card)
    exact (h.hits a ha).trans (card_filter_le ..)
  obtain ⟨ha,_⟩ := h.sieve_data hd hμ
  refine ⟨μ,r,min f.natDegree (2*132162),hm,hu',?_,?_,?_⟩
  · obtain ⟨hx,hy⟩ := polar_weights A B 132162
    rw [hr,mul_comm 132162] at hx hy
    refine z.grantD hp h.den.2 h.sites rfl rfl (by omega)
      (fun i _ => center_contact_pow (hμ i).1) (by rw [hd'];exact hA) (by rw [hd'];exact hx)
      (by rw [hd'];exact hy) (polar_prime h.reduced)
      (fun j hl hu => Tensor.small_degree hl (by omega)) (fun _ => hs') ?_
    exact hc
  · exact u.pull hu h hd ha hu' hr
      (Gulf.grant hf (by omega) hw' z.eq hA hq hl hk hU hZ.1 u.L 132162)
  exact v.pull hv h hd ha hu' hr
    (Gulf.grant hf (by omega) hw' z.eq hA hq hl hk hU hZ.2 v.L 132162)
end
end Aster71.Plane.Cramer.Flux
end
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
noncomputable section
namespace Aster71.Plane.Cramer.Flux
open Polynomial Filter
open scoped Classical
open Finset
variable {ι : Type} {I : Finset ι} {μ : ι→ℕ} {h m : ℕ}
private def u : Frame := ⟨709,243,14366,442,957,0⟩
private def v : Frame := ⟨880,302,14238,550,1187,0⟩
private def b : Wage := ⟨908790135253361808,0,454395067626680904,91187820478934256,0⟩
private def r (i:ℕ) := [0, 0, 0, 273563461436802768, 819146349542417928, 1363185202880042712, 1910312125753648248].getD i 0

private theorem test : InspectD b (markLow 5) 3 1 r := by decide +kernel

private theorem check (i:ℕ) (hi:i≤6) :
    15811*u.right 5 i + 12088*v.right 5 i ≤
    15811*u.left 5 i + 12088*v.left 5 i + r i + 1646285041601372696616 := by
  interval_cases i <;> decide +kernel

theorem Award.duty51W (z : Award (markLow 5) I μ 3 1 132162 h m)
    (hu : ∀i∈I,μ i≤6) (hl : 178305≤I.card) (hs : I.card≤262144)
    (h₁ : Frame.draw ⟨709,243,14366,442,957,0⟩ I μ 5 h m)
    (h₂ : Frame.draw ⟨880,302,14238,550,1187,0⟩ I μ 5 h m) : False := by
  have ht := z.dual (u:=u) (v:=v) hu h₁ h₂ (by decide : b.soundD (markLow 5) 3 1) test check
  norm_num [Frame.start,Frame.finish,slice,cells,degrees,toll,tri,sq,price,b,Wage.top,markLow,u,v] at ht
  omega
end Aster71.Plane.Cramer.Flux
end
