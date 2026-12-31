import ProximityPrize.SubmissionLower.QuadLoomFluxScale51
import ProximityPrize.SubmissionLower.QuadLoomFluxScale52
import ProximityPrize.SubmissionLower.QuadLoomFluxScale53
import ProximityPrize.SubmissionLower.QuadLoomFluxScale54
import ProximityPrize.SubmissionLower.QuadLoomFluxRate
import ProximityPrize.SubmissionLower.QuadPadExtend
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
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
private theorem join5 {L : Type} [Field L] {f g h₀ : Polynomial (Polynomial L)}
    (h : IsRelPrime f h₀) (i : IsRelPrime g h₀) : IsRelPrime (f*g) h₀ := h.mul_left i


theorem Firm.flux_high5 (h : Firm Γ g S T I site value A B)
    (hd : 5=max (degreeOf 1 A) (degreeOf 1 B+1)) (hB : (polar k B).natDegree=4)
    (hp : Plucker B W w)
    (t : Flux.Track A B (energy A W) w) (ho : Operates A B W)
    (hD : plate B≠0) (hE : energy A W≠0) :
    ∃ H D F, Parts I site value B w H D F ∧ IsRelPrime D (energy A W) ∧
      ¬ IsRelPrime (liftPlane H) (energy A W) := by
  obtain ⟨H,D,F,z,hf⟩ := hp.pure_parts h.den.2 h.sites value
  have hr := ho.pure hp hD hE z.hq hf
  refine ⟨H,D,F,z,hr,?_⟩
  intro hn
  have h₃ := join5 hn hr
  have hk : (liftPlane H).natDegree+D.natDegree=4 := by
    rwa [z.eq,natDegree_C_mul z.hu,natDegree_mul z.hp.ne_zero z.hq.ne_zero] at hB
  obtain ⟨μ,r,m,hu,hl,hq,h₁,h₂⟩ := z.river h hp t (by decide : 4≤4) Dp
    hd hB h₃ ⟨1016,302,14211,740,1323,0⟩ ⟨141,74,14737,100,154,25⟩ Dp Dp
  have := z.hpos
  have hx : D.natDegree≤4 := by omega
  have hy : 1≤D.natDegree := by omega
  generalize hz : D.natDegree = q at hk hq hx hy
  interval_cases q
  · rw [show (liftPlane H).natDegree=3 by omega] at hq
    exact hq.scale51 hu hl h.size h₁ h₂
  · rw [show (liftPlane H).natDegree=2 by omega] at hq
    exact hq.scale52 hu hl h.size h₁ h₂
  · rw [show (liftPlane H).natDegree=1 by omega] at hq
    exact hq.scale53 hu hl h.size h₁ h₂
  · rw [show (liftPlane H).natDegree=0 by omega] at hq
    exact hq.scale54 hu hl h.size h₁ h₂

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
structure Benefit where
  gain : ℕ→ℕ→ℕ→ℕ
  x : ℕ
  h : ℕ
  n : ℕ

def mark2 : Benefit := ⟨fun u s v => u*s-(v-s),6,2,12⟩
def mark3 : Benefit := ⟨fun _ s v => if v=3 then s else 0,4,0,3⟩
def markL : Benefit := ⟨fun u _ v => if v=3 then u else 0,6,1,6⟩

def Bonus {ι:Type} (z : Benefit) (I : Finset ι) (μ : ι → ℕ)
    (p q N h m : ℕ) :=
  ∃ (a:ι → Mark) (x y w:ℕ), Writ I μ p q N h m a x y w ∧
    (∑i∈I,z.gain (μ i) (a i).s (a i).v) ≤ z.n*N + z.h*h + z.x*x

def Wage.extra (b : Wage) (z : Benefit) (u : ℕ) (a : Mark) :=
  b.t*a.t + b.c*a.fee + b.d*a.price + b.f*z.gain u a.s a.v + b.k*a.fresh u

abbrev Wage.sound (b : Wage) (z : Benefit) (p q : ℕ) :=
  b.c*(p-1)*2 + b.f*z.x ≤ b.t ∧
  b.d*(2*q) ≤ b.t ∧ b.k*(p+q) ≤ b.d*q

def Wage.top (b : Wage) (z : Benefit) (p q N h m : ℕ) :=
  b.t*h+b.c*((p-1)*(p*N))+b.d*(q^2*N)+b.f*(z.n*N+z.h*h)+b.k*m

variable {ι : Type} {I : Finset ι} {μ : ι → ℕ} {a : ι → Mark} {b : Wage} {g : Benefit}
    {p q N h m w x y : ℕ}

theorem Writ.added (z : Writ I μ p q N h m a x y w) (hb : b.sound g p q)
    (h₀ : (∑i∈I,g.gain (μ i) (a i).s (a i).v) ≤ g.n*N+g.h*h+g.x*x) :
    (∑i∈I,b.extra g (μ i) (a i)) ≤ b.top g p q N h m := by
  obtain ⟨hx,hy,hw⟩ := hb
  have hf' := Nat.mul_le_mul_left b.f h₀
  have hk' := Nat.mul_le_mul_left b.k z.turn
  have h₁ := Nat.mul_le_mul_right x hx
  have h₂ := Nat.mul_le_mul_right y hy
  have h₃ := Nat.mul_le_mul_right w hw
  have h₄ := Nat.mul_le_mul_left b.t z.space
  have h₅ := Nat.mul_le_mul_left b.c z.static
  have h₆ := Nat.mul_le_mul_left b.d z.dynamic
  simp only [Wage.extra,Wage.top,sum_add_distrib,←mul_sum]
  simp only [mul_add,add_mul,←mul_assoc] at h₁ h₂ h₃ h₄ h₅ h₆ hf' hk' ⊢
  omega


abbrev Verify (b : Wage) (g : Benefit) (p q : ℕ) (v : ℕ → ℕ) :=
  ∀ u : Fin (p+q+3), ∀ s l : Fin (p+1), ∀ r j : Fin (q+1), ∀ z : Bool,
    s.val ≤ l.val → (s.val=0 → l.val=0) → r.val ≤ j.val → (r.val=0 → j.val=0) →
    (z=true → u.val-1 ≤ s.val+r.val ∧ u.val ≤ l.val+j.val) →
    v u.val ≤ b.extra g u.val ⟨s,r,l,j,minimumT u s r z⟩

theorem Verify.le {v : ℕ → ℕ} (hc : Verify b g p q v) {u : ℕ} {a : Mark}
    (hu : u ≤ p+q+2) (ha : a.good p q u) :
    v u ≤ b.extra g u a := by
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
  simp only [Wage.extra,Mark.fee,Mark.price,Mark.fresh,ht,hn,
    false_and,if_false]
  have h := Nat.mul_le_mul_left b.t h'
  omega

section
variable {ι : Type} {I : Finset ι} {μ : ι → ℕ} {p q h m f g c : ℕ}
    {u v : Frame} {b : Wage} {r : ℕ → ℕ}

theorem Bonus.dual {a : Benefit} (z : Bonus a I μ p q 132162 h m)
    (hu : ∀i∈I,μ i≤p+q+2)
    (h₁ : u.draw I μ (p+q+1) h m) (h₂ : v.draw I μ (p+q+1) h m)
    (hb : b.sound a p q) (hc : Verify b a p q r)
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
open Finset Lens
variable {ι : Type} {I : Finset ι} {μ : ι → ℕ} {a : ι → Mark} {x y h w : ℕ}
set_option maxHeartbeats 8200000
set_option maxRecDepth 10000
def Mark.crux (a : Mark) (p : ℕ) := if a.v=p then a.s else 0

private def cost6 (u s : ℕ) := 3 * fee 6 787 239 11925 (459-18*(u-s)) u +
  2 * fee 6 787 239 11925 (455-16*(u-s)) u

private theorem cost6_min :
    ∀u:Fin 7, ∀s v:Fin 4, ∀r:Fin 2, ∀z:Bool,
    s.val ≤ v.val → (s.val=0 → v.val=0) →
    (z=true → u.val-1≤ s.val+r.val ∧ u.val≤ v.val+r.val) →
    cost6 u s ≤ 16611389770424 *
      (4*minimumT u s r z + 2*r.val + (if v.val=3 then s.val else 0)) + 173329066375679 := by
  decide +kernel

theorem cost6_one (a : Mark) (u : ℕ) (h : a.good 3 1 u) (hu : u≤6) :
    cost6 u a.s ≤ 16611389770424 * (4*a.t + 2*a.r + a.crux 3) + 173329066375679 := by
  obtain ⟨⟨h₁,h₂,h₃⟩,⟨h₄,h₅,h₆⟩,h₇,h₈⟩ := h
  let b := decide (a.t=0)
  have hw : b=true ↔ a.t=0 := by simp [b]
  have hi := cost6_min ⟨u,by omega⟩ ⟨a.s,by omega⟩ ⟨a.v,by omega⟩ ⟨a.r,by omega⟩ b h₁ h₃
    (fun hh => by dsimp; have he := hw.mp hh; have := h₈ he; omega)
  have hx : minimumT u a.s a.r b ≤ a.t := by
    simp [minimumT,hw]
    split <;> omega
  refine hi.trans ?_
  simp only [Mark.crux]
  omega

def Resolve (I : Finset ι) (μ : ι→ℕ) (a : ι→Mark) (h w n j : ℕ) :=
  Window I μ (fun i => n-j*(μ i-(a i).s)) (132162*6+h) 6 787 239 11925
    (n*178305-j*(3*132162+h+w))

theorem solar_six (hi : I.card≤262144) (hu : ∀i∈I,μ i≤6)
    (ha : ∀i∈I,(a i).good 3 1 (μ i))
    (hs : x+y+(∑i∈I,(a i).t) ≤ 132162+h)
    (hd : w+(∑i∈I,(a i).r) ≤ 132162+2*y)
    (hc : (∑i∈I,(a i).crux 3) ≤ 3*132162+4*x)
    (hw : Resolve I μ a h w 459 18) (hv : Resolve I μ a h w 455 16) :
    False := by
  have ht := sum_le_sum (s:=I) fun i hi => cost6_one (a i) (μ i) (ha i hi) (hu i hi)
  simp only [cost6,sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at ht
  norm_num [Resolve,Window,weight,size] at hw hv
  omega
end
end
section
set_option backward.isDefEq.respectTransparency true
open Polynomial Filter
open scoped Classical
open Tensor Koala29.Contact.Syl Finset
variable {k : Type} [Field k] [Infinite k] {P : (R k)[X]} {H : k[X][X]} {U : R k}
    {B : Form4 k} {T : Fin 4 → Fin 4 → k[X]} {w : ℕ}
    {N x y : ℕ} {ι : Type*} {I : Finset ι} {site value : ι → Frozen k}
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
theorem Plucker.anchor {G:k[X][X]} {c:ℕ} (h : Plucker B T w)
    (hb : MvPolynomial.degreeOf 2 B ≤ 1 ∧ MvPolynomial.degreeOf 3 B ≤ 1)
    (hB : polar k B = C U * (liftPlane H * P)) (hu : U≠0)
    (hp : P.natDegree=1) (hf : P.IsPrimitive) (hh : (liftPlane G).natDegree=c+1)
    (hc : ((c+1:ℕ):Frozen k)≠0) (ha : weighted (liftPlane G) N ((c+1)*N+x))
    (hy : weighted P N (1*N+y)) (hi : Set.InjOn site ↑I)
    (hm : ∀i∈I,vertical_order (moved (site i) (value i) (liftPlane G)) (c+1) ∧
      Koala29.Contact.Syl.ordinary (moved (site i) (value i) P) 1) :
    I.card ≤ N+x+y := by
  let L := hasseDeriv c (liftPlane G)
  have hl : L.natDegree=1 := center_line (e:=c) hh hc
  have hn : L≠0 := ne_zero_of_natDegree_gt (by omega : 0<L.natDegree)
  have hx : IsRelPrime P L := by
    apply (line_prim_irred hp hf).isRelPrime_iff_not_dvd.mpr
    apply h.moving hb hB hu hn _ (hl.trans hp.symm)
    intro σ hσ
    rw [show L = hasseDeriv c (liftPlane G) by rfl,←hasseDeriv_map,lift_fixed _ hσ]
  have hr := Koala29.Contact.resultant_ne_of_isRelPrime (by omega : 0<P.natDegree) hl.le hx
  have ht := line_charge hp hl.le hr hy (center_weight (e:=c) ha) hi
    (u:=1) (value:=value) fun i hi => ⟨(hm i hi).2,center_pass (e:=c) (hm i hi).1⟩
  omega
end
section
open Polynomial Filter
open scoped Classical
section
open Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
def Mark.common (a : Mark) (c : ℕ) := if a.v=c ∧ a.r=1 then 1 else 0

structure Triple (a l : Mark) (b c u : ℕ) : Prop where
  base : a.s≤a.v ∧ a.v≤c ∧ (a.s=0 → a.v=0)
  strip : l.s≤l.v ∧ l.v≤b ∧ (l.s=0 → l.v=0)
  one : a.r≤1
  ord : u-1≤a.s+l.s+a.r+a.t
  vert : a.t=0 → u≤a.v+l.v+a.r

structure Third {ι : Type} (I : Finset ι) (μ : ι → ℕ) (b c N h : ℕ)
    (a l : ι → Mark) (x y z : ℕ) : Prop where
  site : ∀i∈I,Triple (a i) (l i) b c (μ i)
  space : x+y+z+(∑i∈I,(a i).t) ≤ N+h
  base : (∑i∈I,(a i).fee) ≤ (c-1)*(c*N+2*x)
  strip : (∑i∈I,(l i).fee) ≤ (b-1)*(b*N+2*y)
  dynamic : (∑i∈I,(a i).r) ≤ N+2*z
  line : b=1 → (∑i∈I,μ i*(l i).s) ≤ (b+c+3)*N+h+(b+c+3)*y
  center : b=1 → (∑i∈I,(a i).common c) ≤ N+x+z

def Funded {ι : Type} (I : Finset ι) (μ : ι → ℕ) (b c N h : ℕ) :=
  ∃ (a l : ι → Mark) (x y z : ℕ), Third I μ b c N h a l x y z

structure Invoice where
  t : ℕ
  a : ℕ
  b : ℕ
  r : ℕ
  l : ℕ
  j : ℕ

def Invoice.cost (x : Invoice) (c u : ℕ) (a l : Mark) :=
  x.t*a.t+x.a*a.fee+x.b*l.fee+x.r*a.r+x.l*(u*l.s)+x.j*a.common c

abbrev Invoice.valid (x : Invoice) (b c : ℕ) :=
  x.a*(c-1)*2+x.j ≤ x.t ∧ x.b*(b-1)*2+x.l*(b+c+3) ≤ x.t ∧ x.r*2+x.j ≤ x.t ∧
  (b=1 ∨ x.l=0 ∧ x.j=0)

def Invoice.cap (x : Invoice) (b c N h : ℕ) :=
  x.t*(N+h)+x.a*((c-1)*(c*N))+x.b*((b-1)*(b*N))+x.r*N+x.l*((b+c+3)*N+h)+x.j*N

variable {ι : Type} {I : Finset ι} {μ : ι → ℕ} {b c N h x y z : ℕ}
    {a l : ι → Mark} {f : Invoice}

theorem Third.total (q : Third I μ b c N h a l x y z) (hf : f.valid b c) :
    (∑i∈I,f.cost c (μ i) (a i) (l i)) ≤ f.cap b c N h := by
  obtain ⟨hx,hy,hz,hl⟩ := hf
  have hf' : f.l*(∑i∈I, μ i*(l i).s) ≤ f.l*((b+c+3)*N+h+(b+c+3)*y) := by
    rcases hl with hb|⟨hb,_⟩
    · exact Nat.mul_le_mul_left _ (q.line hb)
    simp [hb]
  have hj' : f.j*(∑i∈I,(a i).common c) ≤ f.j*(N+x+z) := by
    rcases hl with hb|⟨_,hb⟩
    · exact Nat.mul_le_mul_left _ (q.center hb)
    simp [hb]
  have h₁ := Nat.mul_le_mul_right x hx
  have h₂ := Nat.mul_le_mul_right y hy
  have h₃ := Nat.mul_le_mul_right z hz
  have h₄ := Nat.mul_le_mul_left f.t q.space
  have h₅ := Nat.mul_le_mul_left f.a q.base
  have h₆ := Nat.mul_le_mul_left f.b q.strip
  have h₇ := Nat.mul_le_mul_left f.r q.dynamic
  simp only [Invoice.cost,Invoice.cap,sum_add_distrib,←mul_sum]
  simp only [mul_add,add_mul,←mul_assoc] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ hf' hj' ⊢
  omega

abbrev Test (f : Invoice) (b c : ℕ) (v : ℕ → ℕ) :=
  ∀ u : Fin (b+c+4), ∀ s a : Fin (c+1), ∀ i j : Fin (b+1), ∀ r : Fin 2, ∀ z : Bool,
    s.val ≤ a.val → (s.val=0 → a.val=0) → i.val ≤ j.val → (i.val=0 → j.val=0) →
    (z=true → u.val-1 ≤ s.val+i.val+r.val ∧ u.val≤a.val+j.val+r.val) →
    v u.val ≤ f.cost c u.val ⟨s,r,a,r,minimumT u (s.val+i.val) r z⟩ ⟨i,0,j,0,0⟩

theorem Test.le {v : ℕ → ℕ} (hc : Test f b c v) {u : ℕ} {a l : Mark}
    (hu : u≤b+c+3) (ha : Triple a l b c u) :
    v u ≤ f.cost c u a l := by
  obtain ⟨⟨h₁,h₂,h₃⟩,⟨h₄,h₅,h₆⟩,h₇,h₈,h₉⟩ := ha
  let w := decide (a.t=0)
  have hw : w=true ↔ a.t=0 := by simp [w]
  have hi := hc ⟨u,by omega⟩ ⟨a.s,by omega⟩ ⟨a.v,by omega⟩
    ⟨l.s,by omega⟩ ⟨l.v,by omega⟩ ⟨a.r,by omega⟩ w h₁ h₃ h₄ h₆
    (fun h => ⟨by dsimp; have := hw.mp h; omega,h₉ (hw.mp h)⟩)
  have h : minimumT u (a.s+l.s) a.r w ≤ a.t := by
    simp [minimumT,hw]
    split <;> omega
  have hd := Nat.mul_le_mul_left f.t h
  refine hi.trans ?_
  simp only [Invoice.cost,Mark.fee,Mark.common]
  omega

theorem Funded.dual {F v : ℕ → ℕ} {o : ℕ}
    (q : Funded I μ b c N h) (hu : ∀i∈I,μ i≤b+c+3) (hf : f.valid b c)
    (ht : Test f b c v) (hr : ∀u:ℕ,u≤b+c+3 → F u ≤ v u + o) :
    (∑i∈I,F (μ i)) ≤ f.cap b c N h + I.card*o := by
  obtain ⟨a,l,x,y,z,ha⟩ := q
  have h' (i : ι) (hi : i∈I) : F (μ i) ≤ f.cost c (μ i) (a i) (l i) + o :=
    (hr (μ i) (hu i hi)).trans (Nat.add_le_add_right (ht.le (hu i hi) (ha.site i hi)) _)
  refine (sum_le_sum h').trans ?_
  rw [sum_add_distrib,sum_const,smul_eq_mul]
  exact Nat.add_le_add_right (ha.total hf) _
end
section
open Finset Tensor Koala29.Contact.Syl
variable {K ι : Type} [Field K] {P L D A : (Polynomial K)[X]} {F : (Polynomial K)}
    {I : Finset ι} {site value : ι → K} {μ : ι → ℕ} {a l : ι → Mark}
    {b c N h x y z w : ℕ} {i : ι}
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
theorem Records.triple (ha : Records I site value P D F a)
    (hl : Records I site value L (P*D) F l)
    (hp : P.IsPrimitive) (he : L.IsPrimitive) (hd : D.IsPrimitive) (hf : F≠0)
    (hb : L.natDegree=b) (hc : P.natDegree=c) (hq : D.natDegree=1)
    (hg : gates I site value μ A (C F*(L*(P*D)))) (hi : i∈I) :
    Triple (a i) (l i) b c (μ i) := by
  obtain ⟨hP,hD,ht⟩ := ha i hi
  obtain ⟨hL,_,_⟩ := hl i hi
  obtain ⟨_,ho,hv⟩ := hg i hi
  have hv' := vertical_contact hv
  rw [map_mul,moved_cast] at ho hv'
  have h₁ := moved_full (site i) (value i) hp
  have h₂ := moved_full (site i) (value i) he
  have h₃ := moved_full (site i) (value i) hd
  have h₄ := hP.bounds h₁
  have h₅ := hL.bounds h₂
  have h₆ := hD.bounds h₃
  rw [moved_natDegree,hc] at h₄
  rw [moved_natDegree,hb] at h₅
  rw [moved_natDegree,hq] at h₆
  refine ⟨h₄,h₅,by omega,?_,?_⟩
  · have hx := ordinary_scalar hf ho
    rw [map_mul,map_mul] at hx
    have hh := exact_le (hL.ord.mul (hP.ord.mul hD.ord)) hx
    omega
  intro hz
  have hk := vertical_scalar hf hv' (by omega)
  rw [map_mul,map_mul,vertical_equiv,fiber_mul,fiber_mul] at hk
  have hm := mul_ne_zero h₁ h₃
  have hh := mul_ne_zero h₂ hm
  have hn : μ i ≤ (l i).v+((a i).v+(a i).l) := by
    rw [hL.vert,hP.vert,hD.vert,←rootMultiplicity_mul hm,←rootMultiplicity_mul hh,
      le_rootMultiplicity_iff hh,map_zero,sub_zero]
    exact hk
  omega

theorem Records.fund (ha : Records I site value P D F a)
    (hl : Records I site value L (P*D) F l)
    (hp : P.IsPrimitive) (he : L.IsPrimitive) (hd : D.IsPrimitive) (hf : F≠0)
    (hb : L.natDegree=b) (hc : P.natDegree=c) (hq : D.natDegree=1)
    (hg : gates I site value μ A (C F*(L*(P*D))))
    (hi : Set.InjOn site ↑I) (hb' : 1≤b)
    (hu : ∀j:ℕ, 0<j → j≤b+c → (j:K)≠0)
    (hx : weighted P N (c*N+x)) (hy : weighted L N (b*N+y))
    (hz : weighted (C F*D) N (1*N+(z+F.natDegree)))
    (hw : x+y+z+F.natDegree ≤ N+h)
    (hD : D2 I site value D F 1 w)
    (hS : IsRelPrime P P.derivative) (hL : IsRelPrime L L.derivative)
    (hA : A.natDegree ≤ b+c+3) (hA' : weighted A N ((b+c+3)*N+h))
    (hR : IsRelPrime L A)
    (ht : b=1 → (∑i∈I,(a i).common c)≤N+x+z) :
    Funded I μ b c N h := by
  have ht' : (∑i∈I,(a i).t) ≤ F.natDegree := by
    refine charge_length hf hi (fun i h => ?_)
    rw [(ha i h).2.2]
    exact pow_rootMultiplicity_dvd F _
  let g := F.natDegree-(∑i∈I,(a i).t)
  have hg' : (∑i∈I,(a i).t)+g=F.natDegree := Nat.add_sub_of_le ht'
  have h : ∀i∈I,Triple (a i) (l i) b c (μ i) := fun i hI =>
    ha.triple hl hp he hd hf hb hc hq hg hI
  refine ⟨a,l,x,y,z+g,h,by omega,ha.stat hi hp hc hx (fun _ => hu c (by omega) (by omega))
    (fun _ => hS),hl.stat hi he hb hy (fun _ => hu b (by omega) (by omega))
    (fun _ => hL),?_,?_,fun h' => (ht h').trans (by omega)⟩
  · have hq' := hD (fun i => (a i).r) N _ hz (fun i hI => by
      obtain ⟨_,u,_⟩ := ha i hI
      have hv := u.bounds (moved_full _ _ hd)
      rw [moved_natDegree,hq] at hv
      refine Stamp.basic hv.1 hv.2.1 u.ord.low u.vertical ?_
      have hr := (h i hI).one
      rcases Nat.eq_zero_or_pos (a i).r with hh|hh
      · simp [hh]
      simp [show (a i).r=1 by omega])
    have hE : ∑i∈I,F.rootMultiplicity (site i) = ∑i∈I,(a i).t :=
      sum_congr rfl fun i h => (ha i h).2.2.symm
    rw [sum_add_distrib,←mul_sum,hE] at hq'
    norm_num at hq'
    omega
  intro hx'
  exact hl.line hi he (hb.trans hx') (hx' ▸ hy)
    (by rw [natDegree_mul hp.ne_zero hd.ne_zero,hc,hq];omega) hA hA' hR hg

end
end
section
set_option backward.isDefEq.respectTransparency true
open Polynomial Filter
open scoped Classical
open Finset Tensor Koala29.Contact.Syl
variable {k ι : Type} [Field k] [Infinite k] {B : Form4 k} {T : Fin 4 → Fin 4 → k[X]} {w : ℕ}
    {H J G : k[X][X]} {D A : (R k)[X]} {F : R k}
    {I : Finset ι} {site value : ι → k} {μ : ι → ℕ} {b c N h : ℕ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
theorem Parts.fund (parts : Parts I site value B w H D F) (hp : Plucker B T w)
    (hh : H=J*G) (hb : (liftPlane J).natDegree=b) (hc : (liftPlane G).natDegree=c)
    (hb' : 1≤b) (hc' : 1≤c) (hq : D.natDegree=1)
    (hB : MvPolynomial.degreeOf 2 B ≤ 1 ∧ MvPolynomial.degreeOf 3 B ≤ 1)
    (hi : Set.InjOn site ↑I)
    (hg : gates I (fun i => Aster71.Plane.Cramer.incl k (site i)) (fun i => Aster71.Plane.Cramer.incl k (value i)) μ A (polar k B))
    (hu : ∀ j:ℕ, 0<j → j≤b+c → (j:Frozen k)≠0)
    (hF : weighted (polar k B) N ((b+c+3)*N+h-N))
    (hs : ∀P:(R k)[X],P∣polar k B → P.IsPrimitive → IsRelPrime P P.derivative)
    (hA : A.natDegree ≤ b+c+3) (hA' : weighted A N ((b+c+3)*N+h))
    (hr : IsRelPrime A (polar k B)) :
    Funded I μ b c N h := by
  have hi' : Set.InjOn (fun i => Aster71.Plane.Cramer.incl k (site i)) ↑I :=
    fun _ hx _ hy hxy => hi hx hy ((Aster71.Plane.Cramer.incl k).injective hxy)
  have h₀ : liftPlane H=liftPlane J*liftPlane G := by rw [hh,liftPlane,Polynomial.map_mul];rfl
  have hd : (liftPlane H).natDegree=b+c := by
    have hx := h₀ ▸ parts.hp.ne_zero
    rw [h₀,natDegree_mul (left_ne_zero_of_mul hx) (right_ne_zero_of_mul hx),hb,hc]
  have hj : liftPlane J∣liftPlane H := h₀.symm ▸ dvd_mul_right (liftPlane J) (liftPlane G)
  have hq' : liftPlane G∣liftPlane H := h₀.symm ▸ dvd_mul_left (liftPlane G) (liftPlane J)
  have he : (liftPlane J).IsPrimitive := fun _ hx => parts.hp _ (hx.trans hj)
  have ht : (liftPlane G).IsPrimitive := fun _ hx => parts.hp _ (hx.trans hq')
  have hz : liftPlane H∣polar k B :=
    parts.eq.symm ▸ dvd_mul_of_dvd_right (dvd_mul_right (liftPlane H) D) (C F)
  have hL := hs _ (hj.trans hz) he
  have hP := hs _ (hq'.trans hz) ht
  have hR : IsRelPrime (liftPlane J) A := fun g h₁ h₂ => hr h₂ (h₁.trans (hj.trans hz))
  rw [parts.eq] at hg hF
  rw [h₀,mul_assoc] at hg
  obtain ⟨r,z,hw,hz',hz'',hr⟩ :=
    divide_weight parts.hp.ne_zero parts.hq.ne_zero parts.hu hd hq hF
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) ht.ne_zero)
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) he.ne_zero)
  rw [hc] at hx
  rw [hb] at hy
  have hw' : x+y+z+F.natDegree≤N+h := by
    rw [←crest_weighted_iff,h₀,crest_mul he.ne_zero ht.ne_zero,hy,hx,add_mul] at hw
    omega
  obtain ⟨a,ha⟩ := records ht parts.hq I (fun i => Aster71.Plane.Cramer.incl k (site i)) (fun i => Aster71.Plane.Cramer.incl k (value i)) F
  obtain ⟨l,hl⟩ := records he (ht.mul parts.hq) I
    (fun i => Aster71.Plane.Cramer.incl k (site i)) (fun i => Aster71.Plane.Cramer.incl k (value i)) F
  have hD := parts.d2
  rw [hq] at hD
  refine ha.fund hl ht he parts.hq parts.hu hb hc hq hg hi' hb' hu
    (crest_weighted_iff.mp hx.le) (crest_weighted_iff.mp hy.le)
    hz'' hw' hD hP hL hA hA' hR ?_
  intro _
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c≠0)
  simp only [Mark.common,←sum_filter,sum_const,smul_eq_mul,mul_one]
  refine hp.anchor (c:=m) (N:=N) (x:=x) (y:=z)
    (site:=fun i => Aster71.Plane.Cramer.incl k (site i)) (value:=fun i => Aster71.Plane.Cramer.incl k (value i))
    hB parts.eq parts.hu hq parts.hq hc (hu (m+1) (by omega) (by omega))
    (crest_weighted_iff.mp hx.le) hz' (hi'.mono (by exact_mod_cast filter_subset _ _)) ?_
  intro i hI
  obtain ⟨hi'',hv,hr⟩ := mem_filter.mp hI
  change (a i).v=m+1 at hv
  exact ⟨hv ▸ (ha i hi'').1.vertical,hr ▸ (ha i hi'').2.1.ord.low⟩

end
section
open Polynomial Filter
open scoped Classical
section
open Finset Lens
variable {ι : Type} {I : Finset ι} {μ : ι → ℕ} {h : ℕ}
set_option maxHeartbeats 8500000
set_option maxRecDepth 10000
section
private def deal61 : Invoice := ⟨14137647845563,4009972040377,0,6037790439286,2016402209549,2062066966990⟩
private def min61 (u : ℕ) : ℕ := [0,0,4009972040377,10059178669024,20175438284849,30257449332593,42355862589887].getD u 0

private theorem test61 : Test deal61 1 2 min61 := by
  decide +kernel

private theorem estimate61 (u : ℕ) (hu : u≤1+2+3) :
    fee 6 795 241 11921 425 u ≤ min61 u + 28302457421597 := by
  interval_cases u <;> decide +kernel

theorem funded61 (hi : I.card≤262144) (hu : ∀i∈I,μ i≤6)
    (hz : Funded I μ 1 2 132162 h)
    (hw : Window I μ (fun _ => 425) (132162*6+h) 6 795 241 11921 (425*178305)) : False := by
  have ht := hz.dual (F:=fee 6 795 241 11921 425) hu
    (by decide +kernel : deal61.valid 1 2) test61 estimate61
  norm_num [Invoice.cap,deal61] at ht
  norm_num [Window,weight,size] at hw
  omega
end
section
private def deal71 : Invoice := ⟨795524215239,91949674486,0,289468755128,97397567154,216586704981⟩
private def min71 (u : ℕ) : ℕ := [0,0,91949674486,275849023458,665439292074,1268892319337,1853277722263,2535060692342].getD u 0

private theorem test71 : Test deal71 1 3 min71 := by
  decide +kernel

private theorem estimate71 (u : ℕ) (hu : u≤1+3+3) :
    fee 7 363 179 10321 137 u ≤ min71 u + 4951800898841 := by
  interval_cases u <;> decide +kernel

theorem funded71 (hi : I.card≤262144) (hu : ∀i∈I,μ i≤7)
    (hz : Funded I μ 1 3 132162 h)
    (hw : Window I μ (fun _ => 137) (132162*7+h) 7 363 179 10321 (137*178305)) : False := by
  have ht := hz.dual (F:=fee 7 363 179 10321 137) hu
    (by decide +kernel : deal71.valid 1 3) test71 estimate71
  norm_num [Invoice.cap,deal71] at ht
  norm_num [Window,weight,size] at hw
  omega
end
section
private def deal72 : Invoice := ⟨905179540897,301726513632,301726513632,452589770448,0,0⟩
private def min72 (u : ℕ) : ℕ := [0,0,0,301726513632,754316284080,1357769311344,1961222338609,2564675365873].getD u 0

private theorem test72 : Test deal72 2 2 min72 := by
  decide +kernel

private theorem estimate72 (u : ℕ) (hu : u≤2+2+3) :
    fee 7 363 179 10321 137 u ≤ min72 u + 4862923906834 := by
  interval_cases u <;> decide +kernel

theorem funded72 (hi : I.card≤262144) (hu : ∀i∈I,μ i≤7)
    (hz : Funded I μ 2 2 132162 h)
    (hw : Window I μ (fun _ => 137) (132162*7+h) 7 363 179 10321 (137*178305)) : False := by
  have ht := hz.dual (F:=fee 7 363 179 10321 137) hu
    (by decide +kernel : deal72.valid 2 2) test72 estimate72
  norm_num [Invoice.cap,deal72] at ht
  norm_num [Window,weight,size] at hw
  omega
end
end
section
open Finset Tensor Koala29.Contact.Syl
variable {k ι : Type} [Field k] [Infinite k] [CharP k 2130706433]
    {Γ : Finset k} {g : k → k[X]} {S T : k → k} {I : Finset ι} {site value : ι → k}
    {A B : Form4 k} {W : Fin 4 → Fin 4 → k[X]} {e w : ℕ}
    {H J G : k[X][X]} {D : (R k)[X]} {F : R k}
    {μ : ι → ℕ} {h b c : ℕ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
theorem Scene.triple_no (z : Scene Γ g S T I site value A B μ e h)
    (he : 4≤e) (he' : e≤5)
    (hb : 1≤b) (hc : b≤c) (hd : b+c+1=e)
    (hz : Funded I μ b c 132162 h) : False := by
  interval_cases e
  · have hw := z.width 795 241 11921 425 Dp Dp Dp Dp Dp
    rw [show b=1 by omega,show c=2 by omega] at hz
    exact funded61 z.high z.maxOrder hz hw
  have hw := z.width 363 179 10321 137 Dp Dp Dp Dp Dp
  rcases show b=1 ∨ b=2 by omega with hh|hh
  · rw [hh,show c=3 by omega] at hz
    exact funded71 z.high z.maxOrder hz hw
  rw [hh,show c=2 by omega] at hz
  exact funded72 z.high z.maxOrder hz hw

theorem lift_nat (P:k[X][X]) : (liftPlane P).natDegree=P.natDegree :=
  natDegree_map_eq_of_injective
    (show Function.Injective (mapRingHom (Aster71.Plane.Cramer.incl k)) from Polynomial.map_injective _ (Aster71.Plane.Cramer.incl k).injective) _

theorem Scene.still (z : Scene Γ g S T I site value A B μ e h)
    (he : 4≤e) (he' : e≤5) (hB : (polar k B).natDegree=e)
    (hwt : weighted (polar k A) 132162 (altitude 132162 (law A B)) ∧
      weighted (polar k B) 132162 (altitude 132162 (law A B)-132162))
    (hr : IsRelPrime A B) (hp : Plucker B W w) (parts : Parts I site value B w H D F)
    (hq : D.natDegree=1)
    (hs : ∀P:(R k)[X],P∣polar k B → P.IsPrimitive → IsRelPrime P P.derivative)
    (hh : H=J*G) (hb : 1≤J.natDegree) (hc : J.natDegree≤G.natDegree) :
    False := by
  have hk : H.natDegree+1=e := by
    rwa [parts.eq,natDegree_C_mul parts.hu,natDegree_mul parts.hp.ne_zero parts.hq.ne_zero,
      lift_nat,hq] at hB
  have hx : J*G ≠ 0 := by
    intro hn
    rw [hh,hn,natDegree_zero] at hk
    omega
  have hd := hk
  rw [hh,natDegree_mul (left_ne_zero_of_mul hx) (right_ne_zero_of_mul hx)] at hd
  refine z.triple_no he he' hb hc hd ?_
  have ha : (polar k A).natDegree≤e+2 := by rw [polar_natDegree];exact z.chart.y
  have h₁ := polar_prime hr
  have h₂ := z.data.lower
  have h₃ := z.height
  rw [mul_comm 132162] at h₃
  have h₄ : J.natDegree+G.natDegree+3=e+2 := by omega
  rw [h₃] at hwt
  exact parts.fund hp hh (lift_nat _) (lift_nat _) hb (by omega) hq z.chart.n z.data.inj
    (fun i hI => center_contact_pow (h₂ i hI))
    (fun _ h h' => small_degree h (by omega))
    (by rw [h₄];exact hwt.2) hs (by rw [h₄];exact ha) (by rw [h₄];exact hwt.1) h₁
end
end
section
set_option backward.isDefEq.respectTransparency true
open Polynomial Filter
open scoped Classical
section
open Tensor Koala29.Contact.Syl
variable {k : Type} [Field k] {H J G «Z» : k[X][X]} {E : (R k)[X]}
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
theorem lift_primitive (hh : (liftPlane H).IsPrimitive) : H.IsPrimitive := by
  intro c hc
  have h₁ := map_dvd (mapRingHom (mapRingHom (Aster71.Plane.Cramer.incl k))) hc
  change (C c).map (mapRingHom (Aster71.Plane.Cramer.incl k)) ∣ liftPlane H at h₁
  rw [map_C] at h₁
  have hu : IsUnit (c.map (Aster71.Plane.Cramer.incl k)) := hh _ h₁
  have hn : c≠0 := by
    intro h
    apply hu.ne_zero
    rw [h,Polynomial.map_zero]
  have he := natDegree_eq_zero_of_isUnit hu
  rw [natDegree_map_eq_of_injective (Aster71.Plane.Cramer.incl k).injective] at he
  have ht := eq_C_of_natDegree_eq_zero he
  have hc' : c.coeff 0≠0 := by
    intro h
    exact hn (by rw [ht,h,map_zero])
  rw [ht]
  exact (isUnit_iff_ne_zero.mpr hc').map C

theorem lift_relative (hh : (liftPlane H).IsPrimitive) (hd : H.natDegree≠0)
    (hr : IsRelPrime H «Z») : IsRelPrime (liftPlane H) (liftPlane «Z») := by
  have h := Koala29.Contact.resultant_ne_of_isRelPrime (Nat.pos_of_ne_zero hd)
    (show «Z».natDegree≤«Z».natDegree from le_rfl) hr
  obtain ⟨u,v,_,_,hv⟩ := exists_mul_add_mul_eq_C_resultant H «Z» le_rfl le_rfl (Or.inl hd)
  have hh' := congrArg (fun q => q.map (mapRingHom (Aster71.Plane.Cramer.incl k))) hv
  simp only [Polynomial.map_add,Polynomial.map_mul,map_C] at hh'
  intro a ha hb
  apply prim_relConst hh (show mapRingHom (Aster71.Plane.Cramer.incl k) (resultant H «Z») ≠ 0 from
    Polynomial.map_ne_zero h) ha
  rw [←hh']
  exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hb _)

theorem lift_contains (hh : (liftPlane H).IsPrimitive) (hd : H.natDegree≠0)
    (hs : ∀ J G:k[X][X],H=J*G → 1≤J.natDegree → J.natDegree≤G.natDegree → False)
    (hr : ¬ IsRelPrime (liftPlane H) E)
    {a b:R k} (ha : a≠0) (hb : b≠0) (he : C a*E=C b*liftPlane «Z») :
    liftPlane H ∣ E := by
  have hne : H≠0 := fun h => hd (by rw [h,natDegree_zero])
  have hp := lift_primitive hh
  have hr' : ¬ IsRelPrime H «Z» := by
    intro h
    apply hr
    have ht := (prim_relConst hh hb).mul_right (lift_relative («Z»:=«Z») hh hd h)
    rw [←he] at ht
    exact ht.of_dvd_right (dvd_mul_left ..)
  unfold IsRelPrime at hr'
  push Not at hr'
  obtain ⟨J,hJ,hZ,hu⟩ := hr'
  have hd' : J.natDegree≠0 := by
    intro h
    have hc := eq_C_of_natDegree_eq_zero h
    rw [hc] at hJ hu
    exact hu ((hp _ hJ).map C)
  obtain ⟨G,hG⟩ := hJ
  have hk : G.natDegree=0 := by
    by_contra hn
    rcases le_total J.natDegree G.natDegree with h|h
    · exact hs J G hG (by omega) h
    exact hs G J (hG.trans (mul_comm ..)) (by omega) h
  have he' := eq_C_of_natDegree_eq_zero hk
  have h₁ : C (G.coeff 0)∣H := by rw [←he',hG];exact dvd_mul_left .. 
  have hU : IsUnit G := he'.symm ▸ (hp _ h₁).map C
  have h₂ : H∣«Z» := by
    rw [hG]
    exact (mul_dvd_mul hZ (hU.dvd : G∣1)).trans (by rw [mul_one])
  have h₃ := map_dvd (mapRingHom (mapRingHom (Aster71.Plane.Cramer.incl k))) h₂
  apply (prim_relConst hh ha).dvd_of_dvd_mul_left
  rw [he]
  exact dvd_mul_of_dvd_right h₃ _

end
section
open Finset Tensor Koala29.Contact.Syl
variable {k ι : Type} [Field k] {H : k[X][X]} {D : (R k)[X]} {F : R k}
    {I : Finset ι} {site value : ι → Frozen k} {a : ι → Mark} {p N x : ℕ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
def Solid (H : k[X][X]) :=
  ∀ J G:k[X][X],H=J*G → 1≤J.natDegree → J.natDegree≤G.natDegree → False

theorem Solid.relative (h : Solid H) (hf : H.IsPrimitive) (hd : H.natDegree=p)
    (hp : 2≤p) {J:k[X][X]} (hj:J.natDegree=1) :
    IsRelPrime H J := by
  intro L hl hm
  by_cases he : L.natDegree=0
  · rw [eq_C_of_natDegree_eq_zero he] at hl ⊢
    exact isUnit_C.mpr (hf _ hl)
  have h₁ := natDegree_le_of_dvd hm (ne_zero_of_natDegree_gt (by omega : 0<J.natDegree))
  obtain ⟨G,hG⟩ := hl
  have hn : L*G≠0 := hG ▸ ne_zero_of_natDegree_gt (by omega : 0<H.natDegree)
  rw [hG,natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at hd
  exact (h L G hG (by omega) (by omega)).elim

theorem Records.center [Infinite k] [CharP k 2130706433] (z : Records I site value (liftPlane H) D F a)
    (hf : (liftPlane H).IsPrimitive) (hd : H.natDegree=p+1)
    (hp : 1≤p) (hc : ((p+1:ℕ):k)≠0) (hc' : ((p+1:ℕ):Frozen k)≠0)
    (hi : Set.InjOn site ↑I)
    (hw : weighted (liftPlane H) N ((p+1)*N+x)) (hh : Solid H) :
    (∑i∈I,(a i).crux (p+1)) ≤ (p+1)*N+(p+2)*x := by
  let L := hasseDeriv p (liftPlane H)
  have hd' : (liftPlane H).natDegree=p+1 := (lift_nat _).trans hd
  have hl : L.natDegree=1 := center_line hd' hc'
  have he : L=liftPlane (hasseDeriv p H) := by
    rw [show L=hasseDeriv p (liftPlane H) by rfl,liftPlane,hasseDeriv_map]
    rfl
  have hr : IsRelPrime (liftPlane H) L := by
    rw [he]
    exact lift_relative hf (by omega)
      (hh.relative (lift_primitive hf) hd (by omega) (center_line hd hc))
  have hn := Koala29.Contact.resultant_ne_of_isRelPrime
    (show 0<L.natDegree by omega) hd'.le hr.symm
  have h₁ : (∑i∈I,(a i).crux (p+1)) ≤
      (resultant L (liftPlane H) L.natDegree (p+1)).natDegree := by
    apply charge_length hn hi
    intro i hI
    unfold Mark.crux
    split
    · rename_i hv
      rw [←xd_taylor,←moved_resultant (site i) (value i) hd'.le]
      have hb : Koala29.Contact.Syl.ordinary (moved (site i) (value i) L) 1 :=
        center_pass (e:=p) (hv ▸ (z i hI).1.vertical)
      have h' := order_resultant (show 1≤L.natDegree by omega) hb (z i hI).1.ord.low (q:=p+1)
      rwa [one_mul] at h'
    simp
  rw [hl] at h₁
  have h₂ := h₁.trans (degree_resultant (center_weight (e:=p) hw) hw)
  rw [one_mul,add_mul,add_mul] at h₂
  rw [add_mul,add_mul]
  omega
end
end
section
open Polynomial Filter
open scoped Classical
section
open Finset Tensor Koala29.Contact.Syl
variable {K : Type} [Field K] {P A U : (Polynomial K)[X]} {s v u d : ℕ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
theorem at_eval {b : (Polynomial K)} (hb : «X»∣b) (h : Koala29.Contact.Syl.ordinary A u) :
    («X»:(Polynomial K))^u ∣ A.eval b := by
  rw [A.as_sum_range_C_mul_X_pow,eval_finsetSum]
  apply dvd_sum
  intro i hi
  rw [eval_mul,eval_C,eval_pow,eval_X]
  have h₀ := mul_dvd_mul (h i) (pow_dvd_pow_of_dvd hb i)
  rw [← pow_add] at h₀
  exact (pow_dvd_pow _ (by omega)).trans h₀

theorem At.equiv (h : At P 1 1) (hf : fiber P≠0) :
    (P.coeff 1).coeff 0≠0 := by
  intro hz
  have hv : vertical_order P 2 := by
    intro j hj
    by_cases h' : j=1
    · subst j
      exact X_dvd_iff.mpr hz
    exact h.vertical j (by omega)
  have hn : 2≤(fiber P).rootMultiplicity 0 := by
    rw [le_rootMultiplicity_iff hf,map_zero,sub_zero]
    exact vertical_equiv.mp hv
  have := h.vert
  omega

private theorem quadratic_eval (hd : P.natDegree≤2) (b : (Polynomial K)) :
    P.eval b=P.coeff 0+P.coeff 1*b+P.coeff 2*b^2 := by
  have he := congrArg (Polynomial.eval b)
    (as_sum_range_C_mul_X_pow' P (show P.natDegree<3 by omega))
  simpa [eval_finsetSum,sum_range_succ] using he

theorem At.approx (h : At P 1 1) (hf : fiber P≠0) (hd : P.natDegree≤2) (n : ℕ) :
    ∃ b:(Polynomial K), «X»∣b ∧ («X»:(Polynomial K))^(n+1) ∣ P.eval b := by
  induction n with
  | zero =>
    refine ⟨0,dvd_zero _,?_⟩
    rw [quadratic_eval hd]
    simpa using h.vertical 0 Dp
  | succ n ih =>
    obtain ⟨a,ha,r,hr⟩ := ih
    let c := C (-(r.coeff 0)/(P.coeff 1).coeff 0)
    let b := a+«X»^(n+1)*c
    have hb : «X»∣b := dvd_add ha (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
    refine ⟨b,hb,?_⟩
    have ht : P.eval b=«X»^(n+1)*(r+c*(P.coeff 1+P.coeff 2*(a+b))) := by
      rw [quadratic_eval hd] at hr ⊢
      unfold b
      linear_combination hr
    rw [ht,pow_succ (n:=n+1),mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)]
    rw [X_dvd_iff]
    simp [c,X_dvd_iff.mp ha,X_dvd_iff.mp hb,div_mul_cancel₀ _ (h.equiv hf)]

theorem At.branch (h : At P 1 1) (hf : fiber P≠0) (hd : P.natDegree≤2)
    (ha : A.natDegree≤d)
    (ht : Koala29.Contact.Syl.ordinary (C «X»*A-«X»*(P*U)) (u+1)) :
    («X»:(Polynomial K))^u ∣ resultant P A 2 d := by
  obtain ⟨b,hb,hr⟩ := h.approx hf hd u
  have hw := at_eval hb ht
  simp only [eval_sub,eval_mul,eval_C,eval_X] at hw
  have hw' := dvd_add hw (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hr (U.eval b)) b)
  rw [sub_add_cancel,pow_succ',mul_dvd_mul_iff_left X_ne_zero] at hw'
  obtain ⟨L,G,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant P A hd ha (.inl Dp)
  have he' := congrArg (Polynomial.eval b) he
  simp only [eval_add,eval_mul,eval_C] at he'
  rw [←he']
  exact dvd_add (dvd_mul_of_dvd_left ((pow_dvd_pow _ (by omega : u≤u+1)).trans hr) _)
    (dvd_mul_of_dvd_left hw' _)

theorem At.arc (h : At P s v) (hf : fiber P≠0) (hd : P.natDegree=2)
    (ha : A.natDegree≤d) (hu : U.natDegree+3≤d)
    (ht : 0<u → Koala29.Contact.Syl.ordinary (C «X»*A-«X»*(P*U)) (u-1+2)) :
    («X»:(Polynomial K))^(u*s-(v-s)) ∣ resultant P A 2 d := by
  obtain ⟨h₁,h₂,h₃⟩ := h.bounds hf
  by_cases hx : u=0 ∨ s=0
  · rcases hx with hx|hx <;> simp [hx]
  have h₄ := ht (by omega)
  rw [show u-1+2=u+1 by omega] at h₄
  by_cases hw : v=1
  · subst v
    have hs : s=1 := by omega
    subst s
    rw [mul_one, Nat.sub_self,Nat.sub_zero]
    exact h.branch hf hd.le ha h₄
  have he := order_resultant (q:=d) (h₁.trans h₂) h.ord.low h₄
  rw [hd] at he
  have hp : (-(«X»*U)).natDegree+2≤d := by
    rw [natDegree_neg]
    have h₅ := natDegree_mul_le (p:=(«X»:(Polynomial K)[X])) (q:=U)
    rw [natDegree_X] at h₅
    omega
  rw [show C «X»*A-«X»*(P*U)=C «X»*A+P*(-(«X»*U)) by ring,
    resultant_add_mul_right _ _ _ _ _ hp hd.le,resultant_C_mul_right] at he
  by_cases hy : u*s-(v-s)=0
  · simp [hy]
  have hn : s*(u+1)=(2+(u*s-(v-s))) := by rw [mul_add,mul_one,mul_comm s u];omega
  rw [hn,pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)] at he
  exact he
end
section
open Tensor Koala29.Contact.Syl Finset
section
variable {K ι : Type} [Field K] {P Q A J G : (Polynomial K)[X]} {U : (Polynomial K)} {p q N h x y w m : ℕ}
    {I : Finset ι} {site value : ι → K} {μ : ι → ℕ} {a : ι → Mark}
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
theorem Records.arc (z : Records I site value P Q U a)
    (hi : Set.InjOn site ↑I) (hp : P.IsPrimitive) (hd : P.natDegree=2) (hq : Q.natDegree=3)
    (hx : weighted P N (2*N+x)) (ha : A.natDegree≤6) (hw : weighted A N (6*N+h))
    (hr : IsRelPrime P A) (hc : gates I site value μ A (C U*(P*Q))) :
    (∑i∈I,mark2.gain (μ i) (a i).s (a i).v) ≤ 12*N+2*h+6*x := by
  have hn := Koala29.Contact.resultant_ne_of_isRelPrime (by omega : 0<P.natDegree) ha hr
  rw [hd] at hn
  have hb := degree_resultant hx hw
  refine (charge_length hn hi ?_).trans (hb.trans (by omega))
  intro i hI
  have ht := moved_resultant (R:=P) (site i) (value i) ha
  rw [hd] at ht
  rw [←xd_taylor,←ht]
  refine (z i hI).1.arc (U:=moved (site i) (value i) (C U*Q))
    (moved_full _ _ hp) (by rw [moved_natDegree,hd]) (by rw [moved_natDegree];exact ha)
    (by rw [moved_natDegree];have := natDegree_C_mul_le U Q;omega) ?_
  intro hu
  rw [←map_mul,mul_left_comm]
  exact (hc i hI).2.2 hu

theorem At.linear (a b : K) {s : ℕ} (ha : At (moved a b P) s 3)
    (hf : P.IsPrimitive) (hj : J.natDegree=1) (hg : G.natDegree=2) (he : P=J*G) :
    Koala29.Contact.Syl.ordinary (moved a b J) 1 := by
  have hn := moved_full a b hf
  have hz := ha.vert
  rw [he,map_mul,fiber_mul] at hz hn
  rw [rootMultiplicity_mul hn] at hz
  have ht := natDegree_le_of_dvd (pow_rootMultiplicity_dvd (fiber (moved a b G)) 0)
    (right_ne_zero_of_mul hn)
  rw [map_zero,sub_zero,natDegree_X_pow] at ht
  have hb := ht.trans natDegree_map_le
  rw [moved_natDegree,hg] at hb
  have hl := (le_rootMultiplicity_iff (left_ne_zero_of_mul hn)).mp
    (show 1≤(fiber (moved a b J)).rootMultiplicity 0 by omega)
  rw [map_zero,sub_zero] at hl
  intro i
  by_cases hi : i=0
  · subst i
    rw [Nat.sub_zero,pow_one]
    exact vertical_equiv.mpr hl 0 Dp
  simp [show 1-i=0 by omega]

theorem Records.linear (z : Records I site value P Q U a)
    (hi : Set.InjOn site ↑I) (hp : P.IsPrimitive) (hd : P.natDegree=3) (hq : Q.natDegree=2)
    (hx : weighted P N (3*N+x)) (ha : A.natDegree≤6) (hw : weighted A N (6*N+h))
    (hr : IsRelPrime P A) (hc : gates I site value μ A (C U*(P*Q)))
    (hj : J.natDegree=1) (hg : G.natDegree=2) (he : P=J*G) :
    (∑i∈I,markL.gain (μ i) (a i).s (a i).v) ≤ 6*N+h+6*x := by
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
  simp only [markL]
  split
  · rename_i hv
    have ha' := (z i hI).1
    rw [hv] at ha'
    rw [←mul_one (μ i)]
    refine linear_result (V:=moved (site i) (value i) (C U*(G*Q)))
      (by rw [moved_natDegree,hj]) ?_ Dp (ha'.linear _ _ hp hj hg he) ?_
    · rw [moved_natDegree]
      have h₄ := natDegree_C_mul_le U (G*Q)
      have h₅ := natDegree_mul_le (p:=G) (q:=Q)
      omega
    intro hu
    have h₄ := (hc i hI).2.2 hu
    rw [←map_mul,show J*(C U*(G*Q)) = C U*(P*Q) by rw [he];ring]
    exact h₄
  simp
end
section
variable {K : Type} [Field K] {P Q A : (Polynomial K)[X]} {U : (Polynomial K)} {p q N h x y w m : ℕ}
    {ι : Type} {I : Finset ι} {site value : ι → K} {μ : ι → ℕ} {a : ι → Mark}
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
theorem Records.bundle (z : Records I site value P Q U a)
    (hi : Set.InjOn site ↑I) (hp : P.IsPrimitive) (hq : Q.IsPrimitive)
    (hd : P.natDegree=p) (he : Q.natDegree=q) (hu : U≠0) (hl : 2≤p+q)
    (hc : gates I site value μ A (C U*(P*Q)))
    (ha : A.natDegree≤p+q+1) (hw : weighted A N ((p+q+1)*N+h))
    (hr : IsRelPrime P A) (hb : ∀j:ℕ, 0<j → j≤p+q → (j:K)≠0)
    (hf : 2≤p → IsRelPrime P P.derivative)
    (hx : weighted P N (p*N+x)) (hy : weighted (C U*Q) N (q*N+(y+U.natDegree)))
    (hh : x+y+U.natDegree ≤ h) (hD : D2 I site value Q U q w)
    (he' :
      (I.filter fun i => eligible (P*Q) U (site i) (value i) (μ i)).card ≤ m+(p+q)*w)
    : ∃ y, Writ I μ p q N h m a x y w := by
  obtain ⟨h₁,h₂⟩ := z.signal hp hq hd he hu hl hc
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

structure Gild (I : Finset ι) (μ : ι→ℕ) (p q N h m:ℕ) : Prop where
  base : Waged I μ p q N h m
  two : p=2 → q=3 → Bonus mark2 I μ p q N h m
  three : p=3 → q=2 → Bonus mark3 I μ p q N h m ∨ Bonus markL I μ p q N h m

variable {k : Type} [Field k] [Infinite k] [CharP k 2130706433] {B : Form4 k} {T : Fin 4 → Fin 4 → k[X]} {w : ℕ}
    {ι : Type} {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}
    {H : k[X][X]} {D A : (R k)[X]} {F : R k} {m : ℕ}

theorem Parts.gild (z : Parts I site value B w H D F) (g : Plucker B T w)
    (hb : MvPolynomial.degreeOf 2 B ≤ 1 ∧ MvPolynomial.degreeOf 3 B ≤ 1)
    (hi : Set.InjOn site ↑I) (hd : (liftPlane H).natDegree=p) (he : D.natDegree=q)
    (hl : 3≤p+q) (hc : gates I (fun i => Aster71.Plane.Cramer.incl k (site i)) (fun i => Aster71.Plane.Cramer.incl k (value i))
      μ A (polar k B))
    (ha : A.natDegree≤p+q+1) (hw : weighted A N ((p+q+1)*N+h))
    (hh : weighted (polar k B) N ((p+q+1)*N+h-N)) (hr : IsRelPrime A (polar k B))
    (ht : ∀j:ℕ, 0<j → j≤p+q → (j:Frozen k)≠0)
    (hf : 2≤p → IsRelPrime (liftPlane H) (liftPlane H).derivative)
    (hy :
      (I.filter fun i => eligible (liftPlane H * D) F (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i))
        (μ i)).card ≤ m+(p+q)*w) :
    Gild I μ p q N h m := by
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
  obtain ⟨b,hb₀⟩ := Records.bundle ha' hi' z.hp z.hq hd he z.hu (by omega) hc ha hw hr' ht hf hx h₁ h₂ hp hy

  refine ⟨⟨a,x,b,w,hb₀⟩,?_,?_⟩
  · rintro hp hq
    rw [hp] at hd hx
    rw [hq] at he
    rw [hp,hq] at ha hw hb₀ ⊢
    refine ⟨a,x,b,w,hb₀,?_⟩
    exact Records.arc ha' hi' z.hp hd he hx ha hw hr' hc
  rintro hp hq
  rw [hp] at hd hx
  rw [hq] at he
  rw [hp,hq] at ha hw hb₀ ⊢
  have ht' : H.natDegree=3 := (lift_nat H).symm.trans hd
  by_cases hx' : Solid H
  · left
    refine ⟨a,x,b,w,hb₀,?_⟩
    have hC : ((2+1:ℕ):k)≠0 := by
      rw [Ne,CharP.cast_eq_zero_iff k 2130706433]
      decide
    have hv := Records.center ha' z.hp (p:=2) ht' Dp hC (ht 3 Dp (by omega)) hi' hx hx'
    simpa only [mark3,zero_mul,add_zero,Mark.crux] using hv
  right
  refine ⟨a,x,b,w,hb₀,?_⟩
  unfold Solid at hx'
  push Not at hx'
  obtain ⟨J,G,hG,hj,hg⟩ := hx'
  have hh : J*G≠0 := hG ▸ ne_zero_of_natDegree_gt (by omega : 0<H.natDegree)
  rw [hG,natDegree_mul (left_ne_zero_of_mul hh) (right_ne_zero_of_mul hh)] at ht'
  have hp' : liftPlane H=liftPlane J*liftPlane G := by rw [hG,liftPlane,Polynomial.map_mul];rfl
  simp only [markL,one_mul]
  exact Records.linear ha' hi' z.hp hd he hx ha hw hr' hc
    (by rw [lift_nat];omega) (by rw [lift_nat];omega) hp'
end
end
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
private def u : Frame := ⟨790,302,11804,604,1098,0⟩
private def v : Frame := ⟨98,53,12297,71,157,21⟩
private def b : Wage := ⟨982068932970162990,143416232691810032,215124349037714976,17927029086476226,86049722228774304⟩
private def r (i:ℕ) := [0, 0, 215124349037714976, 444590303958299312, 803130885687824280, 1466430961887445434, 2129398794504642958, 2828552928877216668].getD i 0

private theorem test : Verify b markL 3 2 r := by decide +kernel

private theorem check (i:ℕ) (hi:i≤7) :
    19885*u.right 6 i + 873976*v.right 6 i ≤
    19885*u.left 6 i + 873976*v.left 6 i + r i + 1069880547063327357696 := by
  interval_cases i <;> decide +kernel

theorem Bonus.scale62W (z : Bonus markL I μ 3 2 132162 h m)
    (hu : ∀i∈I,μ i≤7) (hl : 178305≤I.card) (hs : I.card≤262144)
    (h₁ : Frame.draw ⟨790,302,11804,604,1098,0⟩ I μ 6 h m)
    (h₂ : Frame.draw ⟨98,53,12297,71,157,21⟩ I μ 6 h m) : False := by
  have ht := z.dual (u:=u) (v:=v) hu h₁ h₂ (by decide : b.sound markL 3 2) test check
  norm_num [Frame.start,Frame.finish,slice,cells,degrees,toll,tri,sq,price,b,Wage.top,markL,u,v] at ht
  omega
end Aster71.Plane.Cramer.Flux
end
