import ProximityPrize.SubmissionLower.QuadLoomFluxDuty51W
import ProximityPrize.SubmissionLower.QuadLoomFluxWakeRefocus
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.Cramer.Flux
section
open Polynomial Filter
open scoped Classical
section
open Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
def Mark.gain3 (a:Mark) := a.price+CubicFee.boost a

structure Gift {ι : Type*} (I : Finset ι) (μ : ι → ℕ) (p q N h m : ℕ)
    (a : ι → Mark) (x y w : ℕ) : Prop where
  site : ∀i∈I, (a i).good p q (μ i)
  space : x+y+(∑i∈I,(a i).t) ≤ h
  static : (∑i∈I,(a i).fee) ≤ (p-1)*(p*N+2*x)
  dynamic : q*w+(∑i∈I,(a i).gain3) ≤ q^2*N+2*q*y
  turn : (∑i∈I,(a i).boost (μ i)) ≤ m+q*w
  line : p=1 → (∑i∈I,μ i*(a i).s) ≤ (p+q+1)*N+h+(p+q+1)*x


def Prize3 {ι:Type} (z : Benefit) (I : Finset ι) (μ : ι → ℕ)
    (p q N h m : ℕ) :=
  ∃ (a:ι → Mark) (x y w:ℕ), Gift I μ p q N h m a x y w ∧
    (∑i∈I,z.gain (μ i) (a i).s (a i).v) ≤ z.n*N + z.h*h + z.x*x

def Wage.extra3 (b : Wage) (z : Benefit) (u : ℕ) (a : Mark) :=
  b.t*a.t + b.c*a.fee + b.d*a.gain3 + b.f*z.gain u a.s a.v + b.k*a.boost u

variable {ι : Type} {I : Finset ι} {μ : ι → ℕ} {a : ι → Mark} {b : Wage} {g : Benefit}
    {p q N h m w x y : ℕ}

theorem Gift.added (z : Gift I μ p q N h m a x y w) (hb : b.soundD g p q)
    (h₀ : (∑i∈I,g.gain (μ i) (a i).s (a i).v) ≤ g.n*N+g.h*h+g.x*x) :
    (∑i∈I,b.extra3 g (μ i) (a i)) ≤ b.top g p q N h m := by
  obtain ⟨hx,hy,hw⟩ := hb
  have hf' := Nat.mul_le_mul_left b.f h₀
  have hk' := Nat.mul_le_mul_left b.k z.turn
  have h₁ := Nat.mul_le_mul_right x hx
  have h₂ := Nat.mul_le_mul_right y hy
  have h₃ := Nat.mul_le_mul_right w hw
  have h₄ := Nat.mul_le_mul_left b.t z.space
  have h₅ := Nat.mul_le_mul_left b.c z.static
  have h₆ := Nat.mul_le_mul_left b.d z.dynamic
  simp only [Wage.extra3,Wage.top,sum_add_distrib,←mul_sum]
  simp only [mul_add,add_mul,←mul_assoc] at h₁ h₂ h₃ h₄ h₅ h₆ hf' hk' ⊢
  omega


abbrev Inspect3 (b : Wage) (g : Benefit) (p q : ℕ) (v : ℕ → ℕ) :=
  ∀ u : Fin (p+q+3), ∀ s l : Fin (p+1), ∀ r j : Fin (q+1), ∀ z : Bool,
    s.val ≤ l.val → (s.val=0 → l.val=0) → r.val ≤ j.val → (r.val=0 → j.val=0) →
    (z=true → u.val-1 ≤ s.val+r.val ∧ u.val ≤ l.val+j.val) →
    v u.val ≤ b.extra3 g u.val ⟨s,r,l,j,minimumT u s r z⟩

theorem Inspect3.le {v : ℕ → ℕ} (hc : Inspect3 b g p q v) {u : ℕ} {a : Mark}
    (hu : u ≤ p+q+2) (ha : a.good p q u) :
    v u ≤ b.extra3 g u a := by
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
  simp only [Wage.extra3,Mark.fee,Mark.gain3,CubicFee.boost,Mark.price,Mark.boost,ht,hn,
    false_and,and_false,if_false]
  have h := Nat.mul_le_mul_left b.t h'
  omega

section
variable {ι : Type} {I : Finset ι} {μ : ι → ℕ} {p q h m f g c : ℕ}
    {u v : Frame} {b : Wage} {r : ℕ → ℕ}

theorem Prize3.dual {a : Benefit} (z : Prize3 a I μ p q 132162 h m)
    (hu : ∀i∈I,μ i≤p+q+2)
    (h₁ : u.draw I μ (p+q+1) h m) (h₂ : v.draw I μ (p+q+1) h m)
    (hb : b.soundD a p q) (hc : Inspect3 b a p q r)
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
theorem Records.wrap3 (z : Records I site value P Q U a)
    (hi : Set.InjOn site ↑I) (hp : P.IsPrimitive) (hq : Q.IsPrimitive)
    (hd : P.natDegree=3) (he : Q.natDegree=3) (hu : U≠0) (hl : 2≤3+3)
    (hc : gates I site value μ A (C U*(P*Q)))
    (ha : A.natDegree≤3+3+1) (hw : weighted A N ((3+3+1)*N+h))
    (hr : IsRelPrime P A) (hb : ∀j:ℕ, 0<j → j≤3+3 → (j:K)≠0)
    (hf : 2≤3 → IsRelPrime P P.derivative)
    (hx : weighted P N (3*N+x)) (hy : weighted (C U*Q) N (3*N+(y+U.natDegree)))
    (hh : x+y+U.natDegree ≤ h) (hD : CubicFee.Extra I site value P Q U w)
    (he' :
      (I.filter fun i => boundPoint (P*Q) Q U (site i) (value i) (μ i)).card ≤ m+3*w)
    : ∃ y, Gift I μ 3 3 N h m a x y w := by
  obtain ⟨h₁,h₂⟩ := z.call hp hq hd he hu hl hc
  have hs : (∑i∈I,(a i).t) ≤ U.natDegree := by
    refine charge_length hu hi (fun i h => ?_)
    rw [(z i h).2.2]
    exact pow_rootMultiplicity_dvd U _
  let b := U.natDegree - (∑i∈I,(a i).t)
  refine ⟨y+b,h₁,by unfold b;omega,z.stat hi hp hd hx (fun _ => hb 3 (by omega) (by omega)) hf,
    ?_,h₂.trans he',?_⟩
  · have hq' := hD a N _ z hy
    have hE : ∑i∈I,U.rootMultiplicity (site i) = ∑i∈I,(a i).t :=
      sum_congr rfl fun i h => (z i h).2.2.symm
    rw [sum_add_distrib,←mul_sum,hE] at hq'
    have hb' := Nat.add_sub_of_le hs
    have ht' : (∑i∈I,(a i).t)+b = U.natDegree := hb'
    rw [← ht',mul_add,mul_add] at hq'
    simp only [Mark.gain3]
    rw [mul_add (2*3)]
    omega
  intro hp'
  exact z.line hi hp (hd.trans hp') (hp' ▸ hx) (by omega) ha hw hr hc

end
section
variable {p q N h : ℕ} {ι : Type}
variable {k : Type} [Field k] [Infinite k] [CharP k 2130706433] {B : Form4 k} {T : Fin 4 → Fin 4 → k[X]} {w : ℕ}
    {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}
    {H : k[X][X]} {D A : (R k)[X]} {F : R k} {m : ℕ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
theorem Parts.prize3 (z : Parts I site value B w H D F) (g : Plucker B T w)
    (hb : MvPolynomial.degreeOf 2 B ≤ 1 ∧ MvPolynomial.degreeOf 3 B ≤ 1)
    (hi : Set.InjOn site ↑I) (hd : (liftPlane H).natDegree=3) (he : D.natDegree=3)
    (hl : 3≤3+3) (hc : gates I (fun i => Aster71.Plane.Cramer.incl k (site i)) (fun i => Aster71.Plane.Cramer.incl k (value i))
      μ A (polar k B))
    (ha : A.natDegree≤3+3+1) (hw : weighted A N ((3+3+1)*N+h))
    (hh : weighted (polar k B) N ((3+3+1)*N+h-N)) (hr : IsRelPrime A (polar k B))
    (ht : ∀j:ℕ, 0<j → j≤3+3 → (j:Frozen k)≠0)
    (hf : 2≤3 → IsRelPrime (liftPlane H) (liftPlane H).derivative)
    (hy :
      (I.filter fun i => boundPoint (liftPlane H * D) D F (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i))
        (μ i)).card ≤ m+3*w) :
    CubicFee.Extra I (fun i=>Aster71.Plane.Cramer.incl k (site i)) (fun i=>Aster71.Plane.Cramer.incl k (value i)) (liftPlane H) D F w →
    Solid H → Prize3 mark3 I μ 3 3 N h m := by
  intro hp hx'
  have hi' : Set.InjOn (fun i => Aster71.Plane.Cramer.incl k (site i)) ↑I :=
    fun _ hx _ hy hxy => hi hx hy ((Aster71.Plane.Cramer.incl k).injective hxy)
  rw [z.eq] at hc hh hr
  have hr' : IsRelPrime (liftPlane H) A :=
    fun L h₁ h₂ => hr h₂ (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h₁ D) (C F))
  obtain ⟨x,y,hx,hy',h₁,h₂⟩ := divide_weight1 z.hp.ne_zero z.hq.ne_zero z.hu hd he hh
  obtain ⟨a,ha'⟩ := records z.hp z.hq I (fun i => Aster71.Plane.Cramer.incl k (site i))
    (fun i => Aster71.Plane.Cramer.incl k (value i)) F
  obtain ⟨b,hb₀⟩ := Records.wrap3 ha' hi' z.hp z.hq hd he z.hu (by omega) hc ha hw hr' ht hf hx h₁ h₂ hp hy
  have ht' : H.natDegree=3 := (lift_nat H).symm.trans hd
  refine ⟨a,x,b,w,hb₀,?_⟩
  have hC : ((2+1:ℕ):k)≠0 := by
    rw [Ne,CharP.cast_eq_zero_iff k 2130706433]
    decide
  have hv := Records.center ha' z.hp (p:=2) ht' (by decide) hC (ht 3 (by decide) (by omega)) hi' hx hx'
  simpa only [mark3,zero_mul,add_zero,Mark.crux] using hv
end
end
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
theorem Parts.prizeRiver (z : Parts I site value B w H D F)
    (h : Firm Γ g S T I site value A B) (hp : Plucker B W w)
    (t : Track A B E w) (he : 4≤e) (he' : e≤6)
    (hd : e+1=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hB : (polar k B).natDegree=e)
    (hn : IsRelPrime D E)
    (h₄:(liftPlane H).natDegree=3) (h₅:D.natDegree=3)
    (h₆:CubicFee.Extra I (fun i=>Aster71.Plane.Cramer.incl k (site i)) (fun i=>Aster71.Plane.Cramer.incl k (value i)) (liftPlane H) D F w)
    (hs₀:Solid H)
    (u v : Frame) (hu : u.ready e) (hv : v.ready e) :
    ∃ (μ : ι→ℕ) (r m : ℕ), (∀i∈I,μ i≤e+2) ∧ 178305≤I.card ∧
      Prize3 mark3 I μ 3 3 132162 r m ∧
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
    have h₇ : 3+3=e := by omega
    refine z.prize3 hp h.den.2 h.sites h₄ h₅ (by omega)
      (fun i _ => center_contact_pow (hμ i).1) (by rw [h₇];exact hA) (by rw [h₇];exact hx)
      (by rw [h₇];exact hy) (polar_prime h.reduced)
      (fun j hl hu => Tensor.small_degree hl (by omega)) (fun _ => hs') ?_ h₆ hs₀
    rwa [h₅] at hc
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
private def u : Frame := ⟨65,59,10522,46,140,18⟩
private def v : Frame := ⟨232,226,10265,168,289,0⟩
private def b : Wage := ⟨1000000319540369040,16186633834543052,112070252506290064,160012061842163648,112070252506290064⟩
private def r (i:ℕ) := [0, 0, 16186633834543052, 128256886340833116, 368584025187956296, 816865035213116552, 1249577503571489640, 2025437318099278552, 2585788580630728872].getD i 0

private theorem test : Inspect3 b mark3 3 3 r := by decide +kernel

private theorem check (i:ℕ) (hi:i≤8) :
    1405655*u.right 7 i + 268197*v.right 7 i ≤
    1405655*u.left 7 i + 268197*v.left 7 i + r i + 628937167519891834205 := by
  interval_cases i <;> decide +kernel

theorem Prize3.duty73Z (z : Prize3 mark3 I μ 3 3 132162 h m)
    (hu : ∀i∈I,μ i≤8) (hl : 178305≤I.card) (hs : I.card≤262144)
    (h₁ : Frame.draw ⟨65,59,10522,46,140,18⟩ I μ 7 h m)
    (h₂ : Frame.draw ⟨232,226,10265,168,289,0⟩ I μ 7 h m) : False := by
  have ht := z.dual (u:=u) (v:=v) hu h₁ h₂ (by decide : b.soundD mark3 3 3) test check
  norm_num [Frame.start,Frame.finish,slice,cells,degrees,toll,tri,sq,price,b,Wage.top,mark3,u,v] at ht
  omega
end Aster71.Plane.Cramer.Flux
end
