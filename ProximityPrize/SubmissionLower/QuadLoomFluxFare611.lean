import ProximityPrize.SubmissionLower.QuadLoomFluxScale62W
import ProximityPrize.SubmissionLower.QuadLoomFluxScale51
import ProximityPrize.SubmissionLower.QuadLoomFluxScale61
import ProximityPrize.SubmissionLower.QuadLoomFluxScale64
import ProximityPrize.SubmissionLower.QuadLoomFluxScale62Z
import ProximityPrize.SubmissionLower.QuadLoomFluxScale63O
import ProximityPrize.SubmissionLower.QuadLoomFluxDuty51W
import ProximityPrize.SubmissionLower.QuadLoomFluxDuty51Z
import ProximityPrize.SubmissionLower.QuadLoomFluxDuty52J
import ProximityPrize.SubmissionLower.QuadLoomFluxDuty53V
import ProximityPrize.SubmissionLower.QuadLoomFluxDuty63J
import ProximityPrize.SubmissionLower.QuadLoomFluxDuty64V
import ProximityPrize.SubmissionLower.QuadLoomFluxDuty71J
import ProximityPrize.SubmissionLower.QuadLoomFluxDuty74J
import ProximityPrize.SubmissionLower.QuadLoomFluxDuty75V
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.Cramer.Flux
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
theorem Parts.gildRiver (z : Parts I site value B w H D F)
    (h : Firm Γ g S T I site value A B) (hp : Plucker B W w)
    (t : Track A B E w) (he : 4≤e) (he' : e≤6)
    (hd : e+1=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hB : (polar k B).natDegree=e)
    (hn : IsRelPrime (liftPlane H*D) E)
    (u v : Frame) (hu : u.ready e) (hv : v.ready e) :
    ∃ (μ : ι→ℕ) (r m : ℕ), (∀i∈I,μ i≤e+2) ∧ 178305≤I.card ∧
      Gild I μ (liftPlane H).natDegree D.natDegree 132162 r m ∧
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
  have h₃ := z.protect1 t h.num.2 h.den.2 h.sites rfl rfl (by omega)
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
    refine z.gild hp h.den.2 h.sites rfl rfl (by omega)
      (fun i _ => center_contact_pow (hμ i).1) (by rw [hd'];exact hA) (by rw [hd'];exact hx)
      (by rw [hd'];exact hy) (polar_prime h.reduced)
      (fun j hl hu => Tensor.small_degree hl (by omega)) (fun _ => hs') ?_
    rw [hd']
    exact hc
  · exact u.pull hu h hd ha hu' hr
      (Gulf.grant hf (by omega) hw' z.eq hA hq hl hk hU hZ.1 u.L 132162)
  exact v.pull hv h hd ha hu' hr
    (Gulf.grant hf (by omega) hw' z.eq hA hq hl hk hU hZ.2 v.L 132162)
end Aster71.Plane.Cramer.Flux
end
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
section
end
section
private theorem not_small {K:Type} [Field K] {P M:(Polynomial K)[X]} (h : P.IsPrimitive)
    (hn : ¬ IsRelPrime P M) : 0<P.natDegree := by
  by_contra! hx
  apply hn
  intro L h₁ _
  have hd := natDegree_le_of_dvd h₁ h.ne_zero
  rw [eq_C_of_natDegree_eq_zero (show L.natDegree=0 by omega)] at h₁ ⊢
  exact isUnit_C.mpr (h _ h₁)
theorem Firm.flux_duty5 (h : Firm Γ g S T I site value A B)
    (hd : 5=max (degreeOf 1 A) (degreeOf 1 B+1)) (hB : (polar k B).natDegree=4)
    (hp : Plucker B W w)
    (t : Flux.Track A B (energy A W) w) (ho : Operates A B W)
    (hD : plate B≠0) (hE : energy A W≠0) :
    False := by
  obtain ⟨H,D,F,z,hr,hn⟩ := h.flux_high5 hd hB hp t ho hD hE
  have hp' := not_small z.hp hn
  have hk : (liftPlane H).natDegree+D.natDegree=4 := by
    rw [z.eq,natDegree_C_mul z.hu,natDegree_mul z.hp.ne_zero z.hq.ne_zero] at hB
    exact hB
  obtain ⟨μ,r,m,hu,hl,hq,h₁,h₂⟩ := z.grantRiver h hp t (by decide : 4≤4) Dp
    hd hB hr ⟨1016,302,14211,740,1323,0⟩ ⟨141,74,14737,100,154,25⟩ Dp Dp
  obtain ⟨μ',r',m',hu',hl',hq',h₁',h₂'⟩ := z.grantRiver h hp t (by decide : 4≤4) Dp
    hd hB hr ⟨709,243,14366,442,957,0⟩ ⟨880,302,14238,550,1187,0⟩ Dp Dp
  have := z.hpos
  have hx : D.natDegree≤3 := by omega
  have hy : 1≤D.natDegree := by omega
  generalize hz : D.natDegree = q at hk hq hq' hx hy
  interval_cases q
  · rw [show (liftPlane H).natDegree=3 by omega] at hq'
    rcases hq'.three rfl with c|c
    · exact c.duty51Z hu' hl' h.size h₁' h₂'
    exact c.duty51W hu' hl' h.size h₁' h₂'
  · rw [show (liftPlane H).natDegree=2 by omega] at hq
    exact hq.base.duty52J hu hl h.size h₁ h₂
  · rw [show (liftPlane H).natDegree=1 by omega] at hq
    exact (hq.one rfl).duty53V hu hl h.size h₁ h₂


theorem Firm.flux_duty7 (h : Firm Γ g S T I site value A B)
    (hd : 7=max (degreeOf 1 A) (degreeOf 1 B+1)) (hB : (polar k B).natDegree=6)
    (hp : Plucker B W w)
    (t : Flux.Track A B (energy A W) w) (ho : Operates A B W)
    (hD : plate B≠0) (hE : energy A W≠0) :
    ∃ H D F, Parts I site value B w H D F ∧ IsRelPrime D (energy A W) ∧
      ¬ IsRelPrime (liftPlane H) (energy A W) ∧ 2≤D.natDegree ∧ D.natDegree≤3 := by
  obtain ⟨H,D,F,z,hr,hn⟩ := h.flux_high7 hd hB hp t ho hD hE
  refine ⟨H,D,F,z,hr,hn,?_⟩
  by_contra! hh
  have hp' := not_small z.hp hn
  have hk : (liftPlane H).natDegree+D.natDegree=6 := by
    rw [z.eq,natDegree_C_mul z.hu,natDegree_mul z.hp.ne_zero z.hq.ne_zero] at hB
    exact hB
  obtain ⟨μ,r,m,hu,hl,hq,h₁,h₂⟩ := z.grantRiver h hp t (by decide : 4≤6) Dp
    hd hB hr ⟨65,59,10522,46,140,18⟩ ⟨232,226,10265,168,289,0⟩ Dp Dp
  have := z.hpos
  have hx : D.natDegree≤5 := by omega
  have hy : 1≤D.natDegree := by omega
  generalize hz : D.natDegree = q at hk hq hh hx hy
  interval_cases q
  · rw [show (liftPlane H).natDegree=5 by omega] at hq
    exact hq.base.duty71J hu hl h.size h₁ h₂
  · omega
  · omega
  · rw [show (liftPlane H).natDegree=2 by omega] at hq
    exact hq.base.duty74J hu hl h.size h₁ h₂
  · rw [show (liftPlane H).natDegree=1 by omega] at hq
    exact (hq.one rfl).duty75V hu hl h.size h₁ h₂

end
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cramer.Flux
section
open Polynomial Filter
open scoped Classical
open Tensor Koala29.Contact.Syl Finset
section
variable {K ι : Type} [Field K] {P Q A J G : (Polynomial K)[X]} {U : (Polynomial K)} {p q N h x y w m : ℕ}
    {I : Finset ι} {site value : ι → K} {μ : ι → ℕ} {a : ι → Mark}
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
section
def lin (p d b c : ℕ) : Benefit :=
  ⟨fun u s v =>
    let m := b*u+c*((s-2)*(s-1)+(v-s))
    if v=p then m else min m (c*((s-1)*s+(v-s))),
    max (b*d) (c*(p-2)*2), b, b*d+c*(p-2)*(p-1)⟩

def quad : Benefit := ⟨fun _ s v => 2*(s-2)+(v-s),2,0,4⟩
def up4 : Benefit := ⟨fun _ s v => if v=4 then s else 0,5,0,4⟩

theorem factor_info (hp : (J*G).IsPrimitive)
    (hs : IsRelPrime (J*G) (J*G).derivative) :
    J.IsPrimitive ∧ IsRelPrime J J.derivative := by
  refine ⟨fun r hr => hp r (dvd_mul_of_dvd_left hr G), ?_⟩
  intro L hl hm
  refine hs (dvd_mul_of_dvd_left hl G) ?_
  rw [Polynomial.derivative_mul]
  exact dvd_add (dvd_mul_of_dvd_left hm G) (dvd_mul_of_dvd_left hl G.derivative)

theorem factor_height {b c:ℕ} (hj : J≠0) (hg : G≠0) (hj₀ : J.natDegree=b)
    (hg₀ : G.natDegree=c) (hw : weighted (J*G) N ((b+c)*N+x)) :
    ∃ y z, y+z≤x ∧ weighted J N (b*N+y) ∧ weighted G N (c*N+z) := by
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hj)
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hg)
  rw [hj₀] at hy
  rw [hg₀] at hz
  rw [←crest_weighted_iff,crest_mul hj hg,add_mul] at hw
  exact ⟨y,z,by omega,crest_weighted_iff.mp hy.le,crest_weighted_iff.mp hz.le⟩

theorem At.sum {a b : K} {s v j f r l : ℕ}
    (hz : At (moved a b (J*G)) s v)
    (hj : At (moved a b J) j f) (hg : At (moved a b G) r l)
    (hp : J.IsPrimitive) (hq : G.IsPrimitive) :
    s=j+r ∧ v=f+l := by
  rw [map_mul] at hz
  have h := hj.ord.mul hg.ord
  refine ⟨le_antisymm ?_ ?_,?_⟩
  · by_contra! hh
    exact h.high fun i => dvd_trans (pow_dvd_pow _ (by omega)) (hz.ord.low i)
  · by_contra! hh
    exact hz.ord.high fun i => dvd_trans (pow_dvd_pow _ (by omega)) (h.low i)
  rw [hz.vert,hj.vert,hg.vert,fiber_mul,rootMultiplicity_mul (mul_ne_zero
    (moved_full a b hp) (moved_full a b hq))]
end
section
theorem Records.lin (z : Records I site value (J*G) Q U a)
    (hi : Set.InjOn site ↑I) (hp : (J*G).IsPrimitive) (hq : Q.IsPrimitive)
    (hj : J.natDegree=1) (hg : G.natDegree=p-1) (hb : Q.natDegree=q) (hl : 2≤p)
    (hx : weighted (J*G) N (p*N+x)) (ha : A.natDegree≤p+q+1) (hw : weighted A N ((p+q+1)*N+h))
    (hr : IsRelPrime (J*G) A) (hc : gates I site value μ A (C U*((J*G)*Q)))
    (hs : IsRelPrime (J*G) (J*G).derivative) (ht : ((p-1:ℕ):K)≠0)
    (b c : ℕ) :
    (∑i∈I,(Flux.lin p (p+q+1) b c).gain (μ i) (a i).s (a i).v) ≤
      (Flux.lin p (p+q+1) b c).n*N + (Flux.lin p (p+q+1) b c).h*h +
      (Flux.lin p (p+q+1) b c).x*x := by
  obtain ⟨hj₀,_⟩ := factor_info hp hs
  obtain ⟨hg₀,hg₁⟩ := factor_info (J:=G) (G:=J) (by rwa [mul_comm]) (by rwa [mul_comm])
  obtain ⟨r,l,hy,h₁,h₂⟩ := factor_height hj₀.ne_zero hg₀.ne_zero hj hg
    (N:=N) (x:=x) (by rw [show 1+(p-1)=p by omega];exact hx)
  obtain ⟨u,hu⟩ := records hj₀ (hg₀.mul hq) I site value U
  obtain ⟨v,hv⟩ := records hg₀ hq I site value U
  have h₃ := hu.line hi hj₀ hj h₁ (d:=p+q+1)
    (by rw [natDegree_mul hg₀.ne_zero hq.ne_zero,hg,hb];omega)
    ha hw (hr.of_dvd_left (dvd_mul_right J G)) (by rw [←mul_assoc J];exact hc)
  have h₄ := hv.stat hi hg₀ hg h₂ (fun _ => ht) (fun _ => hg₁)
  have h₅ : (∑i∈I,(Flux.lin p (p+q+1) b c).gain (μ i) (a i).s (a i).v) ≤
      b*(∑i∈I, μ i*(u i).s) + c*(∑i∈I,(v i).fee) := by
    rw [mul_sum,mul_sum,←sum_add_distrib]
    refine sum_le_sum (fun i hi => ?_)
    obtain ⟨hn,he⟩ := (z i hi).1.sum (hu i hi).1 (hv i hi).1 hj₀ hg₀
    have h₆ := (hu i hi).1.bounds (moved_full _ _ hj₀)
    have h₇ := (hv i hi).1.bounds (moved_full _ _ hg₀)
    rw [moved_natDegree,hj] at h₆
    rw [moved_natDegree,hg] at h₇
    by_cases h₀ : (u i).s=0
    · have hs : (a i).s=(v i).s := by omega
      have hv : (a i).v=(v i).v := by omega
      simp only [Flux.lin,if_neg (show (v i).v≠p by omega),h₀,mul_zero,zero_add,hs,hv,Mark.fee]
      exact min_le_right ..
    have hs : (a i).s-1=(v i).s := by omega
    have ht : (a i).s-2=(v i).s-1 := by omega
    have hl : (a i).v-(a i).s=(v i).v-(v i).s := by omega
    simp only [Flux.lin,show (u i).s=1 by omega,mul_one,hs,ht,hl,Mark.fee]
    split
    · exact le_rfl
    exact min_le_left ..
  refine h₅.trans ((Nat.add_le_add (Nat.mul_le_mul_left b h₃) (Nat.mul_le_mul_left c h₄)).trans ?_)
  let M := max (b*(p+q+1)) (c*(p-2)*2)
  have h₆ : b*(p+q+1)*r + c*(p-2)*2*l ≤ M*x := by
    refine le_trans (b:=M*r+M*l) (Nat.add_le_add (Nat.mul_le_mul_right r (le_max_left ..))
      (Nat.mul_le_mul_right l (le_max_right ..))) ?_
    rw [←mul_add]
    exact Nat.mul_le_mul_left _ hy
  change b*(p+q+1)*r+c*(p-2)*2*l ≤
    max (b*(p+q+1)) (c*(p-2)*2)*x at h₆
  simp only [Flux.lin,show p-1-1=p-2 by omega,mul_add,add_mul,←mul_assoc] at h₆ ⊢
  omega
end
section
private theorem fee_eq (s:ℕ) (h:s≤2) : (s-1)*s=2*(s-1) := by
  interval_cases s <;> decide

theorem Records.quad (z : Records I site value (J*G) Q U a)
    (hi : Set.InjOn site ↑I) (hp : (J*G).IsPrimitive) (hq : Q.IsPrimitive)
    (hj : J.natDegree=2) (hg : G.natDegree=2)
    (hx : weighted (J*G) N (4*N+x))
    (hs : IsRelPrime (J*G) (J*G).derivative) (ht : ((2:ℕ):K)≠0) (μ:ι→ℕ) :
    (∑i∈I,Flux.quad.gain (μ i) (a i).s (a i).v) ≤
      Flux.quad.n*N + Flux.quad.h*h + Flux.quad.x*x := by
  obtain ⟨hj₀,hj₁⟩ := factor_info hp hs
  obtain ⟨hg₀,hg₁⟩ := factor_info (J:=G) (G:=J) (by rwa [mul_comm]) (by rwa [mul_comm])
  obtain ⟨r,l,hy,h₁,h₂⟩ := factor_height hj₀.ne_zero hg₀.ne_zero hj hg hx
  obtain ⟨u,hu⟩ := records hj₀ hq I site value U
  obtain ⟨v,hv⟩ := records hg₀ hq I site value U
  have h₃ := hu.stat hi hj₀ hj h₁ (fun _ => ht) (fun _ => hj₁)
  have h₄ := hv.stat hi hg₀ hg h₂ (fun _ => ht) (fun _ => hg₁)
  refine le_trans (b:=(∑i∈I,(u i).fee) + ∑i∈I,(v i).fee) ?_ ?_
  · rw [←sum_add_distrib]
    refine sum_le_sum (fun i hi => ?_)
    obtain ⟨hn,he⟩ := (z i hi).1.sum (hu i hi).1 (hv i hi).1 hj₀ hg₀
    have h₆ := (hu i hi).1.bounds (moved_full _ _ hj₀)
    have h₇ := (hv i hi).1.bounds (moved_full _ _ hg₀)
    rw [moved_natDegree,hj] at h₆
    rw [moved_natDegree,hg] at h₇
    simp only [Flux.quad,Mark.fee,fee_eq (u i).s (by omega),fee_eq (v i).s (by omega)]
    omega
  simp only [Flux.quad,zero_mul]
  omega
end
end
section
variable {p q N h : ℕ} {ι : Type}
variable {k : Type} [Field k] [Infinite k] [CharP k 2130706433] {B : Form4 k} {T : Fin 4 → Fin 4 → k[X]} {w : ℕ}
    {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}
    {H : k[X][X]} {D A : (R k)[X]} {F : R k} {m : ℕ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
def Seamed (H : k[X][X]) (I : Finset ι) (μ : ι→ℕ) (p q N h m:ℕ) : Prop :=
  (∀ b c, Award (lin p (p+q+1) b c) I μ p q N h m) ∨
  (p=4 ∧ Award quad I μ p q N h m) ∨
  (Solid (liftPlane H) ∧ (p=4 → Award up4 I μ p q N h m))

theorem Solid.lower (hs : Solid (liftPlane H)) : Solid H := by
  intro J G he hj hg
  apply hs (liftPlane J) (liftPlane G)
  · rw [he,liftPlane,Polynomial.map_mul];rfl
  · rwa [lift_nat]
  rwa [lift_nat,lift_nat]

theorem Parts.seamed (z : Parts I site value B w H D F) (g : Plucker B T w)
    (hb : MvPolynomial.degreeOf 2 B ≤ 1 ∧ MvPolynomial.degreeOf 3 B ≤ 1)
    (hi : Set.InjOn site ↑I) (hd : (liftPlane H).natDegree=p) (he : D.natDegree=q)
    (hp₁ : 3≤p) (hp₂ : p≤4) (hc : gates I (fun i => Aster71.Plane.Cramer.incl k (site i)) (fun i => Aster71.Plane.Cramer.incl k (value i))
      μ A (polar k B))
    (ha : A.natDegree≤p+q+1) (hw : weighted A N ((p+q+1)*N+h))
    (hh : weighted (polar k B) N ((p+q+1)*N+h-N)) (hr : IsRelPrime A (polar k B))
    (ht : ∀j:ℕ, 0<j → j≤p+q → (j:Frozen k)≠0)
    (hf : 2≤p → IsRelPrime (liftPlane H) (liftPlane H).derivative)
    (hy :
      (I.filter fun i => boundPoint (liftPlane H * D) D F (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i))
        (μ i)).card ≤ m+q*w) :
    Seamed H I μ p q N h m := by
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


  by_cases hs : Solid (liftPlane H)
  · right
    right
    refine ⟨hs,?_⟩
    intro hp
    rw [hp] at hd hx hb₀ ⊢
    refine ⟨a,x,b,w,hb₀,?_⟩
    have hC : ((3+1:ℕ):k)≠0 := by
      rw [Ne,CharP.cast_eq_zero_iff k 2130706433]
      decide
    have hv := Records.center ha' z.hp (p:=3) ((lift_nat _).symm.trans hd) Dp hC
      (ht 4 Dp (by omega)) hi' hx hs.lower
    simpa only [up4,zero_mul,add_zero,Mark.crux] using hv
  unfold Solid at hs
  push Not at hs
  obtain ⟨J,G,hG,hj,hg⟩ := hs
  have hP := z.hp
  have hS := hf (by omega)
  have hQ := hP.ne_zero
  have hP' := hd
  rw [hG] at hP hQ ha' hc hS hr' hx hP'
  rw [natDegree_mul (left_ne_zero_of_mul hQ) (right_ne_zero_of_mul hQ)] at hP'
  by_cases hJ : J.natDegree=1
  · left
    intro b₁ b₂
    refine ⟨a,x,b,w,hb₀,?_⟩
    exact Records.lin ha' hi' hP z.hq hJ (by omega) he (by omega) hx ha hw hr' hc hS
      (ht (p-1) (by omega) (by omega)) b₁ b₂
  right
  left
  have hp : p=4 := by omega
  refine ⟨hp,a,x,b,w,hb₀,?_⟩
  rw [hp] at hx
  exact Records.quad ha' hi' hP z.hq (by omega) (by omega) hx hS
    (ht 2 Dp (by omega)) μ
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
theorem Parts.seamRiver (z : Parts I site value B w H D F)
    (h : Firm Γ g S T I site value A B) (hp : Plucker B W w)
    (t : Track A B E w) (he : 4≤e) (he' : e≤6)
    (hd : e+1=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hB : (polar k B).natDegree=e)
    (hn : IsRelPrime D E) (hp₁ : 3≤(liftPlane H).natDegree) (hp₂ : (liftPlane H).natDegree≤4)
    (u v : Frame) (hu : u.ready e) (hv : v.ready e) :
    ∃ (μ : ι→ℕ) (r m : ℕ), (∀i∈I,μ i≤e+2) ∧ 178305≤I.card ∧
      Seamed H I μ (liftPlane H).natDegree D.natDegree 132162 r m ∧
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
    refine z.seamed hp h.den.2 h.sites rfl rfl hp₁ hp₂
      (fun i _ => center_contact_pow (hμ i).1) (by rw [hd'];exact hA) (by rw [hd'];exact hx)
      (by rw [hd'];exact hy) (polar_prime h.reduced)
      (fun j hl hu => Tensor.small_degree hl (by omega)) (fun _ => hs') ?_
    exact hc
  · exact u.pull hu h hd ha hu' hr
      (Gulf.grant hf (by omega) hw' z.eq hA hq hl hk hU hZ.1 u.L 132162)
  exact v.pull hv h hd ha hu' hr
    (Gulf.grant hf (by omega) hw' z.eq hA hq hl hk hU hZ.2 v.L 132162)
end
section
open Polynomial Filter
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
theorem Solid.divisor {K:Type} [Field K] {P M:(Polynomial K)[X]} (h : Solid P)
    (hp : P.IsPrimitive) (hm : ¬IsRelPrime P M) : P∣M := by
  unfold IsRelPrime at hm
  push Not at hm
  obtain ⟨L,hl,hq,hn⟩ := hm
  have zero (G:(Polynomial K)[X]) (hg:G∣P) (hd:G.natDegree=0) : IsUnit G := by
    rw [eq_C_of_natDegree_eq_zero hd] at hg ⊢
    exact isUnit_C.mpr (hp _ hg)
  have hh : L.natDegree≠0 := fun hv => hn (zero L hl hv)
  obtain ⟨G,hg⟩ := hl
  have hG : G.natDegree=0 := by
    by_contra he
    rcases le_total L.natDegree G.natDegree with hl|hl
    · exact h L G hg (by omega) hl
    exact h G L (by rwa [mul_comm]) (by omega) hl
  have hu := zero G (hg.symm ▸ dvd_mul_left G L) hG
  rw [hg]
  have h₁ : G∣(1:(Polynomial K)[X]) := hu.dvd
  simpa using mul_dvd_mul hq h₁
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
private def u : Frame := ⟨669,302,11824,414,977,0⟩
private def v : Frame := ⟨790,302,11804,510,1098,0⟩
private def b : Wage := ⟨888872776723804264,0,444436388361902132,37037037037037032,0⟩
private def r (i:ℕ) := [0, 0, 74074074074074064, 222222222222222192, 666658610584124324, 1222214166139679804, 1777753609530150780, 2555531387307928452].getD i 0

private theorem test : InspectD b (lin 4 6 3 2) 4 1 r := by decide +kernel

private theorem check (i:ℕ) (hi:i≤7) :
    3970*u.right 6 i + 34230*v.right 6 i ≤
    3970*u.left 6 i + 34230*v.left 6 i + r i + 1768349154921126359996 := by
  interval_cases i <;> decide +kernel

theorem Award.fare611 (z : Award (lin 4 6 3 2) I μ 4 1 132162 h m)
    (hu : ∀i∈I,μ i≤7) (hl : 178305≤I.card) (hs : I.card≤262144)
    (h₁ : Frame.draw ⟨669,302,11824,414,977,0⟩ I μ 6 h m)
    (h₂ : Frame.draw ⟨790,302,11804,510,1098,0⟩ I μ 6 h m) : False := by
  have ht := z.dual (u:=u) (v:=v) hu h₁ h₂ (by decide : b.soundD (lin 4 6 3 2) 4 1) test check
  norm_num [Frame.start,Frame.finish,slice,cells,degrees,toll,tri,sq,price,b,Wage.top,lin,u,v] at ht
  omega
end Aster71.Plane.Cramer.Flux
end
