import ProximityPrize.SubmissionLower.QuadLoomFluxScale62W
import ProximityPrize.SubmissionLower.QuadTensorRock
import ProximityPrize.SubmissionLower.QuadTensorPlait
import ProximityPrize.SubmissionLower.QuadPadExtend
import ProximityPrize.SubmissionLower.QuadLoomFluxAmp624
import ProximityPrize.SubmissionLower.QuadLoomFluxDuty51W
import ProximityPrize.SubmissionLower.QuadLoomFluxScale51
import ProximityPrize.SubmissionLower.QuadLoomFluxWakeRefocus
import ProximityPrize.SubmissionLower.QuadLoomFluxRate
import ProximityPrize.SubmissionLower.QuadTensorTin
import ProximityPrize.SubmissionLower.QuadLoomFluxWakeWr
import ProximityPrize.SubmissionLower.QuadLoomFluxMatch
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.Cramer.Flux
section
open Polynomial Filter
open scoped Classical
section
open Tensor Finset Koala29.Contact.Syl
variable {K k ι : Type} [Field K] [Field k] {P : (Polynomial K)[X]} {g : (Polynomial K)} {a b : K} {n : ℕ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
theorem through_pow (h : Koala29.Contact.Syl.ordinary (moved a b P) n) (hg : g.eval a=b) :
    («X»-C a)^n ∣ P.eval g := by
  have hv : «X» ∣ taylor a g-C b := by rw [X_dvd_iff,coeff_sub,taylor_coeff_zero,hg,coeff_C_zero,sub_self]
  rw [←xd_taylor,←center_eval _ _ b,eval_eq_sum]
  refine Finset.dvd_sum fun j _ => ?_
  have hx := mul_dvd_mul (h j) (pow_dvd_pow_of_dvd hv j)
  rw [←pow_add] at hx
  exact (pow_dvd_pow _ (by omega)).trans hx

variable {I : Finset ι} {Γ : Finset k} {site value : ι → k} {μ : ι → ℕ}
    {«Z» : (R k)[X]} {G : k → k[X]} {m N H j : ℕ}

theorem hits_more (hi : Set.InjOn site ↑I)
    (hg : Set.InjOn G ↑Γ) (hd : ∀z∈Γ, (G z).natDegree≤N)
    (ha : ∀z∈Γ, m≤(I.filter (fun i => (G z).eval (site i)=value i)).card)
    (hZ : «Z»≠0) (hw : weighted «Z» N H)
    (ht : ∀i∈I, Koala29.Contact.Syl.ordinary (moved (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i)) «Z») (μ i)) :
    ∃ Δ⊆Γ, Γ.card ≤ Δ.card + «Z».natDegree ∧
      ∀z∈Δ, n*m-j*H ≤ ∑i∈I.filter (fun i => (G z).eval (site i)=value i), (n-j*μ i) := by
  let «Y» : k → R k := fun z => (G z).map (Aster71.Plane.Cramer.incl k)
  let f := fun z => «Z».eval («Y» z)≠0
  let Δ := Γ.filter f
  have hi' : Set.InjOn (fun i => Aster71.Plane.Cramer.incl k (site i)) ↑I :=
    fun _ hx _ hy hxy => hi hx hy ((Aster71.Plane.Cramer.incl k).injective hxy)
  refine ⟨Δ,filter_subset ..,?_,?_⟩
  · have hi'' : Set.InjOn «Y» ↑(Γ.filter fun z => ¬f z) := by
      intro z hz y hy he
      exact hg (mem_filter.mp hz).1 (mem_filter.mp hy).1
        (Polynomial.map_injective _ (Aster71.Plane.Cramer.incl k).injective he)
    have hb : (Γ.filter fun z => ¬f z).card ≤ «Z».natDegree := by
      rw [← card_image_of_injOn hi'']
      apply card_le_degree_of_subset_roots
      intro q hq
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hq
      exact (mem_roots hZ).mpr (not_ne_iff.mp (mem_filter.mp hz).2)
    have hs := card_filter_add_card_filter_not (s:=Γ) f
    unfold Δ
    omega
  intro z hz
  obtain ⟨hz',hn⟩ := mem_filter.mp hz
  let J := I.filter (fun i => (G z).eval (site i)=value i)
  have hd' : («Y» z).natDegree≤N := natDegree_map_le.trans (hd z hz')
  have ht' : ∑i∈J,μ i ≤ H := by
    refine (charge_length hn (hi'.mono (by exact_mod_cast filter_subset _ _)) ?_).trans
      (center_bound hw hd')
    intro i hI
    obtain ⟨he,hb⟩ := mem_filter.mp hI
    refine through_pow (ht i he) ?_
    change ((G z).map (Aster71.Plane.Cramer.incl k)).eval (Aster71.Plane.Cramer.incl k (site i))=Aster71.Plane.Cramer.incl k (value i)
    rw [eval_map_apply,hb]
  have hn' : n*m ≤ ∑_i∈J,n := by
    rw [sum_const,smul_eq_mul,mul_comm]
    exact Nat.mul_le_mul_right _ (ha z hz')
  have hu := Nat.mul_le_mul_left j ht'
  rw [mul_sum] at hu
  have hv := sum_le_sum (s:=J) (fun i _ => show n≤n-j*μ i+j*μ i by omega)
  rw [sum_add_distrib] at hv
  change n*m-j*H ≤ ∑i∈J, (n-j*μ i)
  omega
end
section
open Tensor Koala29.Contact.Syl
variable {k : Type} [Field k] {A B E : (R k)[X]} {w N h : ℕ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
theorem Orbit.weight (o : Orbit A B E w) (ha : weighted A N h) :
    weighted E N (h+w) := by
  intro i hi
  have hh := congrArg (fun p : (L k)[X] => p.coeff i) o.num
  simp only [coeff_C_mul,coeff_map,coeff_add] at hh
  let f : (R k)[X] := C (A.coeff i) + «X» * C (E.coeff i)
  have hf : up (R k) f = o.act (A.coeff i) * o.u := by
    rw [mul_comm,hh]
    simp [f,stay,mul_comm]
  have hv : Slow w (A.coeff i).natDegree (up (R k) f) := by
    rw [hf]
    exact (Slow.apply o.speed o.vel _).mul_zero o.rate
  have h₁ := hv.back 1
  simp [f] at h₁
  have hn : A.coeff i ≠ 0 := by
    intro hx
    rw [hx,map_zero,map_zero,mul_zero,zero_add] at hh
    have hw : up (R k) «X» ≠ 0 := (map_ne_zero_iff _ (up_injective _)).mpr X_ne_zero
    exact hi ((map_eq_zero_iff (stay (R k)) ((up_injective _).comp C_injective)).mp
      ((mul_eq_zero.mp hh.symm).resolve_left hw))
  have h₂ := ha i hn
  omega

end
section
open Finset Tensor Koala29.Contact.Syl
open MvPolynomial (degreeOf)
variable {k ι : Type} [Field k] [Infinite k] [CharP k 2130706433]
    {A B : Form4 k} {H : k[X][X]} {D E «Z» : (R k)[X]} {F : R k}
    {I : Finset ι} {site value : ι → k} {μ : ι → ℕ} {a : ι → Mark} {p N x y w h : ℕ}
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
structure AngleData (I : Finset ι) (site value : ι→k) (μ : ι→ℕ)
    (a : ι→Mark) (p N x y w h : ℕ) («Z» : (R k)[X]) : Prop where
  good : ∀i∈I,(a i).good p 1 (μ i)
  space : x+y+(∑i∈I,(a i).t) ≤ N+h
  one : w+(∑i∈I,(a i).r) ≤ N+2*y
  center : (∑i∈I,(a i).crux p) ≤ p*N+(p+1)*x
  order : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i)) «Z») (μ i-(a i).s)
  budget : x+crest N «Z» ≤ 3*N+h+w
  low : «Z».natDegree ≤ 3
  ne : «Z»≠0

theorem Parts.angle_data (z : Parts I site value B w H D F) (t : Track A B E w)
    (ha : degreeOf 2 A≤1 ∧ degreeOf 3 A≤1) (hb : degreeOf 2 B≤1 ∧ degreeOf 3 B≤1)
    (hA : (polar k A).natDegree≤p+3)
    (hh : H.natDegree=p) (hp : 2≤p) (hp' : p≤132162) (ht : Solid H) (hq : D.natDegree=1)
    (hE : E≠0) (he : liftPlane H∣E)
    (hwt : weighted (polar k A) N ((p+3)*N+h))
    (hwb : weighted (polar k B) N ((p+3)*N+h-N))
    (hi : Set.InjOn site ↑I)
    (hc : ∀i∈I,MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B)) :
    ∃ a x y «Z», AngleData I site value μ a p N x y w h «Z» ∧
      Records I (fun i => Aster71.Plane.Cramer.incl k (site i)) (fun i => Aster71.Plane.Cramer.incl k (value i)) (liftPlane H) D F a ∧
      weighted (liftPlane H) N (p*N+x) ∧ E=liftPlane H*«Z» := by
  obtain ⟨o⟩ := t.orbit ha hb
  obtain ⟨«Z»,hZ⟩ := he
  have hn : «Z»≠0 := right_ne_zero_of_mul (show liftPlane H*«Z»≠0 by rwa [←hZ])
  have hk : (liftPlane H).natDegree=p := (lift_nat _).trans hh
  have hl : «Z».natDegree≤3 := by
    have hd := o.dash hA
    rw [hZ,natDegree_mul z.hp.ne_zero hn,hk] at hd
    omega
  have h₀ := o.weight hwt
  rw [←crest_weighted_iff,hZ,crest_mul z.hp.ne_zero hn] at h₀
  have hi' : Set.InjOn (fun i => Aster71.Plane.Cramer.incl k (site i)) ↑I :=
    fun _ hx _ hy hxy => hi hx hy ((Aster71.Plane.Cramer.incl k).injective hxy)
  rw [z.eq,show p+3=p+1+2 by omega] at hwb
  obtain ⟨x₀,y,hx₀,_,hy,hs⟩ :=
    divide_weight z.hp.ne_zero z.hq.ne_zero z.hu hk hq hwb
  obtain ⟨x,hxx⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) z.hp.ne_zero)
  rw [hk] at hxx
  have hx := crest_weighted_iff.mp hxx.le
  rw [←crest_weighted_iff] at hx₀
  have hc' : gates I (fun i => Aster71.Plane.Cramer.incl k (site i)) (fun i => Aster71.Plane.Cramer.incl k (value i)) μ
      (polar k A) (polar k B) := fun i hi => center_contact_pow (hc i hi)
  obtain ⟨a,ha'⟩ := records z.hp z.hq I (fun i => Aster71.Plane.Cramer.incl k (site i))
    (fun i => Aster71.Plane.Cramer.incl k (value i)) F
  have ho : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i)) «Z») (μ i-(a i).s) := by
    intro i hI
    refine exact_cut (ha' i hI).1.ord ?_
    rw [←map_mul,←hZ]
    by_cases hz : μ i=0
    · rw [hz];exact ordinary_zero _
    apply o.radial
    simpa [show μ i-1+2=μ i+1 by omega] using (hc' i hI).2.2 (by omega)
  rw [z.eq] at hc'
  have h₁ := (ha'.inspect z.hp z.hq hk hq z.hu (by omega) hc').1
  have h₃ : (∑i∈I,(a i).t) ≤ F.natDegree := by
    refine charge_length z.hu hi' (fun i hI => ?_)
    rw [(ha' i hI).2.2]
    exact pow_rootMultiplicity_dvd F _
  let g := F.natDegree-(∑i∈I,(a i).t)
  have hg : (∑i∈I,(a i).t)+g=F.natDegree := Nat.add_sub_of_le h₃
  refine ⟨a,x,y+g,«Z»,⟨h₁,by omega,?_,?_,ho,?_,hl,hn⟩,ha',?_,hZ⟩
  · have hD := z.d2
    rw [hq] at hD
    have hq' := hD (fun i => (a i).r) N _ hy (fun i hI => by
      obtain ⟨_,u,_⟩ := ha' i hI
      have hv := u.bounds (moved_full _ _ z.hq)
      rw [moved_natDegree,hq] at hv
      refine Stamp.basic hv.1 hv.2.1 u.ord.low u.vertical ?_
      have hr := (h₁ i hI).dyn.1.trans (h₁ i hI).dyn.2.1
      rcases Nat.eq_zero_or_pos (a i).r with hh|hh
      · simp [hh]
      simp [show (a i).r=1 by omega])
    have hE' : ∑i∈I,F.rootMultiplicity (Aster71.Plane.Cramer.incl k (site i)) = ∑i∈I,(a i).t :=
      sum_congr rfl fun i h => (ha' i h).2.2.symm
    rw [sum_add_distrib,←mul_sum,hE'] at hq'
    norm_num at hq'
    omega
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p≠0)
    have hC : ((m+1:ℕ):k)≠0 := by
      rw [Ne,CharP.cast_eq_zero_iff k 2130706433]
      intro hf
      have := Nat.le_of_dvd (by omega) hf
      omega
    exact ha'.center z.hp hh (by omega) hC (small_degree (by omega) hp') hi' hx ht
  · rw [add_mul] at h₀
    omega
  exact hx
end
section
open Tensor Koala29.Contact.Syl Finset
variable {p q N h : ℕ} {ι : Type}
variable {k : Type} [Field k] [Infinite k] [CharP k 2130706433] {B : Form4 k} {T : Fin 4 → Fin 4 → k[X]} {w : ℕ}
    {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}
    {H : k[X][X]} {D A : (R k)[X]} {F : R k} {m : ℕ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
theorem Parts.twice (z : Parts I site value B w H D F) (g : Plucker B T w)
    (hb : MvPolynomial.degreeOf 2 B ≤ 1 ∧ MvPolynomial.degreeOf 3 B ≤ 1)
    (hi : Set.InjOn site ↑I) (hd : (liftPlane H).natDegree=p) (he : D.natDegree=q)
    (hp' : p=3) (hq' : q=2) {E : (R k)[X]} (hE:E≠0) (hev : liftPlane H ^ 2 ∣ E)
    (he₁ : E.natDegree≤6) (hE₁ : weighted E N (6*N+h+w))
    (ho : ∀i∈I, Koala29.Contact.Syl.ordinary (moved (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i)) E) (μ i))
   (hc : gates I (fun i => Aster71.Plane.Cramer.incl k (site i)) (fun i => Aster71.Plane.Cramer.incl k (value i))
      μ A (polar k B))
    (ha : A.natDegree≤p+q+1) (hw : weighted A N ((p+q+1)*N+h))
    (hh : weighted (polar k B) N ((p+q+1)*N+h-N)) (hr : IsRelPrime A (polar k B))
    (ht : ∀j:ℕ, 0<j → j≤p+q → (j:Frozen k)≠0)
    (hf : 2≤p → IsRelPrime (liftPlane H) (liftPlane H).derivative)
    (hy :
      (I.filter fun i => boundPoint (liftPlane H * D) D F (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i))
        (μ i)).card ≤ m+q*w) :
    let T := Amplified Flux.twice I μ p q N h m
    T := by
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


  refine ⟨a,x,b,w,hb₀,?_⟩
  obtain ⟨«Z»,hZ⟩ := hev
  have hz : «Z»≠0 := right_ne_zero_of_mul (show liftPlane H^2*«Z»≠0 by rwa [←hZ])
  rw [hZ,pow_two,natDegree_mul (mul_ne_zero z.hp.ne_zero z.hp.ne_zero) hz,
    natDegree_mul z.hp.ne_zero z.hp.ne_zero,hd] at he₁
  have h₃ := eq_C_of_natDegree_eq_zero (show «Z».natDegree=0 by omega)
  let R := «Z».coeff 0
  change «Z»=C R at h₃
  have hn : R≠0 := fun hh => hz (by rw [h₃,hh,map_zero])
  have hu : R.natDegree ≤ h+w := by
    have hv := crest_floor (N:=N) z.hp.ne_zero
    rw [hd] at hv
    rw [←crest_weighted_iff,hZ,pow_two,h₃,
      crest_mul (mul_ne_zero z.hp.ne_zero z.hp.ne_zero) (C_ne_zero.mpr hn),
      crest_mul z.hp.ne_zero z.hp.ne_zero] at hE₁
    have hx := crest_scalar N hn
    rw [hp'] at hv
    omega
  simp only [Flux.twice,one_mul,zero_mul,zero_add,add_zero]
  refine le_trans (charge_length hn hi' ?_) hu
  intro i hi
  have hb := exact_cut ((ha' i hi).1.ord.pow 2)
    (u:=μ i) (L:=moved (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i)) (C R))
    (by dsimp only;rw [←map_pow,←map_mul,←h₃,←hZ];exact ho i hi)
  rw [moved_cast] at hb
  rw [←xd_taylor]
  simpa [mul_comm] using hb 0
end
end
section
set_option backward.isDefEq.respectTransparency true
open Polynomial Finset Sieve Koala29.Contact.Syl Tensor
open MvPolynomial (degreeOf)
open QuadTaylor.Singular.Fine.Arrow (Firm)
open scoped Classical
variable {k ι : Type} [Field k] [CharP k 2130706433] [Infinite k]
    {Γ : Finset k} {g : k → k[X]} {S T : k → k} {I : Finset ι} {site value : ι → k}
    {A B : Form4 k} {e w r m p q : ℕ} {W : Fin 4 → Fin 4 → k[X]}
    {H : k[X][X]} {D E : (R k)[X]} {F : R k} {μ : ι → ℕ}
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000
theorem Parts.twiceRiver (z : Parts I site value B w H D F)
    (h : Firm Γ g S T I site value A B) (hp : Plucker B W w)
    (t : Track A B E w) (he : 4≤e) (he' : e≤6)
    (hd : e+1=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hB : (polar k B).natDegree=e)
    (hn : IsRelPrime D E) (hp' : (liftPlane H).natDegree=3) (hq' : D.natDegree=2)
    (hE : E ≠ 0) (hsq : liftPlane H ^ 2 ∣ E)
    (u v : Frame) (hu : u.ready e) (hv : v.ready e) :
    ∃ (μ : ι→ℕ) (r m : ℕ), (∀i∈I,μ i≤e+2) ∧ 178305≤I.card ∧
      Amplified Flux.twice I μ (liftPlane H).natDegree D.natDegree 132162 r m ∧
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
    obtain ⟨o⟩ := t.orbit h.num.2 h.den.2
    have he₀ : e=5 := by omega
    have ho : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i)) E) (μ i) := by
      intro i hI
      by_cases hz : μ i=0
      · rw [hz]
        exact ordinary_zero _
      apply o.radial
      simpa [show μ i-1+2=μ i+1 by omega] using (center_contact_pow (hμ i).1).2.2 (by omega)
    refine z.twice hp h.den.2 h.sites rfl rfl hp' hq' hE hsq
      (o.dash (by rw [he₀] at hA;exact hA)) (o.weight (by rw [he₀] at hx;exact hx)) ho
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
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cramer.Tensor.Segre
set_option backward.isDefEq.respectTransparency true
open Polynomial Finset QuadTaylor.Euler.Simple Cubic.Grid.Arc Polynomial.Bivariate
open MvPolynomial (pderiv)
open Aster71.Plane.Cubic.Grid.Generic
open scoped Classical
section
open QuadTaylor.Singular.Fine.Arrow.Cross Cramer.Flux
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000
namespace Frame
variable {k:Type} [Field k] {A B:Four k}
local notation "J" => (Frozen k)[X]
local notation "K" => RatFunc (Frozen k)
local notation "ι" => algebraMap J K
variable {W:Fin 4→Fin 4→k[X]} {w:ℕ}

open Pole
theorem reject [CharP k 2130706433] [Infinite k] {p:k[X][X]}
    (ha:Aster71.Plane.QuadTaylor.Euler.Simple.narrow A) (hb:Aster71.Plane.QuadTaylor.Euler.Simple.narrow B) (ht:Coal.Seal A B) (ho:Operates A B W)
    (hp:Plucker B W w) (hD:QuadTaylor.Singular.Fine.Arrow.Cross.plate B≠0)
    (hv:(liftPlane p).IsPrimitive) (hd:3≤(liftPlane p).natDegree)
    (hu:(liftPlane p).natDegree≤4) (hr:Solid (liftPlane p))
    (hA:IsRelPrime (polar k A) (polar k B)) {h:J[X]} (hB:polar k B=liftPlane p*h)
    (hh:h.natDegree=2) (he:liftPlane p∣energy A W) (hs:¬(liftPlane p)^2∣energy A W) :
    False := by
  obtain ⟨s,t,h₀,h₁⟩ := ho.fixed hp hD
  have hq:=generic_delta W s t h₀ h₁
  have hr' := solid_irr hv hd hr
  have hn : ¬liftPlane p∣polar k A :=
    fun hu=>hr'.not_isUnit (hA hu (by rw [hB];exact dvd_mul_right ..))
  exact hq.stop ha hb ht (settle ha hb ht ho hp hq hv hd hu hr' hn hB hh he hs)
end Frame
end
section
set_option maxHeartbeats 350000
set_option maxRecDepth 28000
namespace Frame
variable {k:Type} [Field k] {A B:Four k}
local notation "J" => (Frozen k)[X]
local notation "K" => RatFunc (Frozen k)
local notation "ι" => algebraMap J K
local notation "Dc" => wheel (1:J[X]) 0


open Pole Cramer.Flux CubicFee
variable {q:Frame (Frozen k)[X]} {p:k[X][X]} {h z:(Frozen k)[X][X]}

def Duct (k:Type) [Field k] (p h:(Frozen k)[X][X]) : Prop :=
   ∀ σ:Frozen k →+* Frozen k, (∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) →
     Independent (p*h) ((p*h).map (mapRingHom σ)) →
     p∣wr h (h.map (mapRingHom σ)) ∧ wr h (h.map (mapRingHom σ))≠0

theorem send_wr (h z:J[X]) :
    send k (wr h z)=send k h*(send k z).derivative-send k z*(send k h).derivative := by
  simp [wr,send,derivative_map]

theorem Mobile.duct [CharP k 2130706433] [NeZero (2:(Polynomial K))] [NeZero (3:(Polynomial K))]
    {a m c:J[X]} (hq:Mobile q) (hA:Aster71.Plane.QuadTaylor.Euler.Simple.narrow A) (hB:Aster71.Plane.QuadTaylor.Euler.Simple.narrow B) (hSeal:Coal.Seal A B)
    (h₁:q.push A=face a m (fixedPlane k p*c))
    (h₂:q.push B=face (fixedPlane k p*h) (fixedPlane k p*z) 0)
    (hpair:Pairing (flat B)) (hh:h.natDegree=3) (hz:z.natDegree≤3)
    (hp:(fixedPlane k p).IsPrimitive) (hr:Irreducible (fixedPlane k p))
    (h₃:3≤(fixedPlane k p).natDegree) (h₄:(fixedPlane k p).natDegree≤4)
    (ha:¬fixedPlane k p∣a) (hc:¬fixedPlane k p∣c) (hV:¬Hidden q A B) :
    Duct k (fixedPlane k p) h := by
  obtain ⟨hn,hw⟩:=hq.cube_core hA hB hSeal h₁ h₂ hpair hh hz hp hr h₃ h₄ ha hc hV
  rw [←send_wr] at hn hw
  have hw':fixedPlane k p∣wr h z:=hp.dvd_of_fraction_map_dvd_fraction_map («K»:=K) hw
  have hn':wr h z≠0:=by intro e;rw [e,map_zero] at hn;contradiction
  exact hq.gauge hp h₂ hw' hn'

end Frame
end
end Aster71.Plane.Cramer.Tensor.Segre
end
noncomputable section
namespace Aster71.Plane.Cramer.Flux
set_option backward.isDefEq.respectTransparency true
open Polynomial Filter Finset Tensor Koala29.Contact.Syl
open scoped Classical
set_option maxHeartbeats 520000
set_option maxRecDepth 18000
namespace CubicFee
variable {K:Type} [Field K] {p h z r:(Polynomial K)[X]}


open Tensor.Segre.Frame
variable {k:Type} [Field k] [Infinite k] {B:Form4 k} {T:Fin 4→Fin 4→k[X]} {w:ℕ}
    {ι:Type} {I:Finset ι} {site value:ι→k} {H:k[X][X]} {D:(R k)[X]} {F:R k}

theorem award (h:Plucker B T w)
    (hb:MvPolynomial.degreeOf 2 B≤1 ∧ MvPolynomial.degreeOf 3 B≤1)
    (hi:Set.InjOn site ↑I)
    (hp:(liftPlane H).IsPrimitive) (hq:D.IsPrimitive) (hu:F≠0)
    (he:polar k B=liftPlane H*(C F*D))
    (hd:(liftPlane H).natDegree=3) (hd':D.natDegree=3)
    (hm:Prime (liftPlane H)) (hv:¬liftPlane H∣D) (ht:Duct k (liftPlane H) (C F*D)) :
    Extra I (fun i=>Aster71.Plane.Cramer.incl k (site i)) (fun i=>Aster71.Plane.Cramer.incl k (value i)) (liftPlane H) D F w := by
  obtain ⟨W,σ,hσ,hw,hd₁,hI,h₁,h₂⟩:=h.pair (I.image site) hb
  rw [he] at h₂
  obtain ⟨h₃,h₄⟩:=ht σ hσ h₂
  rw [he,Polynomial.map_mul,lift_fixed _ hσ] at h₁
  have hi' : Set.InjOn (fun i => Aster71.Plane.Cramer.incl k (site i)) ↑I :=
    fun _ hx _ hy hxy => hi hx hy ((Aster71.Plane.Cramer.incl k).injective hxy)
  exact pay σ (fun i _=>⟨hσ (site i),hσ (value i)⟩) hi' hp hd hm hq hd' hu hv h₃ h₄ hd₁
    (fun i h=>hI _ (mem_image_of_mem _ h)) (h₁.strip hp hw)

end CubicFee
end Aster71.Plane.Cramer.Flux
end
noncomputable section
namespace Aster71.Plane.Cramer.Tensor.Segre
set_option backward.isDefEq.respectTransparency true
open Polynomial Finset QuadTaylor.Euler.Simple Cubic.Grid.Arc Polynomial.Bivariate
open MvPolynomial (pderiv)
open Aster71.Plane.Cubic.Grid.Generic
open scoped Classical
section
open QuadTaylor.Singular.Fine.Arrow.Cross Cramer.Flux
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000
namespace Frame
variable {k:Type} [Field k] {A B:Four k}
local notation "J" => (Frozen k)[X]
local notation "K" => RatFunc (Frozen k)
local notation "ι" => algebraMap J K
variable {W:Fin 4→Fin 4→k[X]} {w:ℕ}

open Pole
variable {p:k[X][X]}
theorem freeze_cube [CharP k 2130706433]
    (ha:Aster71.Plane.QuadTaylor.Euler.Simple.narrow A) (hb:Aster71.Plane.QuadTaylor.Euler.Simple.narrow B) (ht:Coal.Seal A B) (ho:Operates A B W)
    (hp:Plucker B W w) (hq:Mobile (arms W))
    (hv:(fixedPlane k p).IsPrimitive) (hd:3≤(fixedPlane k p).natDegree)
    (hu:(fixedPlane k p).natDegree≤4) (hr:Irreducible (fixedPlane k p))
    (hA:¬fixedPlane k p∣polar k A) {h:J[X]} (hB:polar k B=fixedPlane k p*h)
    (hh:h.natDegree=3) (he:fixedPlane k p∣energy A W) (hs:¬(fixedPlane k p)^2∣energy A W) :
    Duct k (fixedPlane k p) h := by
  let φ:k→+*(Polynomial K) := C.comp ((RatFunc.C:Frozen k→+*K).comp (Aster71.Plane.Cramer.incl k))
  have h2 : (2:k)≠0 := by
    simpa using (CharP.cast_eq_zero_iff k 2130706433 2).not.mpr Dp
  have h3 : (3:k)≠0 := by
    simpa using (CharP.cast_eq_zero_iff k 2130706433 3).not.mpr Dp
  haveI : NeZero (2:(Polynomial K)) := ⟨fun he=>h2 (φ.injective (by rw [map_ofNat,map_zero,he]))⟩
  haveI : NeZero (3:(Polynomial K)) := ⟨fun he=>h3 (φ.injective (by rw [map_ofNat,map_zero,he]))⟩
  have h₃ : (arms W).s=C (atS k) := rfl
  have h₄ : (arms W).t=C (atT k) := rfl
  obtain ⟨ha',hb',he'⟩ := arms_lines ho
  obtain ⟨⟨z,hz⟩,h₁⟩ := push_factor hb h₃ h₄ (by rw [hB];exact dvd_mul_right ..)
  obtain ⟨c,hc⟩ := he
  have hz' : z.natDegree≤3 := by
    by_cases h₀:z=0
    · simp [h₀]
    rw [hz,hB,natDegree_mul hv.ne_zero h₀,natDegree_mul hv.ne_zero
      (ne_zero_of_natDegree_gt (by omega : 0<h.natDegree))] at h₁
    omega
  have hf : ¬fixedPlane k p∣c := by
    rintro ⟨r,hr⟩
    exact hs ⟨r,by rw [hc,hr,pow_two,mul_assoc]⟩
  exact hq.duct ha hb ht
    (arms_face _ _ (push_base ha h₃ h₄) rfl ((arms_energy W A).trans hc) ha')
    (arms_face _ _ ((push_base hb h₃ h₄).trans hB) hz ((arms_energy W B).trans he') hb')
    (panel_pair hp) hh hz' hv hr hd hu hA hf (hq.stop ha hb ht)

theorem lock_cube [CharP k 2130706433] [Infinite k] {p:k[X][X]}
    (ha:Aster71.Plane.QuadTaylor.Euler.Simple.narrow A) (hb:Aster71.Plane.QuadTaylor.Euler.Simple.narrow B) (ht:Coal.Seal A B) (ho:Operates A B W)
    (hp:Plucker B W w) (hD:QuadTaylor.Singular.Fine.Arrow.Cross.plate B≠0)
    (hv:(liftPlane p).IsPrimitive) (hd:3≤(liftPlane p).natDegree)
    (hu:(liftPlane p).natDegree≤4) (hr:Solid (liftPlane p))
    (hA:IsRelPrime (polar k A) (polar k B)) {h:J[X]} (hB:polar k B=liftPlane p*h)
    (hh:h.natDegree=3) (he:liftPlane p∣energy A W) (hs:¬(liftPlane p)^2∣energy A W) :
    Duct k (liftPlane p) h := by
  obtain ⟨s,t,h₀,h₁⟩ := ho.fixed hp hD
  have hq:=generic_delta W s t h₀ h₁
  have hr' := solid_irr hv hd hr
  have hn : ¬liftPlane p∣polar k A :=
    fun hu=>hr'.not_isUnit (hA hu (by rw [hB];exact dvd_mul_right ..))
  exact freeze_cube ha hb ht ho hp hq hv hd hu hr' hn hB hh he hs
end Frame
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000
namespace Frame
variable {k:Type} [Field k] {A B:Four k}
local notation "J" => (Frozen k)[X]
local notation "K" => RatFunc (Frozen k)
local notation "ι" => algebraMap J K
local notation "Dc" => wheel (1:J[X]) 0

open Pole Wake
variable {q:Frame (Frozen k)[X]} {a m e h z:(Frozen k)[X][X]}

open QuadTaylor.Singular.Fine.Arrow.Cross Cramer.Flux
variable {W:Fin 4→Fin 4→k[X]} {w:ℕ}

structure Scene (A B:Four k) (W:Fin 4→Fin 4→k[X]) : Prop where
  hb : Aster71.Plane.QuadTaylor.Euler.Simple.narrow B
  top : (polar k B).natDegree=5
  size : ((arms W).push B 1).natDegree≤5
  pair : Deep (polar k B) ((arms W).push B 1) (polar k A) ((arms W).push A 1)
  faceB : (arms W).push B=face (polar k B) ((arms W).push B 1) 0
  rowZero : (arms W).push B 1+(arms W).push B 2=0
  rowLast : (arms W).push B 3=0
  moving : Mobile (arms W)
  alive : Alive (k:=k) (arms W)
  deriv : (arms W).push (pderiv 0 B) 3=0
  rule : Report (arms W) (polar k B) ((arms W).push B 1)
    (polar k A) ((arms W).push A 1) (energy A W)

theorem scene [CharP k 2130706433] [Infinite k]
    (ha:Aster71.Plane.QuadTaylor.Euler.Simple.narrow A) (hb:Aster71.Plane.QuadTaylor.Euler.Simple.narrow B) (ht:Coal.Seal A B) (ho:Operates A B W)
    (hp:Plucker B W w) (hD:QuadTaylor.Singular.Fine.Arrow.Cross.plate B≠0) (hE:energy A W≠0)
    (hh:(polar k B).natDegree=5) :
    Scene A B W := by
  let φ:k→+*(Polynomial K) := C.comp ((RatFunc.C:Frozen k→+*K).comp (Aster71.Plane.Cramer.incl k))
  have h2 : (2:k)≠0 := by
    simpa using (CharP.cast_eq_zero_iff k 2130706433 2).not.mpr Dp
  have h3 : (3:k)≠0 := by
    simpa using (CharP.cast_eq_zero_iff k 2130706433 3).not.mpr Dp
  haveI : NeZero (2:(Polynomial K)) := ⟨fun he=>h2 (φ.injective (by rw [map_ofNat,map_zero,he]))⟩
  haveI : NeZero (3:(Polynomial K)) := ⟨fun he=>h3 (φ.injective (by rw [map_ofNat,map_zero,he]))⟩
  obtain ⟨s,t,h₀,h₁⟩ := ho.fixed hp hD
  have hq:=generic_delta W s t h₀ h₁
  have h₃ : (arms W).s=C (atS k) := rfl
  have h₄ : (arms W).t=C (atT k) := rfl
  obtain ⟨ha',hb',he'⟩ := arms_lines ho
  have hB:=arms_face _ _ (push_base hb h₃ h₄) rfl ((arms_energy W B).trans he') hb'
  have hd:((arms W).push B 1).natDegree≤5:=by
    have hf:fixedPlane k 1∣polar k B := by simp [fixedPlane]
    exact (push_factor hb h₃ h₄ hf).2.trans hh.le
  obtain ⟨hv,hr,hs⟩:=hq.enter ha hb ht
    (arms_face _ _ (push_base ha h₃ h₄) rfl (arms_energy W A) ha')
    hB (panel_pair hp) hh hd hE (hq.stop ha hb ht)
  exact ⟨hb,hh,hd,Deep.shift ha hb h₃ h₄,hB,(arms_energy W B).trans he',hb',hq,hv,hr,hs⟩

end Frame
end
end Aster71.Plane.Cramer.Tensor.Segre
end
noncomputable section
namespace Aster71.Plane.Cramer.Flux
set_option backward.isDefEq.respectTransparency true
section
open Polynomial Finset Tensor Koala29.Contact.Syl Tensor.Segre.Wake
open scoped Classical
variable {K:Type} [Field K] {R:Type} [CommRing R]
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000
namespace Turning

variable {P Q:(Polynomial K)[X]} {e i j u t w n:ℕ}

variable {x y:K} {U:(Polynomial K)} {s:ℕ}

theorem primitive_zero (hp:P.IsPrimitive) (hd:P.natDegree=0) :
    ∃ d:(Polynomial K),IsUnit d ∧ P=C d := by
  have he:=eq_C_of_natDegree_eq_zero hd
  exact ⟨_,hp _ (dvd_of_eq he.symm),he⟩

theorem normalize (hp:P.IsPrimitive) (hd:P.natDegree=0) (hu:U≠0)
    (Q:(Polynomial K)[X]) :
    ∃ V:(Polynomial K),V≠0 ∧ C U*(P*Q)=C V*Q ∧ ∀x,V.rootMultiplicity x=U.rootMultiplicity x := by
  obtain ⟨d,hu',hd'⟩:=primitive_zero hp hd
  have hn:=hu'.ne_zero
  refine ⟨U*d,mul_ne_zero hu hn,by rw [hd',map_mul,mul_assoc],?_⟩
  intro x
  have hv:d.rootMultiplicity x=0:=by
    by_contra ht
    have hh:=le_rootMultiplicity_iff hn |>.mp (show 1≤d.rootMultiplicity x by omega)
    rw [pow_one] at hh
    have he:eval x d=0:=dvd_iff_isRoot.mp hh
    exact (hu'.map (evalRingHom x)).ne_zero he
  rw [rootMultiplicity_mul (mul_ne_zero hu hn),hv,add_zero]

theorem blade_free (σ:K→+*K) (hq:Q.IsPrimitive) (hd:Q.natDegree=5)
    (hr:resultant (C U*Q) ((C U*Q).map (mapRingHom σ)) 5 5≠0) :
    IsRelPrime Q (Q.map (mapRingHom σ)) := by
  have hn:(C U*Q).natDegree≤5:=(natDegree_C_mul_le ..).trans hd.le
  obtain ⟨a,b,_,_,ha⟩:=exists_mul_add_mul_eq_C_resultant (C U*Q)
    ((C U*Q).map (mapRingHom σ)) hn (natDegree_map_le.trans hn) (Or.inl Dp)
  intro M h₁ h₂
  apply prim_relConst hq hr h₁
  rw [←ha,Polynomial.map_mul]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h₁ _) _)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h₂ _) _)

theorem first_crown (h:At P s n) (hf:fiber P≠0) : crown P n≠0 := by
  intro hd
  have hv : vertical_order P (n+1) := by
    intro j hj
    by_cases h' : j=n
    · exact h'.symm ▸ X_dvd_iff.mpr hd
    exact h.vertical j (by omega)
  have hn : n+1≤ (fiber P).rootMultiplicity 0 := by
    rw [le_rootMultiplicity_iff hf,map_zero,sub_zero]
    exact vertical_equiv.mp hv
  have := h.vert
  omega

theorem first_scalar (hp:At (moved x y P) s n) (hf:P.IsPrimitive)
    (hu:U≠0) (hU:U.rootMultiplicity x=0) :
    crown (moved x y (C U*P)) n≠0 := by
  have h0:U.eval x≠0:=by
    intro he
    have h':1≤U.rootMultiplicity x:=(le_rootMultiplicity_iff hu).mpr
      (by rw [pow_one];exact dvd_iff_isRoot.mpr he)
    omega
  have hc:=first_crown hp (moved_full x y hf)
  rw [map_mul,moved_cast,crown,coeff_C_mul,coeff_zero_eq_eval_zero,eval_mul,
    ← coeff_zero_eq_eval_zero,taylor_coeff_zero,← coeff_zero_eq_eval_zero]
  exact mul_ne_zero h0 hc

end Turning
end
section
open Polynomial Finset Tensor Koala29.Contact.Syl
open scoped Classical
variable {K:Type} [Field K] {R:Type} [CommRing R]
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000
namespace Turning

variable {P Q:(Polynomial K)[X]} {e i j u t w n:ℕ}

def bonus (mode u:ℕ) (a:Mark) : ℕ :=
  if u=4 ∨ (mode=1 ∧ u=5) then a.boost u else 0

def charge (mode u:ℕ) (a:Mark) := 10*a.t+a.price+bonus mode u a
def lapse (mode:ℕ) := if mode=0 then 3 else if mode=1 then 2 else 5
def high (mode:ℕ) := if mode=1 then 11 else 10

def first (mode:ℕ) (a:Mark) :=
  if mode=0 then (if a.l=5 then 1 else 0)
  else if mode=1 then (if a.l=5 ∧ a.t=0 then a.r else 0)
  else 2*(if a.l=5 ∧ a.t=0 then a.r else 0) + 10*a.t

def up (mode:ℕ) := if mode=0 then 1 else if mode=1 then 0 else 5
def count (mode:ℕ) := if mode=0 then 1 else if mode=1 then 5 else 10
def height (mode:ℕ) := if mode=0 then 2 else if mode=1 then 6 else 12

structure Ticket {ι:Type} (mode:ℕ) (I:Finset ι) (μ:ι→ℕ) (N h m:ℕ) (a:ι→Mark) (w:ℕ) : Prop where
  sites : ∀i∈I,(a i).good 0 5 (μ i)
  turn : (∑i∈I,(a i).boost (μ i)) ≤ m+5*w
  joint : lapse mode*w+(∑i∈I,charge mode (μ i) (a i)) ≤ 25*N+high mode*h
  front : up mode*w+(∑i∈I,first mode (a i)) ≤ count mode*N+height mode*h

abbrev Certified {ι:Type} (mode:ℕ) (I:Finset ι) (μ:ι→ℕ) (N h m:ℕ) :=
  ∃ a w,Ticket mode I μ N h m a w

end Turning
end
section
open Polynomial Finset Tensor Koala29.Contact.Syl Tensor.Segre.Wake
open scoped Classical
variable {K:Type} [Field K] {R:Type} [CommRing R]
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000
section
namespace Turning

variable {P Q:(Polynomial K)[X]} {e i j u t w n:ℕ}

variable {x y:K} {U V E:(Polynomial K)} {mode:ℕ}

def lost (E:(Polynomial K)) (x:K) : ℕ := if E.eval x=0 then 1 else 0

def Gain (H:(Polynomial K)[X]) (σ:K→+*K) (E:(Polynomial K)) (x y:K) (mode u:ℕ) :=
  (u=4 ∨ (mode=1 ∧ u=5)) → E.eval x≠0 →
    crown (moved x y H) u≠0 →
      (Polynomial.X-C x)^((u-1)*(u-1)+2)∣resultant H (H.map (mapRingHom σ)) 5 5

theorem fortify {H:(Polynomial K)[X]} {a:Mark}
    (hq:Q.IsPrimitive) (he:Q.natDegree=5) (hv:V≠0) (hh:H=C V*Q)
    (ha:At (moved x y Q) a.r a.l) (ht:a.t=V.rootMultiplicity x) (hm:a.good 0 5 u)
    (σ:K→+*K) (hx:σ x=x) (hy:σ y=y) (hg:Gain H σ E x y mode u) :
    (Polynomial.X-C x)^(charge mode u a-lost E x)∣resultant H (H.map (mapRingHom σ)) 5 5 := by
  have hb:(Polynomial.X-C x)^(10*a.t+a.price)∣resultant H (H.map (mapRingHom σ)) 5 5 := by
    have hs:=Stamp.basic hm.dyn.1 hm.dyn.2.1 ha.ord.low ha.vertical
      (show a.price≤_ from le_rfl)
    rw [ht,hh]
    exact hs.price σ hx hy he V
  by_cases hn:charge mode u a-lost E x≤10*a.t+a.price
  · exact (pow_dvd_pow _ hn).trans hb
  have hj:(u=4 ∨ mode=1 ∧ u=5) ∧ E.eval x≠0 ∧ a.t=0 ∧ a.r+1=u ∧ a.l=u := by
    obtain ⟨h₁,h₂,h₃⟩:=hm.stat
    simp only [charge,lost,bonus,Mark.boost] at hn
    by_cases hx':E.eval x=0
    · rw [if_pos hx'] at hn
      split_ifs at hn <;> omega
    refine ⟨?_,hx',?_⟩ <;> split_ifs at hn <;> omega
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩:=hj
  have hc:=first_scalar ha hq hv (ht.symm.trans h₃)
  rw [←hh,h₅] at hc
  refine dvd_trans (pow_dvd_pow _ ?_) (hg h₁ h₂ hc)
  unfold charge bonus Mark.boost Mark.price lost
  rw [show u-1=a.r by omega]
  split_ifs <;> omega

end Turning
end
section
namespace Turning

variable {P Q:(Polynomial K)[X]} {e i j u t w n:ℕ}

variable {ι:Type} {I:Finset ι} {site value:ι→K} {a:ι→Mark} {μ:ι→ℕ}
    {H:(Polynomial K)[X]} {E U W:(Polynomial K)} {N h mode:ℕ}

theorem stain (hi:Set.InjOn site ↑I) (he:E≠0) :
    (∑ i∈I,lost E (site i)) ≤ E.natDegree := by
  apply charge_length he hi
  intro i _
  unfold lost
  split
  · next hx=>rw [pow_one];exact dvd_iff_isRoot.mpr hx
  simp

theorem clear (hi:Set.InjOn site ↑I) (hd:P.natDegree=0) (hp:P.IsPrimitive)
    (he:Q.natDegree=5) (hq:Q.IsPrimitive) (hu:U≠0) (hh:H=C U*(P*Q))
    (hr:Records I site value P Q U a) (hm:∀i∈I,(a i).good 0 5 (μ i))
    (σ:K→+*K) (hσ:∀i∈I,σ (site i)=site i ∧ σ (value i)=value i)
    (hW:w≤W.natDegree) (hv:∀i∈I,W.eval (site i)≠0)
    (hw:Wedge H (H.map (mapRingHom σ)) W) (hc:resultant H (H.map (mapRingHom σ)) 5 5≠0)
    (hz:weighted H N (5*N+h))
    (hn:E≠0) (hE:E.natDegree+lapse mode*w+10*h ≤ 5*w+high mode*h)
    (hg:∀i∈I,Gain H σ E (site i) (value i) mode (μ i)) :
    lapse mode*w+(∑i∈I,charge mode (μ i) (a i)) ≤ 25*N+high mode*h := by
  obtain ⟨V,hV,hv',hV'⟩:=normalize hp hd hu Q
  have hH:=hh.trans hv'
  have hD:H.natDegree≤5:=by rw [hH,natDegree_C_mul hV,he]
  have hz':weighted (H.map (mapRingHom σ)) N (5*N+h) := by
    intro j hj
    rw [coeff_map] at hj ⊢
    have ha:H.coeff j≠0:=by intro h;exact hj (by rw [h,map_zero])
    change ((H.coeff j).map σ).natDegree + j*N ≤ _
    exact (Nat.add_le_add_right natDegree_map_le _).trans (hz j ha)
  let c:=fun i=>charge mode (μ i) (a i)
  let r:=fun i=>lost E (site i)
  have hj:(5*w + ∑i∈I,(c i-r i)) ≤ 25*N+10*h := by
    refine (Nat.add_le_add_right (Nat.mul_le_mul_left 5 hW) _).trans ?_
    refine (charge_less hc hi ?_ hv (hw.result hD)).trans ((degree_resultant hz hz').trans
      (by exact le_of_eq (by ring)))
    intro i hI
    obtain ⟨h₀,h₁,h₂⟩:=hr i hI
    exact fortify hq he hV hH h₁ (h₂.trans (hV' _).symm) (hm i hI) σ
      (hσ i hI).1 (hσ i hI).2 (hg i hI)
  have ht:(∑i∈I,c i)≤(∑i∈I,(c i-r i))+E.natDegree := by
    refine le_trans ?_ (Nat.add_le_add_left (stain hi hn) _)
    rw [←sum_add_distrib]
    exact sum_le_sum fun i _=>by change c i≤c i-r i+r i;omega
  change lapse mode*w+(∑i∈I,c i)≤_
  omega

end Turning
end
end
section
open Polynomial Filter
open scoped Classical
open Tensor Koala29.Contact.Syl Finset
variable {k : Type} [Field k] [Infinite k] {B : Form4 k} {T : Fin 4 → Fin 4 → k[X]} {w : ℕ}
    {ι : Type} {I : Finset ι} {site : ι → k}
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
def Fresh (B:Form4 k) (D:(R k)[X]) (F:R k) : Prop :=
  ∀ σ:Frozen k →+* Frozen k, (∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) →
    Independent (polar k B) ((polar k B).map (mapRingHom σ)) →
    resultant (C F*D) ((C F*D).map (mapRingHom σ)) D.natDegree D.natDegree ≠ 0

theorem Plucker.fresh_parts (h : Plucker B T w)
    (hb : MvPolynomial.degreeOf 2 B ≤ 1 ∧ MvPolynomial.degreeOf 3 B ≤ 1) (hi : Set.InjOn site ↑I)
    (value:ι→k) :
    ∃ H D F, Parts I site value B w H D F ∧ Fresh B D F ∧
      ∀frameZ:k[X][X],liftPlane frameZ≠0 → IsRelPrime D (liftPlane frameZ) := by
  obtain ⟨H,D,hh,hD,hg⟩ := h.slice hb
  obtain ⟨W,σ,hσ,hw,hd,hI,hu,hv⟩ := h.pair (I.image site) hb
  obtain ⟨hn,hr⟩ := hg σ hσ hv
  have hn' : D ≠ 0 := by intro e;exact hn (by rw [e,natDegree_zero])
  rw [hD,Polynomial.map_mul,lift_fixed _ hσ] at hu
  have hu' := hu.strip hh hw
  have hh' : ∀frameZ:k[X][X],liftPlane frameZ≠0 → IsRelPrime D.primPart (liftPlane frameZ) := by
    obtain ⟨a,b,ha,hb'⟩:=h.pick_axis hb
    obtain ⟨_,hr'⟩:=hg _ (walk_fixed a b) hb'
    exact fun _ hh₀=>static_free ha hb hh hD hn hr' hh₀
  refine ⟨H,D.primPart,D.content,⟨hh,D.isPrimitive_primPart,mt content_eq_zero_iff.mp hn',
    (by rwa [natDegree_primPart]),?_,?_⟩,?_,hh'⟩
  · exact hD.trans ((congrArg (liftPlane H * ·) D.eq_C_content_mul_primPart).trans (mul_left_comm (liftPlane H) (C D.content) D.primPart))
  · intro m N z hwt hm
    have hi' : Set.InjOn (fun i => Aster71.Plane.Cramer.incl k (site i)) ↑I :=
      fun _ hx _ hy hxy => hi hx hy ((Aster71.Plane.Cramer.incl k).injective hxy)
    refine residual_price (U:=D.content) (value:=fun i => Aster71.Plane.Cramer.incl k (value i)) (m:=m) σ
      (fun i _ => ⟨hσ (site i),hσ (value i)⟩) hi' rfl hwt hd
      (fun i hI' => hI _ (mem_image_of_mem _ hI')) ?_ ?_ hm
    · rwa [←D.eq_C_content_mul_primPart]
    · rwa [←D.eq_C_content_mul_primPart,natDegree_primPart]
  · intro τ hτ hiτ
    rw [←D.eq_C_content_mul_primPart,natDegree_primPart]
    exact (hg τ hτ hiτ).2
end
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
theorem Firm.flux_narrow7 (h : Firm Γ g S T I site value A B)
    (hd : 7=max (degreeOf 1 A) (degreeOf 1 B+1)) (hB : (polar k B).natDegree=6)
    (hp : Plucker B W w)
    (t : Flux.Track A B (energy A W) w) (ho : Operates A B W)
    (hD : plate B≠0) (hE : energy A W≠0) (ht:Cubic.Grid.Generic.Coal.Seal A B) :
    ∃ H D F, Parts I site value B w H D F ∧ IsRelPrime D (energy A W) ∧
      D.natDegree=3 ∧ Solid (liftPlane H) ∧ liftPlane H∣energy A W := by
  obtain ⟨H,D,F,z,hr,hq,hu,hs,hk⟩ := h.flux_fare7 hd hB hp t ho hD hE
  refine ⟨H,D,F,z,hr,?_,hs,hk⟩
  by_contra hn
  have he : (liftPlane H).natDegree=4 := by
    rw [z.eq,natDegree_C_mul z.hu,natDegree_mul z.hp.ne_zero z.hq.ne_zero] at hB
    omega
  have hl : ¬liftPlane H^2∣energy A W := by
    obtain ⟨o⟩ := t.orbit h.num.2 h.den.2
    have hA : (polar k A).natDegree≤7 := by rw [polar_natDegree];omega
    have hw := o.dash hA
    intro h₀
    have := natDegree_le_of_dvd h₀ hE
    rw [natDegree_pow,he] at this
    omega
  exact Tensor.Segre.Frame.reject (h:=C F*D) h.num.2 h.den.2 ht ho hp hD z.hp
    (by omega) (by omega) hs (polar_prime h.reduced) (z.eq.trans (_root_.mul_left_comm (C F) (liftPlane H) D))
    (by rw [natDegree_C_mul z.hu];omega) hk hl

end
section
private theorem wake_join6 {L : Type} [Field L] {f g h₀ : Polynomial (Polynomial L)}
    (h : IsRelPrime f h₀) (i : IsRelPrime g h₀) : IsRelPrime (f*g) h₀ := h.mul_left i


theorem Firm.wake_high6 (h : Firm Γ g S T I site value A B)
    (hd : 6=max (degreeOf 1 A) (degreeOf 1 B+1)) (hB : (polar k B).natDegree=5)
    (hp : Plucker B W w)
    (t : Flux.Track A B (energy A W) w) (ho : Operates A B W)
    (hD : plate B≠0) (hE : energy A W≠0) :
    ∃ H D F, Parts I site value B w H D F ∧ Flux.Fresh B D F ∧ IsRelPrime D (energy A W) ∧
      (D.natDegree=5 ∨ ¬ IsRelPrime (liftPlane H) (energy A W)) := by
  obtain ⟨H,D,F,z,hfresh,hf⟩ := hp.fresh_parts h.den.2 h.sites value
  have hr := ho.pure hp hD hE z.hq hf
  refine ⟨H,D,F,z,hfresh,hr,?_⟩
  by_cases h₀ : D.natDegree=5
  · exact Or.inl h₀
  right
  intro hn
  have h₃ := wake_join6 hn hr
  have hk : (liftPlane H).natDegree+D.natDegree=5 := by
    rwa [z.eq,natDegree_C_mul z.hu,natDegree_mul z.hp.ne_zero z.hq.ne_zero] at hB
  obtain ⟨μ,r,m,hu,hl,hq,h₁,h₂⟩ := z.gildRiver h hp t (by decide : 4≤5) Dp
    hd hB h₃ ⟨790,302,11804,604,1098,0⟩ ⟨103,55,12295,66,173,20⟩ Dp Dp
  obtain ⟨μ',r',m',hu',hl',hq',h₁',h₂'⟩ := z.gildRiver h hp t (by decide : 4≤5) Dp
    hd hB h₃ ⟨790,302,11804,604,1098,0⟩ ⟨98,53,12297,71,157,21⟩ Dp Dp
  have := z.hpos
  have hx : D.natDegree≤4 := by omega
  have hy : 1≤D.natDegree := by omega
  generalize hz : D.natDegree = q at hk hq hq' hx hy
  interval_cases q
  · rw [show (liftPlane H).natDegree=4 by omega] at hq
    exact hq.base.scale61 hu hl h.size h₁ h₂
  · rw [show (liftPlane H).natDegree=3 by omega] at hq'
    rcases hq'.three rfl rfl with c|c
    · exact c.scale62Z hu' hl' h.size h₁' h₂'
    exact c.scale62W hu' hl' h.size h₁' h₂'
  · rw [show (liftPlane H).natDegree=2 by omega] at hq'
    exact (hq'.two rfl rfl).scale63O hu' hl' h.size h₁' h₂'
  · rw [show (liftPlane H).natDegree=1 by omega] at hq
    exact hq.base.scale64 hu hl h.size h₁ h₂

private theorem wake_not_small {K:Type} [Field K] {P M:(Polynomial K)[X]} (h : P.IsPrimitive)
    (hn : ¬ IsRelPrime P M) : 0<P.natDegree := by
  by_contra! hx
  apply hn
  intro L h₁ _
  have hd := natDegree_le_of_dvd h₁ h.ne_zero
  rw [eq_C_of_natDegree_eq_zero (show L.natDegree=0 by omega)] at h₁ ⊢
  exact isUnit_C.mpr (h _ h₁)
theorem Firm.wake_duty6 (h : Firm Γ g S T I site value A B)
    (hd : 6=max (degreeOf 1 A) (degreeOf 1 B+1)) (hB : (polar k B).natDegree=5)
    (hp : Plucker B W w)
    (t : Flux.Track A B (energy A W) w) (ho : Operates A B W)
    (hD : plate B≠0) (hE : energy A W≠0) :
    ∃ H D F, Parts I site value B w H D F ∧ Flux.Fresh B D F ∧ IsRelPrime D (energy A W) ∧
      (D.natDegree=5 ∨ ¬ IsRelPrime (liftPlane H) (energy A W) ∧ D.natDegree≤2) := by
  obtain ⟨H,D,F,z,hfresh,hr,hn⟩ := h.wake_high6 hd hB hp t ho hD hE
  refine ⟨H,D,F,z,hfresh,hr,?_⟩
  rcases hn with hn|hn
  · exact Or.inl hn
  refine Or.inr ⟨hn,?_⟩
  by_contra! hh
  have hp' := wake_not_small z.hp hn
  have hk : (liftPlane H).natDegree+D.natDegree=5 := by
    rw [z.eq,natDegree_C_mul z.hu,natDegree_mul z.hp.ne_zero z.hq.ne_zero] at hB
    exact hB
  obtain ⟨μ,r,m,hu,hl,hq,h₁,h₂⟩ := z.grantRiver h hp t (by decide : 4≤5) Dp
    hd hB hr ⟨790,302,11804,604,1098,0⟩ ⟨98,53,12297,71,157,21⟩ Dp Dp
  have := z.hpos
  have hx : D.natDegree≤4 := by omega
  have hy : 3≤D.natDegree := by omega
  generalize hz : D.natDegree = q at hk hq hx hy
  interval_cases q
  · rw [show (liftPlane H).natDegree=2 by omega] at hq
    exact hq.base.duty63J hu hl h.size h₁ h₂
  · rw [show (liftPlane H).natDegree=1 by omega] at hq
    exact (hq.one rfl).duty64V hu hl h.size h₁ h₂


theorem Firm.wake_fare6 (h : Firm Γ g S T I site value A B)
    (hd : 6=max (degreeOf 1 A) (degreeOf 1 B+1)) (hB : (polar k B).natDegree=5)
    (hp : Plucker B W w)
    (t : Flux.Track A B (energy A W) w) (ho : Operates A B W)
    (hD : plate B≠0) (hE : energy A W≠0) :
    ∃ H D F, Parts I site value B w H D F ∧ Flux.Fresh B D F ∧ IsRelPrime D (energy A W) ∧
      (D.natDegree=5 ∨ D.natDegree=2 ∧ Solid (liftPlane H) ∧ liftPlane H∣energy A W) := by
  obtain ⟨H,D,F,z,hfresh,hr,hn⟩ := h.wake_duty6 hd hB hp t ho hD hE
  refine ⟨H,D,F,z,hfresh,hr,?_⟩
  rcases hn with hn|⟨hn,hu⟩
  · exact Or.inl hn
  right
  have hl : 1≤D.natDegree := by have := z.hpos;omega
  have hk : (liftPlane H).natDegree+D.natDegree=5 := by
    rw [z.eq,natDegree_C_mul z.hu,natDegree_mul z.hp.ne_zero z.hq.ne_zero] at hB
    exact hB
  rcases (show D.natDegree=1 ∨ D.natDegree=2 by omega) with hq|hq
  · obtain ⟨μ,r,m,hm,hn',hw,h₁,h₂⟩ := z.seamRiver h hp t (by decide : 4≤5) Dp
      hd hB hr (by omega) (by omega) ⟨669,302,11824,414,977,0⟩ ⟨790,302,11804,510,1098,0⟩ Dp Dp
    rw [show (liftPlane H).natDegree=4 by omega,hq] at hw
    rcases hw with haz|⟨hf,haz⟩|⟨hs,haz⟩
    · exact ((haz 3 2).fare611 hm hn' h.size h₁ h₂).elim
    · exact (haz.fare612 hm hn' h.size h₁ h₂).elim
    exact ((haz rfl).fare613 hm hn' h.size h₁ h₂).elim
  · obtain ⟨μ,r,m,hm,hn',hw,h₁,h₂⟩ := z.seamRiver h hp t (by decide : 4≤5) Dp
      hd hB hr (by omega) (by omega) ⟨540,243,11939,374,789,0⟩ ⟨103,55,12295,66,173,20⟩ Dp Dp
    rw [show (liftPlane H).natDegree=3 by omega,hq] at hw
    rcases hw with haz|⟨hf,haz⟩|⟨hs,haz⟩
    · exact ((haz 1 2).fare621 hm hn' h.size h₁ h₂).elim
    · omega
    exact ⟨hq,hs,hs.divisor z.hp hn⟩


theorem Firm.wake_sole6 (h : Firm Γ g S T I site value A B)
    (hd : 6=max (degreeOf 1 A) (degreeOf 1 B+1)) (hB : (polar k B).natDegree=5)
    (hp : Plucker B W w)
    (t : Flux.Track A B (energy A W) w) (ho : Operates A B W)
    (hD : plate B≠0) (hE : energy A W≠0) :
    ∃ H D F, Parts I site value B w H D F ∧ Flux.Fresh B D F ∧ IsRelPrime D (energy A W) ∧
      (D.natDegree=5 ∨ D.natDegree=2 ∧ Solid (liftPlane H) ∧ liftPlane H∣energy A W ∧ ¬liftPlane H ^ 2∣energy A W) := by
  obtain ⟨H,D,F,z,hfresh,hr,hn⟩ := h.wake_fare6 hd hB hp t ho hD hE
  refine ⟨H,D,F,z,hfresh,hr,?_⟩
  rcases hn with hn|⟨hq,hs,hk⟩
  · exact Or.inl hn
  refine Or.inr ⟨hq,hs,hk,?_⟩
  intro he
  have hb : (liftPlane H).natDegree=3 := by
    have ht := hB
    rw [z.eq,natDegree_C_mul z.hu,natDegree_mul z.hp.ne_zero z.hq.ne_zero,hq] at ht
    omega
  obtain ⟨μ,r,m,hm,hn,hw,h₁,h₂⟩ := z.twiceRiver h hp t (by decide : 4≤5) Dp
    hd hB hr hb hq hE he ⟨790,302,11804,550,1098,0⟩ ⟨98,53,12297,71,157,21⟩
    Dp Dp
  rw [hb,hq] at hw
  exact hw.amp624 hm hn h.size h₁ h₂


theorem Firm.wake_narrow6 (h : Firm Γ g S T I site value A B)
    (hd : 6=max (degreeOf 1 A) (degreeOf 1 B+1)) (hB : (polar k B).natDegree=5)
    (hp : Plucker B W w)
    (t : Flux.Track A B (energy A W) w) (ho : Operates A B W)
    (hD : plate B≠0) (hE : energy A W≠0) (ht:Cubic.Grid.Generic.Coal.Seal A B) :
    ∃ H D F, Parts I site value B w H D F ∧ Flux.Fresh B D F ∧ IsRelPrime D (energy A W) ∧ D.natDegree=5 := by
  obtain ⟨H,D,F,z,hfresh,hr,hn⟩ := h.wake_sole6 hd hB hp t ho hD hE
  refine ⟨H,D,F,z,hfresh,hr,?_⟩
  rcases hn with hn|⟨hq,hs,hk,hl⟩
  · exact hn
  have he : (liftPlane H).natDegree=3 := by
    rw [z.eq,natDegree_C_mul z.hu,natDegree_mul z.hp.ne_zero z.hq.ne_zero] at hB
    omega
  exfalso
  exact Tensor.Segre.Frame.reject (h:=C F*D) h.num.2 h.den.2 ht ho hp hD z.hp
    (by omega) (by omega) hs (polar_prime h.reduced) (z.eq.trans (_root_.mul_left_comm (C F) (liftPlane H) D))
    (by rw [natDegree_C_mul z.hu,hq]) hk hl

end
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cramer.Tensor
set_option backward.isDefEq.respectTransparency true
open Polynomial Finset Koala29.Contact.Syl
section
open scoped Classical
variable {K : Type} [Field K] {E D R Q A B H : (Polynomial K)[X]} {G U V : (Polynomial K)}
section
set_option maxHeartbeats 1900000
set_option maxRecDepth 24000
section
def tilePair (E D : (Polynomial K)[X]) (i j:ℕ) :=
  E.coeff i*D.coeff j-D.coeff i*E.coeff j

def tileItem (R E D : (Polynomial K)[X]) (i j k l:ℕ) :=
  tilePair E D i j*(R.coeff k*R.coeff l)

def tile (R E D : (Polynomial K)[X]) :=
  tileItem R E D 0 1 2 2 - tileItem R E D 0 2 1 2 +
  tileItem R E D 0 3 1 1 - tileItem R E D 0 3 0 2 +
  tileItem R E D 1 2 0 2 - tileItem R E D 1 3 0 1 + tileItem R E D 2 3 0 0

theorem tile_peel (hQ:Q.IsPrimitive) (hG:G≠0)
    (h : ∀ i j, G∣tilePair (Q*E) (Q*D) i j) :
    ∀ i j,G∣tilePair E D i j := by
  have h₁ (j:ℕ) : C G∣ E*C ((Q*D).coeff j)-D*C ((Q*E).coeff j) := by
    apply (prim_relConst hQ hG).symm.dvd_of_dvd_mul_left
    rw [mul_sub,←mul_assoc,←mul_assoc]
    apply (C_dvd_iff_dvd_coeff ..).mpr
    intro i
    rw [coeff_sub,coeff_mul_C,coeff_mul_C]
    exact h i j
  intro i j
  have h₂ : C G∣ D*C (E.coeff i)-E*C (D.coeff i) := by
    apply (prim_relConst hQ hG).symm.dvd_of_dvd_mul_left
    rw [mul_sub,←mul_assoc,←mul_assoc]
    apply (C_dvd_iff_dvd_coeff ..).mpr
    intro l
    rw [coeff_sub,coeff_mul_C,coeff_mul_C,mul_comm,mul_comm ((Q*E).coeff l)]
    have hx := (C_dvd_iff_dvd_coeff ..).mp (h₁ l) i
    rwa [coeff_sub,coeff_mul_C,coeff_mul_C] at hx
  have hx := (C_dvd_iff_dvd_coeff ..).mp h₂ j
  rw [coeff_sub,coeff_mul_C,coeff_mul_C,mul_comm,mul_comm (E.coeff j)] at hx
  exact hx

theorem tile_factor (hQ:Q.IsPrimitive) (hG:G≠0)
    (hE : C G*B-C U*A=Q*E) (hD : C G*H-C V*A=Q*D) :
    G∣tile R E D := by
  have h₀ (i j:ℕ) : G∣tilePair (Q*E) (Q*D) i j := by
    rw [←hE,←hD,tilePair]
    simp only [coeff_sub,coeff_C_mul]
    exact ⟨G*tilePair B H i j-U*tilePair A H i j-V*tilePair B A i j,by unfold tilePair;ring⟩
  have h (i j k l:ℕ) : G∣tileItem R E D i j k l :=
    dvd_mul_of_dvd_left (tile_peel hQ hG h₀ i j) _
  exact dvd_add (dvd_sub (dvd_add (dvd_sub (dvd_add (dvd_sub (h ..) (h ..)) (h ..))
    (h ..)) (h ..)) (h ..)) (h ..)

end
section
private theorem tile_coeff {P:(Polynomial K)[X]} (h:P.natDegree≤3) (a b:K) :
    (moved a b P).coeff 0=taylor a (P.coeff 0)+taylor a (P.coeff 1)*(C b)^1+taylor a (P.coeff 2)*(C b)^2+taylor a (P.coeff 3)*(C b)^3 ∧
    (moved a b P).coeff 1=taylor a (P.coeff 1)+2*taylor a (P.coeff 2)*(C b)^1+3*taylor a (P.coeff 3)*(C b)^2 ∧
    (moved a b P).coeff 2=taylor a (P.coeff 2)+3*taylor a (P.coeff 3)*(C b)^1 ∧
    (moved a b P).coeff 3=taylor a (P.coeff 3) := by
  have hx : P=∑ j∈range 4,monomial j (P.coeff j) := by
    simpa only [C_mul_X_pow_eq_monomial] using
      as_sum_range_C_mul_X_pow' P (show P.natDegree<4 by omega)
  have h₁ := congrArg (moved a b) hx
  rw [h₁]
  simp only [moved_def,taylor_coeff,Polynomial.map_sum,map_monomial,
    map_sum,hasseDeriv_monomial,eval_finsetSum,eval_monomial,sum_range_succ]
  norm_num [Nat.choose]
  repeat' apply And.intro
  all_goals first | ring1 | rw [hasseDeriv_C _ _ Dp,eval_zero]

theorem tile_move (hR:R.natDegree≤2) (hE:E.natDegree≤3) (hD:D.natDegree≤3) (a b:K) :
    tile (moved a b R) (moved a b E) (moved a b D)=taylor a (tile R E D) := by
  obtain ⟨r₀,r₁,r₂,_⟩ := tile_coeff (show R.natDegree≤3 by omega) a b
  obtain ⟨e₀,e₁,e₂,e₃⟩ := tile_coeff hE a b
  obtain ⟨d₀,d₁,d₂,d₃⟩ := tile_coeff hD a b
  simp only [tile,tileItem,tilePair,r₀,r₁,r₂,e₀,e₁,e₂,e₃,d₀,d₁,d₂,d₃,
    coeff_eq_zero_of_natDegree_lt (by omega : R.natDegree<3),map_zero,mul_zero,zero_mul,
    add_zero,taylor_mul,map_add,map_sub]
  ring

end
end
section
variable {p v N z y:ℕ}
set_option maxHeartbeats 1900000
set_option maxRecDepth 24000
abbrev tileRate (p v:ℕ) := p*v-(p-1)

theorem tile_order (hp:p≤2) (hR:Koala29.Contact.Syl.ordinary R p) (hE:Koala29.Contact.Syl.ordinary E v) (hD:Koala29.Contact.Syl.ordinary D v) :
    «X»^(tileRate p v) ∣ tile R E D := by
  have h (i j k l : ℕ) (ht : tileRate p v ≤ v-i+(v-j)+(p-k+(p-l))) :
      «X»^(tileRate p v) ∣ tileItem R E D i j k l := by
    have hx : «X»^(v-i+(v-j)) ∣ tilePair E D i j := by
      rw [pow_add]
      exact dvd_sub (mul_dvd_mul (hE i) (hD j)) (mul_dvd_mul (hD i) (hE j))
    refine (pow_dvd_pow _ ht).trans ?_
    rw [pow_add,pow_add «X» (p-k)]
    exact mul_dvd_mul hx (mul_dvd_mul (hR k) (hR l))
  unfold tile
  refine dvd_add (dvd_sub (dvd_add (dvd_sub (dvd_add (dvd_sub ?_ ?_) ?_) ?_) ?_) ?_) ?_
  all_goals apply h; unfold tileRate; interval_cases p <;> omega

theorem tile_height (hR:weighted R N (2*N+y)) (hE:weighted E N (3*N+z))
    (hD:weighted D N (3*N+z)) : (tile R E D).natDegree≤5*N+2*y+2*z := by
  have hh {F : (Polynomial K)[X]} {i d x:ℕ} (hf:weighted F N (d*N+x)) (hi:i≤d) :
      (F.coeff i).natDegree+i*N ≤ d*N+x := by
    by_cases hx:F.coeff i=0
    · rw [hx,natDegree_zero,zero_add]
      exact (Nat.mul_le_mul_right N hi).trans (Nat.le_add_right ..)
    have := hf i hx
    omega
  have h (i j k l : ℕ) (hi:i≤3) (hj:j≤3) (hk:k≤2) (hl:l≤2) (ht:i+j+k+l=5) :
      (tileItem R E D i j k l).natDegree ≤ 5*N+2*y+2*z := by
    have h₁ := hh hE hi
    have h₂ := hh hE hj
    have h₃ := hh hD hi
    have h₄ := hh hD hj
    have h₅ := hh hR hk
    have h₆ := hh hR hl
    have h₇ := congrArg (fun n:ℕ=>n*N) ht
    simp only [add_mul] at h₇
    have hj₁ := natDegree_mul_le (p:=E.coeff i) (q:=D.coeff j)
    have hj₂ := natDegree_mul_le (p:=D.coeff i) (q:=E.coeff j)
    have hj₃ := natDegree_mul_le (p:=R.coeff k) (q:=R.coeff l)
    have hj₄ := natDegree_sub_le (E.coeff i*D.coeff j) (D.coeff i*E.coeff j)
    unfold tileItem tilePair
    exact natDegree_mul_le.trans (by omega)
  unfold tile
  refine (natDegree_add_le ..).trans (max_le ?_ ?_)
  · refine (natDegree_sub_le ..).trans (max_le ?_ ?_)
    · refine (natDegree_add_le ..).trans (max_le ?_ ?_)
      · refine (natDegree_sub_le ..).trans (max_le ?_ ?_)
        · refine (natDegree_add_le ..).trans (max_le ?_ ?_)
          · refine (natDegree_sub_le ..).trans (max_le ?_ ?_)
            all_goals apply h <;> decide
          apply h <;> decide
        apply h <;> decide
      apply h <;> decide
    apply h <;> decide
  apply h <;> decide

end
end
section
variable {u w p t d : ℕ} {s j : Bool}
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 22000
def tileFee (u:ℕ) := [0,0,3,11,21,36,51,66].getD u 0

private theorem tile_table (s b : Bool) :
    ∀u : Fin 8, ∀w : Fin 4, ∀p : Fin 3,
    cordV s w≤3 → (s=false → 1≤w.val) →
    (b=true → u.val≤w.val+p.val+1) →
    (s=true → b=true → u.val=w.val+p.val+1 → 1≤p.val ∧ p.val+1≤2) →
    let t := if b then 0 else max 1 (u.val-1-w.val-p.val)
    let k := cordV s w
    tileFee u ≤ 3*floorDisc 3 w (twineV false k)+5*tileRate p.val (u.val-w.val)+
      1*twineW false u w k+(15*t+(if cordLive s u w p t then 5 else 0)) := by
  cases s <;> cases b <;> decide +kernel

theorem tile_bound (hu : u≤7) (hw : w≤3)
    (hp : p≤2) (hk : cordV s w≤3) (hs : s=false → 1≤w) (ht : u-1≤t+(w+p))
    (hv : cordLive s u w p t → 1≤p ∧ p+1≤2) :
    tileFee u ≤ 3*floorDisc 3 w (twineV false (cordV s w))+5*tileRate p (u-w)+
      1*twineW false u w (cordV s w)+(15*t+(if cordLive s u w p t then 5 else 0)) := by
  have h (b : Bool) := tile_table s b ⟨u,by omega⟩ ⟨w,by omega⟩ ⟨p,by omega⟩ hk hs
  dsimp only at h
  by_cases hz : t=0
  · subst t
    exact h true (fun _ => by omega) (fun a _ he => hv ⟨a,rfl,he⟩)
  have h₁ := h false (by simp) (by simp)
  simp only [cordLive,Bool.false_eq_true,if_false,show max 1 (u-1-w-p)≠0 by omega,hz,
    false_and,and_false,Nat.add_zero] at h₁ ⊢
  exact h₁.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)

end
section
variable {K : Type} [Field K] {L V Q E R A : (Polynomial K)[X]} {a b : K} {f U : (Polynomial K)}
  {w p k u t d N H x : ℕ} {j : Bool}
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
def tileTest (L Q A : (Polynomial K)[X]) (V:(Polynomial K)) :=
  (polarDisc 3 Q)^3*V^5*(skeinRes 6 false L Q A)^1

theorem tile_point {D:(Polynomial K)[X]} {G V:(Polynomial K)} (hu : u≤7)
    (hQ : Q.natDegree=3) (hL : L.natDegree=1) (hR : R.natDegree=2)
    (ha : A.natDegree≤6) (hE : E.natDegree≤3) (hD : D.natDegree≤3)
    (hq : Q.IsPrimitive) (hr : R.IsPrimitive)
    (he : ((3:ℕ):K)≠0) (he' : (2:K)≠0) (hU : U≠0)
    (hmode : twineMode false L Q) (hV : tile R E D=G*V) (hg : G.eval a≠0)
    (hB : Koala29.Contact.Syl.ordinary (moved a b (C U*(Q*R))) (u-1))
    (hc : 0<u → Koala29.Contact.Syl.ordinary (C «X»*moved a b A-«X»*moved a b (C U*(Q*R))) (u-1+2))
    (hₑ : Koala29.Contact.Syl.ordinary (moved a b (Q*E)) u) (hₓ : Koala29.Contact.Syl.ordinary (moved a b (Q*D)) u) :
    («X»-C a)^(tileFee u-(15*U.rootMultiplicity a+
      (if boundPoint (Q*R) R U a b u then 5 else 0))) ∣ tileTest L Q A V := by
  obtain ⟨w,hw,hw'⟩ := pick_exact (moved_full a b hq)
  obtain ⟨p,hp,hp'⟩ := pick_exact (moved_full a b hr)
  rw [moved_natDegree,hQ] at hw'
  rw [moved_natDegree,hR] at hp'
  obtain ⟨s,hk,hk',hs,hk₁⟩ := cord_exact (e:=3) hw (prim_moved hq a b) (by rw [moved_natDegree,hQ])
  obtain ⟨h₀,h₃⟩ := skein_meet (by decide : 6≤6) hQ hL hR ha hq he' hw hmode hc hk₁
  rw [map_mul,moved_cast,map_mul] at hB
  have ht := exact_le (hw.mul hp) (ordinary_scalar hU hB)
  have h₁ : («X»-C a)^(floorDisc 3 w (twineV false (cordV s w))) ∣ polarDisc 3 Q := by
    rw [←xd_taylor,←polarDisc_moved a b (e:=2) hQ he]
    exact floor_disc hw.low h₀
  have h₂ : («X»-C a)^tileRate p (u-w) ∣ V := by
    rw [map_mul] at hₑ hₓ
    have hx := tile_order hp' hp.low (exact_cut hw hₑ) (exact_cut hw hₓ)
    rw [tile_move hR.le hE hD,hV,taylor_mul] at hx
    rw [←xd_taylor]
    exact prime_X.pow_dvd_of_dvd_mul_left _ (by rw [X_dvd_iff,taylor_coeff_zero];exact hg) hx
  have hv := cord_live (by omega : R.natDegree≤3) hr hp hU hs (vertical_contact hc)
  have hfee := tile_bound hu hw' hp' hk hk' (by omega : u-1≤U.rootMultiplicity a+(w+p))
    (fun h => ⟨(hv h).1,by rw [←hR];exact (hv h).2.1⟩)
  have h₄ := mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd h₁ 3)
    (pow_dvd_pow_of_dvd h₂ 5)) (pow_dvd_pow_of_dvd h₃ 1)
  rw [←pow_mul,←pow_mul,←pow_mul,←pow_add,←pow_add,mul_comm (tileRate p (u-w)),
    mul_comm (twineW ..),mul_comm (floorDisc ..)] at h₄
  apply dvd_trans _ h₄
  apply pow_dvd_pow
  by_cases h : cordLive s u w p (U.rootMultiplicity a)
  · rw [if_pos h] at hfee
    rw [if_pos (hv h).2.2]
    omega
  rw [if_neg h] at hfee
  omega

end
section
variable {K : Type} [Field K] {L E R Q A : (Polynomial K)[X]} {d N H x y z m : ℕ} {j : Bool} {U F G : (Polynomial K)}
variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
def tileHeight (N x v : ℕ) := 3 * (2*(3*N+2*x)) + 5*v + 1*(3*N+4*x)

theorem tile_total {D:(Polynomial K)[X]} {V:(Polynomial K)}
    (hQ : Q.natDegree=3) (hL : L.natDegree=1) (hR : R.natDegree=2)
    (ha : A.natDegree≤6) (hE : E.natDegree≤3) (hD : D.natDegree≤3)
    (hq : Q.IsPrimitive) (hr : R.IsPrimitive)
    (he : ((3:ℕ):K)≠0) (he' : (2:K)≠0) (hU : U≠0)
    (hw : weighted Q N (3*N+x))
    (hV : tile R E D=G*V) (hv : V≠0) (hdisc : polarDisc 3 Q≠0)
    (hmode : twineMode false L Q) (h₀ : skeinRes 6 false L Q A≠0)
    (h₁ : (skeinRes 6 false L Q A).natDegree ≤ 3*N+4*x)
    (hi : Set.InjOn site ↑I) (hμ : ∀i∈I,μ i≤7) (hg:∀i∈I,G.eval (site i)≠0)
    (hc : gates I site value μ A (C U*(Q*R)))
    (hm : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*E)) (μ i))
    (hd : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*D)) (μ i)) :
    let J := I.filter fun i => boundPoint (Q*R) R U (site i) (value i) (μ i)
    (∑i∈I,tileFee (μ i)) ≤ tileHeight N x V.natDegree+
      15*(∑i∈I,U.rootMultiplicity (site i))+5*J.card := by
  have hn : tileTest L Q A V≠0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hdisc) (pow_ne_zero _ hv)) (pow_ne_zero _ h₀)
  let s (i : ι) := 15*U.rootMultiplicity (site i)
  let t (i : ι) := if boundPoint (Q*R) R U (site i) (value i) (μ i) then 5 else 0
  let f (i : ι) := tileFee (μ i) - (s i+t i)
  have hh : (∑i∈I,f i) ≤ (tileTest L Q A V).natDegree :=
    charge_length hn hi (fun i h =>
      tile_point (hμ i h) hQ hL hR ha hE hD hq hr he he' hU hmode hV (hg i h)
        (hc i h).2.1 (hc i h).2.2 (hm i h) (hd i h))
  rw [tileTest,natDegree_mul (mul_ne_zero (pow_ne_zero _ hdisc) (pow_ne_zero _ hv))
    (pow_ne_zero _ h₀),natDegree_mul (pow_ne_zero _ hdisc) (pow_ne_zero _ hv),
    natDegree_pow,natDegree_pow,natDegree_pow] at hh
  have h₆ : (polarDisc 3 Q).natDegree≤2*(3*N+2*x) := polarDisc_height (e:=2) hw
  have htot : (∑i∈I,f i) ≤ tileHeight N x V.natDegree :=
    hh.trans (Nat.add_le_add
      (Nat.add_le_add (Nat.mul_le_mul_left _ h₆) (le_refl _))
      (Nat.mul_le_mul_left _ h₁))
  have hs : ∑ i∈I,s i = 15*(∑ i∈I,U.rootMultiplicity (site i)) := by
    rw [mul_sum]
  have ht : ∑ i∈I,t i = 5*(I.filter fun i =>
      boundPoint (Q*R) R U (site i) (value i) (μ i)).card := by
    unfold t
    rw [←sum_filter,sum_const,smul_eq_mul,mul_comm]
  dsimp only
  rw [← hs,← ht]
  refine le_trans ?_ (Nat.add_le_add_right (Nat.add_le_add_right htot _) _)
  rw [← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum fun i _ => by unfold f;omega

end
section
variable {K : Type} [Field K] {E D R Q A : (Polynomial K)[X]} {d N H x y z m : ℕ} {U F G : (Polynomial K)}
variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 26000
def tileBill (I : Finset ι) (μ : ι→ℕ) (H N m : ℕ) :=
  (∑i∈I,tileFee (μ i))+25*(6*N) ≤ 46*N+25*H+5*m

theorem tile_budget
    (hj : ¬centralCubic Q)
    (hQ : Q.natDegree=3) (hR : R.natDegree=2)
    (hq : Q.IsPrimitive) (hr : R.IsPrimitive)
    (ha : A.natDegree≤6) (hwA : weighted A N H) (hQA : IsRelPrime Q A)
    (he : ((3:ℕ):K)≠0) (he' : (2:K)≠0) (hU : F*G≠0)
    (hB : weighted (C (F*G)*(Q*R)) N (H-N)) (hH : 6*N≤H)
    (hE : weighted (Q*E) N (H+G.natDegree)) (hD : weighted (Q*D) N (H+G.natDegree))
    (hl : E.natDegree≤3) (hd : D.natDegree≤3)
    (hne : tile R E D≠0) (hdiv : G∣tile R E D) (hdisc : polarDisc 3 Q≠0)
    (hi : Set.InjOn site ↑I) (hμ : ∀i∈I,μ i≤7) (hg : ∀i∈I,G.eval (site i)≠0)
    (hc : gates I site value μ A (C (F*G)*(Q*R)))
    (hm : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*E)) (μ i))
    (hn : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*D)) (μ i))
    (hS : ∑i∈I,(F*G).rootMultiplicity (site i) ≤ F.natDegree)
    (hJ : (I.filter fun i =>
      boundPoint (Q*R) R (F*G) (site i) (value i) (μ i)).card ≤ m+2*G.natDegree) :
    tileBill I μ H N m := by
  have hq₀ := hq.ne_zero
  have he₀ : E≠0 := by rintro rfl;simp [tile,tileItem,tilePair] at hne
  have hd₀ : D≠0 := by rintro rfl;simp [tile,tileItem,tilePair] at hne
  have hr₀ := hr.ne_zero
  obtain ⟨V,hV⟩ := hdiv
  rw [hV] at hne
  have h₄' := crest_weighted_iff.mpr hD
  rw [crest_mul hq₀ hd₀] at h₄'
  have h₁ := crest_weighted_iff.mpr hB
  have h₂ := crest_weighted_iff.mpr hE
  rw [crest_mul (C_ne_zero.mpr hU) (mul_ne_zero hq₀ hr₀),crest_mul hq₀ hr₀] at h₁
  rw [crest_mul hq₀ he₀] at h₂
  have h₃ := crest_scalar N hU
  rw [natDegree_mul (left_ne_zero_of_mul hU) (right_ne_zero_of_mul hU)] at h₃
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hq₀)
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hr₀)
  rw [hQ] at hx
  rw [hR] at hy
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hH
  have hw : weighted E N (3*N+(z+G.natDegree-x)) := crest_weighted_iff.mp (by omega)
  have hw' : weighted D N (3*N+(z+G.natDegree-x)) := crest_weighted_iff.mp (by omega)
  obtain ⟨j,L,hj',hL,hmode,h₀,h₄⟩ := skein_choice hQ ha he hQA
    (crest_weighted_iff.mp hx.le) hwA hH
  have hn' : j=false := Bool.eq_false_iff.mpr (mt hj'.mp hj)
  subst j
  have ht := tile_total hQ hL hR ha hl hd hq hr he he' hU
    (crest_weighted_iff.mp hx.le) hV (right_ne_zero_of_mul hne) hdisc
    hmode h₀ h₄ hi hμ hg hc hm hn
  have hh := tile_height (crest_weighted_iff.mp hy.le) hw hw'
  rw [hV,natDegree_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne)] at hh
  dsimp only [tileHeight] at ht
  unfold tileBill
  omega

end
section
open QuadTaylor.Singular.Fine.Arrow.Origin
open scoped Classical
variable {k : Type} [Field k] {P₀ : k[X][X]} {e d N : ℕ}
    {G : (Frozen k)[X]} {F : k[X]} {A B : MvPolynomial (Fin 4) k}
    {L M Q R : (Frozen k)[X][X]} {σ τ : Frozen k→+*Frozen k}
    {ι : Type*} {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}
set_option maxHeartbeats 1900000
set_option maxRecDepth 24000
theorem tile_trim (hσ:∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x)
    (hf : Q.IsPrimitive) (hF:F.map (Aster71.Plane.Cramer.incl k)*G≠0)
    (hL : swing σ (F.map (Aster71.Plane.Cramer.incl k)*G) (polar k A)=Q*L) :
    ∃ R : (Frozen k)[X][X],swing σ G (polar k A)=Q*R ∧
      L=C (F.map (Aster71.Plane.Cramer.incl k))*R := by
  have h : C (F.map (Aster71.Plane.Cramer.incl k))*swing σ G (polar k A)=Q*L := by
    rw [←hL,swing,swing,Polynomial.map_mul,fixed_map hσ,map_mul,map_mul]
    ring
  have hv := (prim_relConst hf (left_ne_zero_of_mul hF)).dvd_of_dvd_mul_left
    (show Q ∣ C (F.map (Aster71.Plane.Cramer.incl k))*swing σ G (polar k A) from ⟨L,h⟩)
  obtain ⟨R,hr⟩ := hv
  refine ⟨R,hr,mul_left_cancel₀ hf.ne_zero ?_⟩
  rw [←h,hr]
  ring

theorem tile_normal [Infinite k] (N:ℕ)
    (hσ:∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x)
    (ha : (polar k A).natDegree≤6)
    (hp : Q.natDegree=3)
    (hB : polar k B=C (F.map (Aster71.Plane.Cramer.incl k)*G)*fixedPlane k P₀)
    (hL : swing σ G (polar k A)=Q*L)
    (h₀ : Q≠0)
    (ht : ∀i∈I,MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B)) :
    L.natDegree≤3 ∧ weighted (Q*L) N (altitude N (law A B)+G.natDegree) ∧
      ∀ i∈I,Koala29.Contact.Syl.ordinary (moved (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i)) (Q*L)) (μ i) := by
  rw [←hL]
  refine ⟨?_,wedge_weight σ G (numerator_weight A B N),?_⟩
  · by_cases hl:L=0
    · simp [hl]
    have h : (swing σ G (polar k A)).natDegree≤6 := (natDegree_sub_le ..).trans (max_le
        ((natDegree_C_mul_le ..).trans (natDegree_map_le.trans ha))
        ((natDegree_C_mul_le ..).trans ha))
    rw [hL,natDegree_mul h₀ hl,hp] at h
    omega
  intro i hi
  by_cases h₁ : μ i=0
  · rw [h₁]
    exact ordinary_zero _
  have hx := (center_contact_pow (ht i hi)).2.2 (by omega)
  rw [hB,show μ i-1+2=μ i+1 by omega] at hx
  exact axis_moved (hσ _) (hσ _) (fixed_plane_map hσ _) (fixed_map hσ _) hx



theorem tile_scale (R L M: (Frozen k)[X][X]) (f:(Frozen k)[X]) :
    tile R (C f*L) (C f*M)=f^2*tile R L M := by
  simp only [tile,tileItem,tilePair,coeff_C_mul]
  ring

end
section
variable {k : Type} [Field k] {P₀ : k[X][X]} {d e r c N : ℕ} {Q R : (Frozen k)[X][X]}
    {U : (Frozen k)[X]} {X₀ F : k[X]} {A B : MvPolynomial (Fin 4) k}
    {ι : Type*} {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}
open scoped Classical
variable {E D : (Frozen k)[X][X]} {σ τ:Frozen k→+*Frozen k}
set_option maxHeartbeats 1900000
set_option maxRecDepth 24000
theorem protected_tile [Infinite k] [CharP k 2130706433] (N : ℕ)
    (hp : (fixedPlane k P₀).natDegree=5)
    (hsplit : fixedPlane k P₀=Q*R) (hqd : Q.natDegree=3)
    (hj : ¬centralCubic Q)
    (hQ : Q∣angular k A B 5) (ha : (polar k A).natDegree≤6)
    (h : MvPolynomial.degreeOf 2 A ≤ 1) (hb : MvPolynomial.degreeOf 2 B ≤ 1)
    (hB : polar k B=C U*fixedPlane k P₀)
    (hn : IsRelPrime R (angular k A B 5))
    (hr : IsRelPrime (polar k A) (polar k B))
    (hk : IsRelPrime (fixedPlane k P₀) (fixedPlane k P₀).derivative)
    (hx : X₀≠0) (hU : U≠0)
    (hH : 6*N≤ altitude N (law A B))
    (hwA : weighted (polar k A) N (altitude N (law A B))) (hw : weighted (polar k B) N (altitude N (law A B)-N))
    (hi : Set.InjOn site ↑I) (hs : I.card≤2*N)
    (hμ : ∀i∈I,μ i≤7)
    (hσ:∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) (hτ:∀x,τ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x)
    (hE : swing σ U (polar k A)=Q*E) (hD : swing τ U (polar k A)=Q*D)
    (hne : tile R E D≠0)
    (ht : ∀i∈I,MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B)) :
    let P := fixedPlane k P₀
    ∃ q : (Frozen k)[X], q≠0 ∧ q∣resultant P (polar k A) 5 6 ∧
      IsCoprime P.leadingCoeff q ∧ IsCoprime (resultant P P.derivative 5 4) q ∧
      IsCoprime U q ∧ IsCoprime (X₀.map (Aster71.Plane.Cramer.incl k)) q ∧
      tileBill I μ (altitude N (law A B)) N (min q.natDegree (2*N)) := by
  have hpn := ne_zero_of_natDegree_gt (by omega : 0<(fixedPlane k P₀).natDegree)
  have hp' := hpn
  rw [hsplit] at hp'
  have hrd : R.natDegree=2 := by
    have h₀ := hp
    rw [hsplit,natDegree_mul (left_ne_zero_of_mul hp') (right_ne_zero_of_mul hp'),hqd] at h₀
    omega
  obtain ⟨hf,_,hk'⟩ := simple_axis (by omega) hp (small_degree (by omega) (by omega)) hk
  have he' : ((2:ℕ):Frozen k)≠0 := small_degree (by omega) (by omega)
  have hks : IsRelPrime R R.derivative := by rw [hsplit] at hk;exact relay_simple hk
  obtain ⟨hfr,hdr,_⟩ := simple_axis (by omega) hrd he' hks
  have h₀ : Q∣fixedPlane k P₀ := by rw [hsplit]; exact dvd_mul_right Q R
  have h₁ : R∣fixedPlane k P₀ := by rw [hsplit]; exact dvd_mul_left R Q
  have h₂ : fixedPlane k P₀∣polar k B := by rw [hB];exact dvd_mul_left (fixedPlane k P₀) (C U)
  have hks' : IsRelPrime Q Q.derivative := by
    rw [hsplit,mul_comm Q R] at hk
    exact relay_simple hk
  have he₂ : ((2:ℕ):Frozen k)≠0 := small_degree Dp Dp
  have he₃ : ((3:ℕ):Frozen k)≠0 := small_degree Dp Dp
  obtain ⟨hfq,hdq,_⟩ := simple_axis (by decide : 2≤3) hqd he₃ hks'
  have hQA : IsRelPrime Q (polar k A) := fun _ h h' => hr h' (h.trans (h₀.trans h₂))
  have he₂' : (2:Frozen k)≠0 := by simpa using he₂
  have hr' : IsRelPrime R (polar k A) := fun _ h h' => hr h' (h.trans (h₁.trans h₂))
  have hr'' := Koala29.Contact.resultant_ne_of_isRelPrime (by omega : 0<R.natDegree) ha hr'
  rw [hrd] at hr''
  obtain ⟨F,G,rfl,hg⟩ := extract_constants U hU
  obtain ⟨q,hqn,hdiv,h₃,h₄,h₅,h₆,h₇⟩ := protected_part N (by omega) hp hpn hf hsplit
    hrd (by omega) hQ ha h hb hB hn hr'' hk' hx hU hi hs ht
  refine ⟨q,hqn,hdiv,h₃,h₄,h₅,h₆,?_⟩
  have hi' : Set.InjOn (fun i => Aster71.Plane.Cramer.incl k (site i)) ↑I :=
    fun _ ha _ hb hxy => hi ha hb ((Aster71.Plane.Cramer.incl k).injective hxy)
  have hc : gates I (fun i => Aster71.Plane.Cramer.incl k (site i)) (fun i => Aster71.Plane.Cramer.incl k (value i)) μ
      (polar k A) (polar k B) := fun i h => center_contact_pow (ht i h)
  rw [hB,hsplit] at hc hw
  rw [hsplit] at h₇
  have hu := scalar_places hU hi (fun i _ => hg _)
  rw [←natDegree_map (Aster71.Plane.Cramer.incl k) (p:=F)] at hu
  obtain ⟨L,hL,rfl⟩ := tile_trim hσ hfq hU hE
  obtain ⟨M,hM,rfl⟩ := tile_trim hτ hfq hU hD
  rw [tile_scale] at hne
  obtain ⟨hl,hW,hM₁⟩ := tile_normal N hσ ha hqd hB hL hfq.ne_zero ht
  obtain ⟨hm,hZ,hM₂⟩ := tile_normal N hτ ha hqd hB hM hfq.ne_zero ht
  have hv := tile_factor (B:=(polar k A).map (mapRingHom σ)) (R:=R)
    (H:=(polar k A).map (mapRingHom τ)) (A:=polar k A) (U:=G.map σ) (V:=G.map τ)
    hfq (right_ne_zero_of_mul hU) hL hM
  exact tile_budget hj hqd hrd hfq hfr ha hwA hQA he₃ he₂' hU hw hH hW hZ hl hm
    (right_ne_zero_of_mul hne) hv hdq hi' hμ (fun i _=>hg _) hc hM₁ hM₂ hu h₇

end
section
variable {K : Type} [Field K] {E D : (Polynomial K)[X]} {u w p t v : ℕ} {s : Bool}
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
def weaveRate (v : ℕ) := (v-3)*3+min v 3*v

theorem weave_result (he:E.natDegree≤3) (hm:Koala29.Contact.Syl.ordinary E v) (hd:Koala29.Contact.Syl.ordinary D v) :
    «X»^(weaveRate v)∣resultant E D 3 3 := by
  have h : C («X»^(v-3))∣E := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    by_cases hi : i≤3
    · exact (pow_dvd_pow _ (by omega : v-3≤v-i)).trans (hm i)
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    exact dvd_zero _
  obtain ⟨V,hV⟩ := h
  have ho : Koala29.Contact.Syl.ordinary V (min v 3) := by
    intro i
    by_cases hi:i< min v 3
    · have hh:=hm i
      rw [hV,coeff_C_mul,show v-i=(v-3)+(min v 3-i) by omega,pow_add] at hh
      exact (mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).mp hh
    rw [show min v 3-i=0 by omega,pow_zero]
    exact one_dvd _
  rw [weaveRate,hV,pow_add,resultant_C_mul_left,pow_mul]
  exact mul_dvd_mul_left _ (order_resultant (Nat.min_le_right _ _) ho hd)

def weaveFee (u:ℕ) := [0,0,6,26,54,94,142,188].getD u 0

def weaveV (s:Bool) (u w p t:ℕ) := if cordLive s u w p t then p+1 else p

private theorem weave_table (s b : Bool) :
    ∀u : Fin 8, ∀w : Fin 4, ∀p : Fin 3,
    cordV s w≤3 → (s=false → 1≤w.val) →
    (b=true → u.val≤w.val+p.val+1) →
    (s=true → b=true → u.val=w.val+p.val+1 → 1≤p.val ∧ p.val+1≤2) →
    let t := if b then 0 else max 1 (u.val-1-w.val-p.val)
    weaveFee u ≤ 10*floorDisc 3 w (cordV s w)+5*floorDisc 2 p (weaveV s u w p t)+
      6*weaveRate (u.val-w.val)+(28*t+(if cordLive s u w p t then 5 else 0)) := by
  cases s <;> cases b <;> decide +kernel

theorem weave_bound (hu : u≤7) (hw : w≤3)
    (hp : p≤2) (hk : cordV s w≤3) (hs : s=false → 1≤w) (ht : u-1≤t+(w+p))
    (hv : cordLive s u w p t → 1≤p ∧ p+1≤2) :
    weaveFee u ≤ 10*floorDisc 3 w (cordV s w)+5*floorDisc 2 p (weaveV s u w p t)+
      6*weaveRate (u-w)+(28*t+(if cordLive s u w p t then 5 else 0)) := by
  have h (b : Bool) := weave_table s b ⟨u,by omega⟩ ⟨w,by omega⟩ ⟨p,by omega⟩ hk hs
  dsimp only at h
  by_cases hz : t=0
  · subst t
    exact h true (fun _ => by omega) (fun a _ he => hv ⟨a,rfl,he⟩)
  have h₁ := h false (by simp) (by simp)
  simp only [weaveV,cordLive,Bool.false_eq_true,if_false,show max 1 (u-1-w-p)≠0 by omega,hz,
    false_and,and_false,Nat.add_zero] at h₁ ⊢
  exact h₁.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)

end
section
variable {K : Type} [Field K] {D Q E R A : (Polynomial K)[X]} {a b : K} {U G V : (Polynomial K)}
  {u:ℕ}
open scoped Classical
set_option maxHeartbeats 1900000
set_option maxRecDepth 22000
def weaveTest (Q R : (Polynomial K)[X]) (V:(Polynomial K)) :=
  (polarDisc 3 Q)^10*(polarDisc 2 R)^5*V^6

theorem weave_point (hu : u≤7)
    (hQ : Q.natDegree=3) (hR : R.natDegree=2)
    (hE : E.natDegree=3) (hD : D.natDegree≤3)
    (hq : Q.IsPrimitive) (hr : R.IsPrimitive)
    (he : ((3:ℕ):K)≠0) (he' : ((2:ℕ):K)≠0) (hU : U≠0)
    (hV : resultant E D 3 3=G^3*V) (hg : G.eval a≠0)
    (hB : Koala29.Contact.Syl.ordinary (moved a b (C U*(Q*R))) (u-1))
    (hc : 0<u → Koala29.Contact.Syl.ordinary (C «X»*moved a b A-«X»*moved a b (C U*(Q*R))) (u-1+2))
    (hₑ : Koala29.Contact.Syl.ordinary (moved a b (Q*E)) u) (hₓ : Koala29.Contact.Syl.ordinary (moved a b (Q*D)) u) :
    («X»-C a)^(weaveFee u-(28*U.rootMultiplicity a+
      (if boundPoint (Q*R) R U a b u then 5 else 0))) ∣ weaveTest Q R V := by
  obtain ⟨w,hw,hw'⟩ := pick_exact (moved_full a b hq)
  obtain ⟨p,hp,hp'⟩ := pick_exact (moved_full a b hr)
  rw [moved_natDegree,hQ] at hw'
  rw [moved_natDegree,hR] at hp'
  obtain ⟨s,hk,hk',hs,hk₁⟩ := cord_exact (e:=3) hw (prim_moved hq a b) (by rw [moved_natDegree,hQ])
  have hv := cord_live (by omega : R.natDegree≤3) hr hp hU hs (vertical_contact hc)
  have hfee' := vertical_contact hc
  rw [map_mul,moved_cast,map_mul] at hB hfee'
  have ht := exact_le (hw.mul hp) (ordinary_scalar hU hB)
  have h₁ : («X»-C a)^(floorDisc 3 w (cordV s w)) ∣ polarDisc 3 Q := by
    rw [←xd_taylor,←polarDisc_moved a b (e:=2) hQ he]
    exact floor_disc hw.low hk₁
  have h₂ : («X»-C a)^(floorDisc 2 p (weaveV s u w p (U.rootMultiplicity a))) ∣ polarDisc 2 R := by
    rw [←xd_taylor,←polarDisc_moved a b (e:=1) hR he']
    apply floor_disc hp.low
    unfold weaveV
    split
    · next h =>
        apply vertical_sharp (hs h.1)
        rw [show w+(p+1)=u by rw [h.2.2];omega]
        exact vertical_scalar hU hfee' h.2.1
    exact flat.mpr (ordinary_fiber hp.low)
  have h₃ : («X»-C a)^weaveRate (u-w) ∣ V := by
    rw [map_mul] at hₑ hₓ
    have hx := weave_result (by rw [moved_natDegree,hE]) (exact_cut hw hₑ) (exact_cut hw hₓ)
    have h₀:=moved_resultant (R:=E) a b hD
    rw [hE] at h₀
    rw [h₀,hV,taylor_mul] at hx
    rw [←xd_taylor]
    apply prime_X.pow_dvd_of_dvd_mul_left _ _ hx
    rw [X_dvd_iff,taylor_coeff_zero,eval_pow]
    exact pow_ne_zero _ hg
  have hfee := weave_bound hu hw' hp' hk hk' (by omega : u-1≤U.rootMultiplicity a+(w+p))
    (fun h => ⟨(hv h).1,by rw [←hR];exact (hv h).2.1⟩)
  have h₄ := mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd h₁ 10)
    (pow_dvd_pow_of_dvd h₂ 5)) (pow_dvd_pow_of_dvd h₃ 6)
  rw [←pow_mul,←pow_mul,←pow_mul,←pow_add,←pow_add,mul_comm (weaveRate ..),
    mul_comm (floorDisc 2 ..),mul_comm (floorDisc 3 ..)] at h₄
  apply dvd_trans _ h₄
  apply pow_dvd_pow
  by_cases h : cordLive s u w p (U.rootMultiplicity a)
  · rw [if_pos h] at hfee
    rw [if_pos (hv h).2.2]
    omega
  rw [if_neg h] at hfee
  omega

end
section
variable {K : Type} [Field K] {L E R Q A : (Polynomial K)[X]} {d N H x y z m : ℕ} {j : Bool} {U F G : (Polynomial K)}
variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
def weaveHeight (N x y v : ℕ) := 10 * (2*(3*N+2*x)) + 5*(1*(2*N+2*y)) + 6*v

theorem weave_total {D:(Polynomial K)[X]} {V:(Polynomial K)}
    (hQ : Q.natDegree=3) (hR : R.natDegree=2)
    (hE : E.natDegree=3) (hD : D.natDegree≤3)
    (hq : Q.IsPrimitive) (hr : R.IsPrimitive)
    (he : ((3:ℕ):K)≠0) (he' : ((2:ℕ):K)≠0) (hU : U≠0)
    (hw : weighted Q N (3*N+x)) (hw' : weighted R N (2*N+y))
    (hV : resultant E D 3 3=G^3*V) (hv : V≠0)
    (hdisc : polarDisc 3 Q≠0) (hd' : polarDisc 2 R≠0)
    (hi : Set.InjOn site ↑I) (hμ : ∀i∈I,μ i≤7) (hg:∀i∈I,G.eval (site i)≠0)
    (hc : gates I site value μ A (C U*(Q*R)))
    (hm : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*E)) (μ i))
    (hd : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*D)) (μ i)) :
    let J := I.filter fun i => boundPoint (Q*R) R U (site i) (value i) (μ i)
    (∑i∈I,weaveFee (μ i)) ≤ weaveHeight N x y V.natDegree+
      28*(∑i∈I,U.rootMultiplicity (site i))+5*J.card := by
  have hn : weaveTest Q R V≠0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hdisc) (pow_ne_zero _ hd')) (pow_ne_zero _ hv)
  let s (i : ι) := 28*U.rootMultiplicity (site i)
  let t (i : ι) := if boundPoint (Q*R) R U (site i) (value i) (μ i) then 5 else 0
  let f (i : ι) := weaveFee (μ i) - (s i+t i)
  have hh : (∑i∈I,f i) ≤ (weaveTest Q R V).natDegree :=
    charge_length hn hi (fun i h =>
      weave_point (hμ i h) hQ hR hE hD hq hr he he' hU hV (hg i h)
        (hc i h).2.1 (hc i h).2.2 (hm i h) (hd i h))
  rw [weaveTest,natDegree_mul (mul_ne_zero (pow_ne_zero _ hdisc) (pow_ne_zero _ hd'))
    (pow_ne_zero _ hv),natDegree_mul (pow_ne_zero _ hdisc) (pow_ne_zero _ hd'),
    natDegree_pow,natDegree_pow,natDegree_pow] at hh
  have h₆ : (polarDisc 3 Q).natDegree≤2*(3*N+2*x) := polarDisc_height (e:=2) hw
  have h₇ : (polarDisc 2 R).natDegree≤1*(2*N+2*y) := polarDisc_height (e:=1) hw'
  have htot : (∑i∈I,f i) ≤ weaveHeight N x y V.natDegree :=
    hh.trans (Nat.add_le_add
      (Nat.add_le_add (Nat.mul_le_mul_left _ h₆) (Nat.mul_le_mul_left _ h₇))
      (le_refl _))
  have hs : ∑ i∈I,s i = 28*(∑ i∈I,U.rootMultiplicity (site i)) := by
    rw [mul_sum]
  have ht : ∑ i∈I,t i = 5*(I.filter fun i =>
      boundPoint (Q*R) R U (site i) (value i) (μ i)).card := by
    unfold t
    rw [←sum_filter,sum_const,smul_eq_mul,mul_comm]
  dsimp only
  rw [← hs,← ht]
  refine le_trans ?_ (Nat.add_le_add_right (Nat.add_le_add_right htot _) _)
  rw [← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum fun i _ => by unfold f;omega

end
section
variable {K : Type} [Field K] {E D R Q A : (Polynomial K)[X]} {d N H x y z m : ℕ} {U F G : (Polynomial K)}
variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 26000
def weaveBill (I : Finset ι) (μ : ι→ℕ) (H N m : ℕ) :=
  (∑i∈I,weaveFee (μ i))+64*(6*N) ≤ 124*N+64*H+5*m

theorem weave_budget
    (hQ : Q.natDegree=3) (hR : R.natDegree=2)
    (hq : Q.IsPrimitive) (hr : R.IsPrimitive)
    (he : ((3:ℕ):K)≠0) (he' : ((2:ℕ):K)≠0) (hU : F*G≠0)
    (hB : weighted (C (F*G)*(Q*R)) N (H-N)) (hH : 6*N≤H)
    (hE : weighted (Q*E) N (H+G.natDegree)) (hD : weighted (Q*D) N (H+G.natDegree))
    (hl : E.natDegree=3) (hd : D.natDegree≤3)
    (hne : resultant E D 3 3≠0) (hdiv : G^3∣resultant E D 3 3) (hdisc : polarDisc 3 Q≠0) (hdR : polarDisc 2 R≠0)
    (hi : Set.InjOn site ↑I) (hμ : ∀i∈I,μ i≤7) (hg : ∀i∈I,G.eval (site i)≠0)
    (hc : gates I site value μ A (C (F*G)*(Q*R)))
    (hm : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*E)) (μ i))
    (hn : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*D)) (μ i))
    (hS : ∑i∈I,(F*G).rootMultiplicity (site i) ≤ F.natDegree)
    (hJ : (I.filter fun i =>
      boundPoint (Q*R) R (F*G) (site i) (value i) (μ i)).card ≤ m+2*G.natDegree) :
    weaveBill I μ H N m := by
  have hq₀ := hq.ne_zero
  have he₀ : E≠0 := by exact ne_zero_of_natDegree_gt (by omega : 0<E.natDegree)
  have hd₀ : D≠0 := by rintro rfl;simp [resultant_zero_right] at hne
  have hr₀ := hr.ne_zero
  obtain ⟨V,hV⟩ := hdiv
  rw [hV] at hne
  have h₄' := crest_weighted_iff.mpr hD
  rw [crest_mul hq₀ hd₀] at h₄'
  have h₁ := crest_weighted_iff.mpr hB
  have h₂ := crest_weighted_iff.mpr hE
  rw [crest_mul (C_ne_zero.mpr hU) (mul_ne_zero hq₀ hr₀),crest_mul hq₀ hr₀] at h₁
  rw [crest_mul hq₀ he₀] at h₂
  have h₃ := crest_scalar N hU
  rw [natDegree_mul (left_ne_zero_of_mul hU) (right_ne_zero_of_mul hU)] at h₃
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hq₀)
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hr₀)
  rw [hQ] at hx
  rw [hR] at hy
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hH
  have hw : weighted E N (3*N+(z+G.natDegree-x)) := crest_weighted_iff.mp (by omega)
  have hw' : weighted D N (3*N+(z+G.natDegree-x)) := crest_weighted_iff.mp (by omega)
  have ht := weave_total hQ hR hl hd hq hr he he' hU (crest_weighted_iff.mp hx.le)
    (crest_weighted_iff.mp hy.le) hV (right_ne_zero_of_mul hne) hdisc hdR hi hμ hg hc hm hn
  have hh := degree_resultant hw hw'
  rw [hV,natDegree_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne),natDegree_pow] at hh
  dsimp only [weaveHeight] at ht
  unfold weaveBill
  omega

end
section
variable {k : Type} [Field k] {P₀ : k[X][X]} {d e r c N : ℕ} {Q R : (Frozen k)[X][X]}
    {U : (Frozen k)[X]} {X₀ F : k[X]} {A B : MvPolynomial (Fin 4) k}
    {ι : Type*} {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}
open scoped Classical
variable {E D : (Frozen k)[X][X]} {σ τ:Frozen k→+*Frozen k}
set_option maxHeartbeats 1900000
set_option maxRecDepth 24000
theorem protected_weave [Infinite k] [CharP k 2130706433] (N : ℕ)
    (hp : (fixedPlane k P₀).natDegree=5)
    (hsplit : fixedPlane k P₀=Q*R) (hqd : Q.natDegree=3)
    (hQ : Q∣angular k A B 5) (ha : (polar k A).natDegree≤6)
    (h : MvPolynomial.degreeOf 2 A ≤ 1) (hb : MvPolynomial.degreeOf 2 B ≤ 1)
    (hB : polar k B=C U*fixedPlane k P₀)
    (hn : IsRelPrime R (angular k A B 5))
    (hr : IsRelPrime (polar k A) (polar k B))
    (hk : IsRelPrime (fixedPlane k P₀) (fixedPlane k P₀).derivative)
    (hx : X₀≠0) (hU : U≠0)
    (hH : 6*N≤ altitude N (law A B))
    (hwA : weighted (polar k A) N (altitude N (law A B))) (hw : weighted (polar k B) N (altitude N (law A B)-N))
    (hi : Set.InjOn site ↑I) (hs : I.card≤2*N)
    (hμ : ∀i∈I,μ i≤7)
    (hσ:∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) (hτ:∀x,τ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x)
    (hE : swing σ U (polar k A)=Q*E) (hD : swing τ U (polar k A)=Q*D)
    (he:E.natDegree=3) (hne : resultant E D 3 3≠0)
    (ht : ∀i∈I,MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B)) :
    let P := fixedPlane k P₀
    ∃ q : (Frozen k)[X], q≠0 ∧ q∣resultant P (polar k A) 5 6 ∧
      IsCoprime P.leadingCoeff q ∧ IsCoprime (resultant P P.derivative 5 4) q ∧
      IsCoprime U q ∧ IsCoprime (X₀.map (Aster71.Plane.Cramer.incl k)) q ∧
      weaveBill I μ (altitude N (law A B)) N (min q.natDegree (2*N)) := by
  have hpn := ne_zero_of_natDegree_gt (by omega : 0<(fixedPlane k P₀).natDegree)
  have hp' := hpn
  rw [hsplit] at hp'
  have hrd : R.natDegree=2 := by
    have h₀ := hp
    rw [hsplit,natDegree_mul (left_ne_zero_of_mul hp') (right_ne_zero_of_mul hp'),hqd] at h₀
    omega
  obtain ⟨hf,_,hk'⟩ := simple_axis (by omega) hp (small_degree (by omega) (by omega)) hk
  have he' : ((2:ℕ):Frozen k)≠0 := small_degree (by omega) (by omega)
  have hks : IsRelPrime R R.derivative := by rw [hsplit] at hk;exact relay_simple hk
  obtain ⟨hfr,hdr,_⟩ := simple_axis (by omega) hrd he' hks
  have h₀ : Q∣fixedPlane k P₀ := by rw [hsplit]; exact dvd_mul_right Q R
  have h₁ : R∣fixedPlane k P₀ := by rw [hsplit]; exact dvd_mul_left R Q
  have h₂ : fixedPlane k P₀∣polar k B := by rw [hB];exact dvd_mul_left (fixedPlane k P₀) (C U)
  have hks' : IsRelPrime Q Q.derivative := by
    rw [hsplit,mul_comm Q R] at hk
    exact relay_simple hk
  have he₂ : ((2:ℕ):Frozen k)≠0 := small_degree Dp Dp
  have he₃ : ((3:ℕ):Frozen k)≠0 := small_degree Dp Dp
  obtain ⟨hfq,hdq,_⟩ := simple_axis (by decide : 2≤3) hqd he₃ hks'
  have hQA : IsRelPrime Q (polar k A) := fun _ h h' => hr h' (h.trans (h₀.trans h₂))
  have he₂' : (2:Frozen k)≠0 := by simpa using he₂
  have hr' : IsRelPrime R (polar k A) := fun _ h h' => hr h' (h.trans (h₁.trans h₂))
  have hr'' := Koala29.Contact.resultant_ne_of_isRelPrime (by omega : 0<R.natDegree) ha hr'
  rw [hrd] at hr''
  obtain ⟨F,G,rfl,hg⟩ := extract_constants U hU
  obtain ⟨q,hqn,hdiv,h₃,h₄,h₅,h₆,h₇⟩ := protected_part N (by omega) hp hpn hf hsplit
    hrd (by omega) hQ ha h hb hB hn hr'' hk' hx hU hi hs ht
  refine ⟨q,hqn,hdiv,h₃,h₄,h₅,h₆,?_⟩
  have hi' : Set.InjOn (fun i => Aster71.Plane.Cramer.incl k (site i)) ↑I :=
    fun _ ha _ hb hxy => hi ha hb ((Aster71.Plane.Cramer.incl k).injective hxy)
  have hc : gates I (fun i => Aster71.Plane.Cramer.incl k (site i)) (fun i => Aster71.Plane.Cramer.incl k (value i)) μ
      (polar k A) (polar k B) := fun i h => center_contact_pow (ht i h)
  rw [hB,hsplit] at hc hw
  rw [hsplit] at h₇
  have hu := scalar_places hU hi (fun i _ => hg _)
  rw [←natDegree_map (Aster71.Plane.Cramer.incl k) (p:=F)] at hu
  obtain ⟨L,hL,rfl⟩ := tile_trim hσ hfq hU hE
  obtain ⟨M,hM,rfl⟩ := tile_trim hτ hfq hU hD
  rw [resultant_C_mul_left,resultant_C_mul_right] at hne
  rw [natDegree_C_mul (left_ne_zero_of_mul hU)] at he
  obtain ⟨hl,hW,hM₁⟩ := tile_normal N hσ ha hqd hB hL hfq.ne_zero ht
  obtain ⟨hm,hZ,hM₂⟩ := tile_normal N hτ ha hqd hB hM hfq.ne_zero ht
  have hv : Flux.Wedge (Q*L) (Q*M) G := by
    intro i j
    rw [←hL,←hM,swing,swing]
    simp only [coeff_sub,coeff_C_mul]
    set «Y»:=(polar k A).map (mapRingHom σ)
    set «Z»:=(polar k A).map (mapRingHom τ)
    refine ⟨G*tilePair «Y» «Z» i j-(G.map σ)*tilePair (polar k A) «Z» i j-
      (G.map τ)*tilePair «Y» (polar k A) i j,?_⟩
    unfold tilePair
    ring
  exact weave_budget hqd hrd hfq hfr he₃ he₂ hU hw hH hW hZ he hm
    (right_ne_zero_of_mul (right_ne_zero_of_mul hne))
    ((hv.strip hfq (right_ne_zero_of_mul hU)).result hl) hdq hdr hi' hμ
    (fun i _=>hg _) hc hM₁ hM₂ hu h₇

end
section
variable {K : Type} [Field K] {Q R A E D : (Polynomial K)[X]} {F G U V : (Polynomial K)}
    {q u w p t v N H x y : ℕ} {s : Bool} {a b:K}
    {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}
set_option maxHeartbeats 2800000
set_option maxRecDepth 25000
def surf (q v : ℕ) := (v-(7-q))*(7-q)+min v (7-q)*v

theorem surf_result (he:E.natDegree≤(7-q)) (hm:Koala29.Contact.Syl.ordinary E v) (hd:Koala29.Contact.Syl.ordinary D v) :
    «X»^(surf q v)∣resultant E D (7-q) (7-q) := by
  have h : C («X»^(v-(7-q)))∣E := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    by_cases hi : i≤(7-q)
    · exact (pow_dvd_pow _ (by omega : v-(7-q)≤v-i)).trans (hm i)
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    exact dvd_zero _
  obtain ⟨V,hV⟩ := h
  have ho : Koala29.Contact.Syl.ordinary V (min v (7-q)) := by
    intro i
    by_cases hi:i< min v (7-q)
    · have hh:=hm i
      rw [hV,coeff_C_mul,show v-i=(v-(7-q))+(min v (7-q)-i) by omega,pow_add] at hh
      exact (mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).mp hh
    rw [show min v (7-q)-i=0 by omega,pow_zero]
    exact one_dvd _
  rw [surf,hV,pow_add,resultant_C_mul_left,pow_mul]
  exact mul_dvd_mul_left _ (order_resultant (Nat.min_le_right _ _) ho hd)


def surfA (q:ℕ) := [0,0,17,5,3,2].getD q 0
def surfB (q:ℕ) := [0,0,2,1,1,0].getD q 0
def surfC (q:ℕ) := [0,0,4,3,3,3].getD q 0
def surfT (q:ℕ) := [0,0,20,12,10,6].getD q 0
def surfCap (q:ℕ) := [0,0,60,36,28,18].getD q 0
def surfMax (q:ℕ) := [0,0,194,110,93,58].getD q 0
def surfFee (q u:ℕ) := (match q with
  | 2=>[0,0,8,22,50,96,142,194]
  | 3=>[0,0,5,15,29,55,81,110]
  | 4=>[0,0,5,15,28,46,67,93]
  | _=>[0,0,4,9,17,29,42,58]).getD u 0
def surfP (u w p t:ℕ) := if t=0 ∧ u=w+p+1 then u else 0

set_option synthInstance.maxSize 4096
private theorem surf_table (s b:Bool) :
    ∀q:Fin 6,2≤q.val → ∀u:Fin 8, ∀w:Fin 6, ∀p:Fin 4,
    cordV s w≤q.val → p.val≤5-q.val → (s=false → 1≤w.val) →
    (b=true → u.val≤w.val+p.val+1) →
    (s=true → b=true → u.val=w.val+p.val+1 → 1≤p.val ∧ p.val+1≤5-q.val) →
    let t:=if b then 0 else max 1 (u.val-1-w.val-p.val)
    surfFee q u ≤ surfA q*floorDisc q w (cordV s w)+
      surfB q*floorDisc 5 (w.val+p.val) (surfP u w p t)+
      surfC q*surf q (u.val-w.val)+surfT q*t := by
  cases s <;> cases b <;> decide +kernel

theorem surf_bound (hl:2≤q) (hu:q≤5) (hd:u≤7)
    (hw:cordV s w≤q) (hp:p≤5-q) (hs:s=false → 1≤w)
    (ht:u-1≤t+(w+p)) (hv:s=true → t=0 → u=w+p+1 → 1≤p ∧ p+1≤5-q) :
    surfFee q u ≤ surfA q*floorDisc q w (cordV s w)+
      surfB q*floorDisc 5 (w+p) (surfP u w p t)+
      surfC q*surf q (u-w)+surfT q*t := by
  have hw₁:w≤q := by unfold cordV at hw;split at hw <;>omega
  have h (b : Bool) := surf_table s b ⟨q,by omega⟩ hl ⟨u,by omega⟩ ⟨w,by omega⟩ ⟨p,by omega⟩ hw hp hs
  dsimp only at h
  by_cases hz : t=0
  · rw [hz]
    exact h true (fun _ => by omega) (fun a _ => hv a hz)
  have h₁ := h false (by simp) (by simp)
  simp only [surfP,Bool.false_eq_true,if_false,show max 1 (u-1-w-p)≠0 by omega,hz,
    false_and,and_false] at h₁ ⊢
  exact h₁.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)

end
section
set_option maxHeartbeats 2800000
set_option maxRecDepth 25000
section
set_option synthInstance.maxSize 4096
variable {K : Type} [Field K] {L Q R A E D : (Polynomial K)[X]} {F G U V : (Polynomial K)}
    {q e l j u w p t v N H x y : ℕ} {s : Bool} {a b:K}
    {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}

def swellT (l e:ℕ) := [0,2,2,5,8,3].getD (2*l+e) 0
def swellA (l e:ℕ) := [0,1,1,2,3,1].getD (2*l+e) 0
def swellB (l e:ℕ) := [0,0,0,2,3,1].getD (2*l+e) 0
def swellC (l e:ℕ) := [0,2,1,5,4,3].getD (2*l+e) 0
def swellMax (l e:ℕ) := [0,24,22,54,75,28].getD (2*l+e) 0
def swellCap (l e:ℕ) := [0,6,6,15,24,9].getD (2*l+e) 0
def swellFee (l e u:ℕ) := (match 2*l+e with
  | 1=>[0,0,2,4,8,13,18,24]
  | 2=>[0,0,1,3,7,11,16,22]
  | 3=>[0,0,4,9,17,27,40,54]
  | 4=>[0,0,4,10,22,37,54,75]
  | 5=>[0,0,2,5,9,14,20,28]
  | _=>[]).getD u 0

private theorem swell_tab (s b:Bool) :
    ∀l:Fin 3,∀e:Fin 3, 1≤e.val → l.val+e.val≤3 →
    ∀u:Fin 8,∀w:Fin 5,∀p:Fin 2,∀j:Fin 3,j.val≤l.val →
    cordV s w≤4 → (s=false → 1≤w.val) →
    (b=true → u.val≤w.val+p.val+1) →
    (s=true → b=true → u.val≤w.val+p.val) →
    let t:=if b then 0 else max 1 (u.val-1-w.val-p.val)
    swellFee l e u≤ swellA l e*floorDisc 4 w (cordV s w)+
      swellB l e*(j.val*(w.val+p.val))+
      swellC l e*surf (7-e.val) (u.val-(w.val+j.val))+swellT l e*t := by
  cases s <;> cases b <;> decide +kernel

theorem swell_bound (hlo:1≤e) (hhi:e≤2) (hll:l+e≤3) (hu:u≤7) (hw:w≤4)
    (hp:p≤1) (hj:j≤l) (hk:cordV s w≤4) (hs:s=false → 1≤w)
    (ht:u-1≤t+(w+p)) (hv:s=true → t=0 → u≤w+p) :
    swellFee l e u≤ swellA l e*floorDisc 4 w (cordV s w)+
      swellB l e*(j*(w+p))+
      swellC l e*surf (7-e) (u-(w+j))+swellT l e*t := by
  have h (b:Bool):=swell_tab s b ⟨l,by omega⟩ ⟨e,by omega⟩ hlo hll
    ⟨u,by omega⟩ ⟨w,by omega⟩ ⟨p,by omega⟩ ⟨j,by omega⟩ hj hk hs
  dsimp only at h
  by_cases hz : t=0
  · rw [hz]
    exact h true (fun _ => by omega) (fun a _ => hv a hz)
  have h₁ := h false (by simp) (by simp)
  simp only [Bool.false_eq_true,if_false] at h₁
  exact h₁.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)

end
section
set_option synthInstance.maxSize 4096
variable {K : Type} [Field K] {L Q R A E D : (Polynomial K)[X]} {F G U V : (Polynomial K)}
    {q e l j u w p t v N H x y : ℕ} {s : Bool} {a b:K}
    {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}


def swellTest (l e:ℕ) (Q R L:(Polynomial K)[X]) (V:(Polynomial K)) :=
  (polarDisc 4 Q)^(swellA l e)*(resultant L (Q*R) l 5)^(swellB l e)*V^(swellC l e)

theorem swell_point (hlo:1≤e) (hhi:e≤2) (hll:l+e≤3) (hd:u≤7)
    (hQ:Q.natDegree=4) (hR:R.natDegree=1) (hL:L.natDegree=l)
    (hE:E.natDegree=e) (hD:D.natDegree≤e)
    (hq:Q.IsPrimitive) (hr:R.IsPrimitive) (hl:L.IsPrimitive)
    (he:((4:ℕ):K)≠0) (hU:U≠0)
    (hV:resultant E D e e=G^e*V) (hg:G.eval a≠0)
    (hB:Koala29.Contact.Syl.ordinary (moved a b (C U*(Q*R))) (u-1))
    (hc:0<u → Koala29.Contact.Syl.ordinary (C «X»*moved a b A-«X»*moved a b (C U*(Q*R))) (u-1+2))
    (hₑ:Koala29.Contact.Syl.ordinary (moved a b (Q*L*E)) u) (hₓ:Koala29.Contact.Syl.ordinary (moved a b (Q*L*D)) u) :
    («X»-C a)^(swellFee l e u-swellT l e*U.rootMultiplicity a) ∣ swellTest l e Q R L V := by
  obtain ⟨j,hj,hj'⟩ := pick_exact (moved_full a b hl)
  rw [moved_natDegree,hL] at hj'
  obtain ⟨w,hw,hw'⟩ := pick_exact (moved_full a b hq)
  obtain ⟨p,hp,hp'⟩ := pick_exact (moved_full a b hr)
  rw [moved_natDegree,hQ] at hw'
  rw [moved_natDegree,hR] at hp'
  obtain ⟨s,hk,hk',hs,hk₁⟩ := cord_exact (e:=4) hw (prim_moved hq a b) (by rw [moved_natDegree,hQ])
  have hv := cord_live (by omega : R.natDegree≤3) hr hp hU hs (vertical_contact hc)
  have hfee' := vertical_contact hc
  rw [map_mul,moved_cast,map_mul] at hB hfee'
  have ht := exact_le (hw.mul hp) (ordinary_scalar hU hB)
  have h₁ : («X»-C a)^(floorDisc 4 w (cordV s w)) ∣ polarDisc 4 Q := by

    rw [←xd_taylor,←polarDisc_moved a b (e:=3) hQ he]
    exact floor_disc hw.low hk₁
  have hR' : (Q*R).natDegree=5 := by
    rw [natDegree_mul hq.ne_zero hr.ne_zero,hQ,hR]
  have h₂:(«X»-C a)^(j*(w+p))∣resultant L (Q*R) l 5:=by
    have hx:=moved_resultant (R:=L) a b hR'.le
    rw [hL] at hx
    rw [←xd_taylor,←hx,map_mul]
    exact order_resultant hj' hj.low (hw.mul hp).low
  have h₃:(«X»-C a)^surf (7-e) (u-(w+j)) ∣ V := by
    rw [map_mul,map_mul] at hₑ hₓ
    have hx:=surf_result (q:=7-e) (by rw [moved_natDegree,hE];omega)
      (exact_cut (hw.mul hj) hₑ) (exact_cut (hw.mul hj) hₓ)
    have h₀:=moved_resultant (R:=E) a b hD
    rw [hE] at h₀
    rw [show 7-(7-e)=e by omega,h₀,hV,taylor_mul] at hx
    rw [←xd_taylor]
    apply prime_X.pow_dvd_of_dvd_mul_left _ _ hx
    rw [X_dvd_iff,taylor_coeff_zero,eval_pow]
    exact pow_ne_zero _ hg
  have hfee:=swell_bound hlo hhi hll hd hw' hp' hj' hk hk'
    (by omega:u-1≤U.rootMultiplicity a+(w+p)) (by
      intro hs ht₀
      by_contra! hn
      have:=hv ⟨hs,ht₀,by omega⟩
      omega)
  have h₄ := mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd h₁ (swellA l e))
    (pow_dvd_pow_of_dvd h₂ (swellB l e))) (pow_dvd_pow_of_dvd h₃ (swellC l e))
  rw [←pow_mul,←pow_mul,←pow_mul,←pow_add,←pow_add,mul_comm (surf ..),
    mul_comm (j*(w+p)),mul_comm (floorDisc 4 ..)] at h₄
  apply dvd_trans _ h₄
  apply pow_dvd_pow
  omega

end
section
set_option synthInstance.maxSize 4096
variable {K : Type} [Field K] {L Q R A E D : (Polynomial K)[X]} {F G U V : (Polynomial K)}
    {q e l j u w p t v N H x y : ℕ} {s : Bool} {a b:K}
    {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}


def swellHeight (l e N x y r v:ℕ) :=
  swellA l e*(3*(4*N+2*x)) + swellB l e*(l*(5*N+(x+y))+5*r) + swellC l e*v

theorem swell_total {r:ℕ} (hlo:1≤e) (hhi:e≤2) (hll:l+e≤3)
    (hQ:Q.natDegree=4) (hR:R.natDegree=1) (hL:L.natDegree=l)
    (hE:E.natDegree=e) (hD:D.natDegree≤e)
    (hq:Q.IsPrimitive) (hr:R.IsPrimitive) (hL':L.IsPrimitive)
    (he:((4:ℕ):K)≠0) (hU:U≠0)
    (hw:weighted Q N (4*N+x)) (hw':weighted (Q*R) N (5*N+(x+y)))
    (hwL:weighted L N (l*N+r)) (hV:resultant E D e e=G^e*V) (hv:V≠0)
    (hdisc:polarDisc 4 Q≠0) (hd':resultant L (Q*R) l 5≠0)
    (hi:Set.InjOn site ↑I) (hμ:∀i∈I,μ i≤7) (hg:∀i∈I,G.eval (site i)≠0)
    (hc:gates I site value μ A (C U*(Q*R)))
    (hm:∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*L*E)) (μ i))
    (hd:∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*L*D)) (μ i)) :
    (∑i∈I,swellFee l e (μ i)) ≤ swellHeight l e N x y r V.natDegree+
      swellT l e*(∑i∈I,U.rootMultiplicity (site i)) := by
  have hn : swellTest l e Q R L V≠0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hdisc) (pow_ne_zero _ hd')) (pow_ne_zero _ hv)
  let s (i:ι):=swellT l e*U.rootMultiplicity (site i)
  let f (i:ι):=swellFee l e (μ i)-s i
  have hh : (∑i∈I,f i) ≤ (swellTest l e Q R L V).natDegree :=
    charge_length hn hi (fun i h =>
      swell_point hlo hhi hll (hμ i h) hQ hR hL hE hD hq hr hL' he hU hV (hg i h)
        (hc i h).2.1 (hc i h).2.2 (hm i h) (hd i h))
  rw [swellTest,natDegree_mul (mul_ne_zero (pow_ne_zero _ hdisc) (pow_ne_zero _ hd'))
    (pow_ne_zero _ hv),natDegree_mul (pow_ne_zero _ hdisc) (pow_ne_zero _ hd'),
    natDegree_pow,natDegree_pow,natDegree_pow] at hh
  have h₆:(polarDisc 4 Q).natDegree≤3*(4*N+2*x):=polarDisc_height (e:=3) hw
  have h₇:=degree_resultant hwL hw'
  have htot : (∑i∈I,f i) ≤ swellHeight l e N x y r V.natDegree :=
    hh.trans (Nat.add_le_add
      (Nat.add_le_add (Nat.mul_le_mul_left _ h₆) (Nat.mul_le_mul_left _ h₇)) (le_refl _))
  have hs : ∑ i∈I,s i = swellT l e*(∑i∈I,U.rootMultiplicity (site i)) := by
    rw [mul_sum]
  rw [← hs]
  refine le_trans ?_ (Nat.add_le_add_right htot _)
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => by unfold f;omega


end
section
set_option synthInstance.maxSize 4096
variable {K : Type} [Field K] {L Q R A E D : (Polynomial K)[X]} {F G U V : (Polynomial K)}
    {q e l j u w p t v N H x y : ℕ} {s : Bool} {a b:K}
    {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}


def swellBill (l e:ℕ) (I:Finset ι) (μ:ι→ℕ) (H N:ℕ) :=
  (∑i∈I,swellFee l e (μ i))+swellCap l e*(7*N) ≤ swellMax l e*N+swellCap l e*H

private theorem swell_ledger {a f c z r v m:ℕ} (hlo:1≤e) (hhi:e≤2) (hll:l+e≤3)
    (h:x+y+f+c≤z+N) (hv:e*N+x+l*N+r≤3*N+z+c) (hp:m≤f)
    (hr:v+e*c+e*e*N ≤ 2*e*(e*N+(3*N+z+c-(e*N+x+l*N+r))))
    (ht:a≤ swellHeight l e N x y r v+swellT l e*m) :
    a+swellCap l e*(7*N)≤ swellMax l e*N+swellCap l e*(7*N+z) := by
  have h':l≤2:=by omega
  interval_cases l <;> interval_cases e <;>
    norm_num [swellHeight,swellA,swellB,swellC,swellT,swellCap,swellMax] at hv hr ht ⊢ <;> omega

theorem swell_budget (hlo:1≤e) (hhi:e≤2) (hll:l+e≤3)
    (hQ:Q.natDegree=4) (hR:R.natDegree=1) (hL:L.natDegree=l)
    (hq:Q.IsPrimitive) (hr:R.IsPrimitive) (hL':L.IsPrimitive)
    (he:((4:ℕ):K)≠0) (hU:F*G≠0)
    (hB : weighted (C (F*G)*(Q*R)) N (H-N)) (hH : 7*N≤H)
    (hE : weighted (Q*L*E) N (H+G.natDegree)) (hD : weighted (Q*L*D) N (H+G.natDegree))
    (hl : E.natDegree=e) (hd : D.natDegree≤e)
    (hne : resultant E D e e≠0) (hdiv : G^e∣resultant E D e e)
    (hdisc:polarDisc 4 Q≠0) (hdR:resultant L (Q*R) l 5≠0)
    (hi:Set.InjOn site ↑I) (hμ:∀i∈I,μ i≤7) (hg:∀i∈I,G.eval (site i)≠0)
    (hc : gates I site value μ A (C (F*G)*(Q*R)))
    (hm : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*L*E)) (μ i))
    (hn : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*L*D)) (μ i))
    (hS : ∑i∈I,(F*G).rootMultiplicity (site i) ≤ F.natDegree) :
    swellBill l e I μ H N := by
  have hq₀ := hq.ne_zero
  have he₀ : E≠0 := by exact ne_zero_of_natDegree_gt (by omega : 0<E.natDegree)
  have hd₀ : D≠0 := by rintro rfl;simp [resultant_zero_right,show e≠0 by omega] at hne
  have hr₀ := hr.ne_zero
  obtain ⟨V,hV⟩ := hdiv
  rw [hV] at hne
  have h₄' := crest_weighted_iff.mpr hD
  rw [crest_mul (mul_ne_zero hq₀ hL'.ne_zero) hd₀,crest_mul hq₀ hL'.ne_zero] at h₄'
  have h₁ := crest_weighted_iff.mpr hB
  have h₂ := crest_weighted_iff.mpr hE
  rw [crest_mul (C_ne_zero.mpr hU) (mul_ne_zero hq₀ hr₀),crest_mul hq₀ hr₀] at h₁
  rw [crest_mul (mul_ne_zero hq₀ hL'.ne_zero) he₀,crest_mul hq₀ hL'.ne_zero] at h₂
  have h₃ := crest_scalar N hU
  rw [natDegree_mul (left_ne_zero_of_mul hU) (right_ne_zero_of_mul hU)] at h₃
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hq₀)
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hr₀)
  rw [hQ] at hx
  rw [hR] at hy
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hH


  obtain ⟨r,hr'⟩:=Nat.exists_eq_add_of_le (crest_floor (N:=N) hL'.ne_zero)
  rw [hL] at hr'
  have ho:=crest_floor (N:=N) he₀
  rw [hl] at ho
  let m:=3*N+z+G.natDegree-(e*N+x+l*N+r)
  have hw : weighted E N (e*N+m) := crest_weighted_iff.mp (by unfold m;omega)
  have hw' : weighted D N (e*N+m) := crest_weighted_iff.mp (by unfold m;omega)
  have hp : weighted (Q*R) N (5*N+(x+y)) := crest_weighted_iff.mp (by
    rw [crest_mul hq₀ hr₀];omega)
  have ht:=swell_total hlo hhi hll hQ hR hL hl hd hq hr hL' he hU
    (crest_weighted_iff.mp hx.le) hp (crest_weighted_iff.mp hr'.le)
    hV (right_ne_zero_of_mul hne) hdisc hdR hi hμ hg hc hm hn
  have hh := degree_resultant hw hw'
  rw [hV,natDegree_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne),natDegree_pow] at hh
  unfold swellBill
  rw [hz]
  refine swell_ledger (c:=G.natDegree) (z:=z) hlo hhi hll (by omega) (by omega) hS ?_ ht
  unfold m at hh
  convert Nat.add_le_add_right hh (e*e*N) using 1 <;> ring

end
end
section
open scoped Classical
variable {K : Type} [Field K] {Q R A E D : (Polynomial K)[X]} {F G U V : (Polynomial K)}
    {q u w p t v N H x y : ℕ} {s : Bool} {a b:K}
    {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}
set_option maxHeartbeats 2800000
set_option maxRecDepth 25000
section
def surfTest (q:ℕ) (Q R:(Polynomial K)[X]) (V:(Polynomial K)) :=
  (polarDisc q Q)^(surfA q)*(polarDisc 5 (Q*R))^(surfB q)*V^(surfC q)

theorem surf_point (hl:2≤q) (hu:q≤5) (hd:u≤7)
    (hQ:Q.natDegree=q) (hR:R.natDegree=5-q)
    (hE:E.natDegree=7-q) (hD:D.natDegree≤7-q)
    (hq:Q.IsPrimitive) (hr:R.IsPrimitive)
    (he:(q:K)≠0) (he':((5:ℕ):K)≠0) (hU:U≠0)
    (hV:resultant E D (7-q) (7-q)=G^(7-q)*V) (hg:G.eval a≠0)
    (hB:Koala29.Contact.Syl.ordinary (moved a b (C U*(Q*R))) (u-1))
    (hc:0<u → Koala29.Contact.Syl.ordinary (C «X»*moved a b A-«X»*moved a b (C U*(Q*R))) (u-1+2))
    (hₑ:Koala29.Contact.Syl.ordinary (moved a b (Q*E)) u) (hₓ:Koala29.Contact.Syl.ordinary (moved a b (Q*D)) u) :
    («X»-C a)^(surfFee q u-surfT q*U.rootMultiplicity a) ∣ surfTest q Q R V := by
  obtain ⟨w,hw,hw'⟩ := pick_exact (moved_full a b hq)
  obtain ⟨p,hp,hp'⟩ := pick_exact (moved_full a b hr)
  rw [moved_natDegree,hQ] at hw'
  rw [moved_natDegree,hR] at hp'
  obtain ⟨s,hk,hk',hs,hk₁⟩ := cord_exact (e:=q) hw (prim_moved hq a b) (by rw [moved_natDegree,hQ])
  have hv := cord_live (by omega : R.natDegree≤3) hr hp hU hs (vertical_contact hc)
  have hfee' := vertical_contact hc
  rw [map_mul,moved_cast,map_mul] at hB hfee'
  have ht := exact_le (hw.mul hp) (ordinary_scalar hU hB)
  have h₁ : («X»-C a)^(floorDisc q w (cordV s w)) ∣ polarDisc q Q := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega:q≠0)
    rw [←xd_taylor,←polarDisc_moved a b (e:=m) hQ he]
    exact floor_disc hw.low hk₁
  have hR' : (Q*R).natDegree=5 := by
    rw [natDegree_mul hq.ne_zero hr.ne_zero,hQ,hR]
    omega
  have h₂ : («X»-C a)^(floorDisc 5 (w+p) (surfP u w p (U.rootMultiplicity a))) ∣
      polarDisc 5 (Q*R) := by
    rw [←xd_taylor,←polarDisc_moved a b (e:=4) hR' he',map_mul]
    apply floor_disc (hw.mul hp).low
    unfold surfP
    split
    · next h => exact vertical_scalar hU hfee' h.1
    intro i hi;omega
  have h₃ : («X»-C a)^surf q (u-w) ∣ V := by
    rw [map_mul] at hₑ hₓ
    have hx := surf_result (q:=q) (by rw [moved_natDegree,hE]) (exact_cut hw hₑ) (exact_cut hw hₓ)
    have h₀:=moved_resultant (R:=E) a b hD
    rw [hE] at h₀
    rw [h₀,hV,taylor_mul] at hx
    rw [←xd_taylor]
    apply prime_X.pow_dvd_of_dvd_mul_left _ _ hx
    rw [X_dvd_iff,taylor_coeff_zero,eval_pow]
    exact pow_ne_zero _ hg
  have hfee := surf_bound hl hu hd hk hp' hk' (by omega : u-1≤U.rootMultiplicity a+(w+p))
    (fun h₁ h₂ h₃ => ⟨(hv ⟨h₁,h₂,h₃⟩).1,by rw [←hR];exact (hv ⟨h₁,h₂,h₃⟩).2.1⟩)
  have h₄ := mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd h₁ (surfA q))
    (pow_dvd_pow_of_dvd h₂ (surfB q))) (pow_dvd_pow_of_dvd h₃ (surfC q))
  rw [←pow_mul,←pow_mul,←pow_mul,←pow_add,←pow_add,mul_comm (surf ..),
    mul_comm (floorDisc 5 ..),mul_comm (floorDisc q ..)] at h₄
  apply dvd_trans _ h₄
  apply pow_dvd_pow
  omega

end
section
def surfHeight (q N x y v:ℕ) :=
  surfA q*((q-1)*(q*N+2*x)) + surfB q*(4*(5*N+2*(x+y))) + surfC q*v

theorem surf_total (hl:2≤q) (hu:q≤5)
    (hQ:Q.natDegree=q) (hR:R.natDegree=5-q)
    (hE:E.natDegree=7-q) (hD:D.natDegree≤7-q)
    (hq:Q.IsPrimitive) (hr:R.IsPrimitive)
    (he:(q:K)≠0) (he':((5:ℕ):K)≠0) (hU:U≠0)
    (hw:weighted Q N (q*N+x)) (hw':weighted (Q*R) N (5*N+(x+y)))
    (hV:resultant E D (7-q) (7-q)=G^(7-q)*V) (hv:V≠0)
    (hdisc:polarDisc q Q≠0) (hd':polarDisc 5 (Q*R)≠0)
    (hi:Set.InjOn site ↑I) (hμ:∀i∈I,μ i≤7) (hg:∀i∈I,G.eval (site i)≠0)
    (hc:gates I site value μ A (C U*(Q*R)))
    (hm:∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*E)) (μ i))
    (hd:∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*D)) (μ i)) :
    (∑i∈I,surfFee q (μ i)) ≤ surfHeight q N x y V.natDegree+
      surfT q*(∑i∈I,U.rootMultiplicity (site i)) := by
  have hn : surfTest q Q R V≠0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hdisc) (pow_ne_zero _ hd')) (pow_ne_zero _ hv)
  let s (i:ι):=surfT q*U.rootMultiplicity (site i)
  let f (i:ι):=surfFee q (μ i)-s i
  have hh : (∑i∈I,f i) ≤ (surfTest q Q R V).natDegree :=
    charge_length hn hi (fun i h =>
      surf_point hl hu (hμ i h) hQ hR hE hD hq hr he he' hU hV (hg i h)
        (hc i h).2.1 (hc i h).2.2 (hm i h) (hd i h))
  rw [surfTest,natDegree_mul (mul_ne_zero (pow_ne_zero _ hdisc) (pow_ne_zero _ hd'))
    (pow_ne_zero _ hv),natDegree_mul (pow_ne_zero _ hdisc) (pow_ne_zero _ hd'),
    natDegree_pow,natDegree_pow,natDegree_pow] at hh
  have h₆ : (polarDisc q Q).natDegree≤(q-1)*(q*N+2*x) := by
    obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega:q≠0)
    exact polarDisc_height (e:=e) hw
  have h₇ : (polarDisc 5 (Q*R)).natDegree≤4*(5*N+2*(x+y)) := polarDisc_height (e:=4) hw'
  have htot : (∑i∈I,f i) ≤ surfHeight q N x y V.natDegree :=
    hh.trans (Nat.add_le_add
      (Nat.add_le_add (Nat.mul_le_mul_left _ h₆) (Nat.mul_le_mul_left _ h₇)) (le_refl _))
  have hs : ∑ i∈I,s i = surfT q*(∑i∈I,U.rootMultiplicity (site i)) := by
    rw [mul_sum]
  rw [← hs]
  refine le_trans ?_ (Nat.add_le_add_right htot _)
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => by unfold f;omega

end
section
def surfBill (q:ℕ) (I:Finset ι) (μ:ι→ℕ) (H N:ℕ) :=
  (∑i∈I,surfFee q (μ i))+surfCap q*(7*N) ≤ surfMax q*N+surfCap q*H

private theorem surf_ledger {a f c z l r:ℕ} (hl:2≤q) (hu:q≤5)
    (h:x+y+f+c≤z+N) (hv:x≤z+c) (hp:r≤f)
    (hr:l+(7-q)*c+(7-q)*(7-q)*N ≤ 2*(7-q)*((7-q)*N+(z+c-x)))
    (ht:a≤ surfHeight q N x y l+surfT q*r) :
    a+surfCap q*(7*N)≤ surfMax q*N+surfCap q*(7*N+z) := by
  interval_cases q <;> norm_num [surfHeight,surfA,surfB,surfC,surfT,surfCap,surfMax] at hr ht ⊢ <;> omega

theorem surf_budget (hlo:2≤q) (hu:q≤5)
    (hQ:Q.natDegree=q) (hR:R.natDegree=5-q)
    (hq:Q.IsPrimitive) (hr:R.IsPrimitive)
    (he:(q:K)≠0) (he':((5:ℕ):K)≠0) (hU:F*G≠0)
    (hB : weighted (C (F*G)*(Q*R)) N (H-N)) (hH : 7*N≤H)
    (hE : weighted (Q*E) N (H+G.natDegree)) (hD : weighted (Q*D) N (H+G.natDegree))
    (hl : E.natDegree=7-q) (hd : D.natDegree≤7-q)
    (hne : resultant E D (7-q) (7-q)≠0) (hdiv : G^(7-q)∣resultant E D (7-q) (7-q))
    (hdisc:polarDisc q Q≠0) (hdR:polarDisc 5 (Q*R)≠0)
    (hi:Set.InjOn site ↑I) (hμ:∀i∈I,μ i≤7) (hg:∀i∈I,G.eval (site i)≠0)
    (hc : gates I site value μ A (C (F*G)*(Q*R)))
    (hm : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*E)) (μ i))
    (hn : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*D)) (μ i))
    (hS : ∑i∈I,(F*G).rootMultiplicity (site i) ≤ F.natDegree) :
    surfBill q I μ H N := by
  have hq₀ := hq.ne_zero
  have he₀ : E≠0 := by exact ne_zero_of_natDegree_gt (by omega : 0<E.natDegree)
  have hd₀ : D≠0 := by rintro rfl;simp [resultant_zero_right,show 7-q≠0 by omega] at hne
  have hr₀ := hr.ne_zero
  obtain ⟨V,hV⟩ := hdiv
  rw [hV] at hne
  have h₄' := crest_weighted_iff.mpr hD
  rw [crest_mul hq₀ hd₀] at h₄'
  have h₁ := crest_weighted_iff.mpr hB
  have h₂ := crest_weighted_iff.mpr hE
  rw [crest_mul (C_ne_zero.mpr hU) (mul_ne_zero hq₀ hr₀),crest_mul hq₀ hr₀] at h₁
  rw [crest_mul hq₀ he₀] at h₂
  have h₃ := crest_scalar N hU
  rw [natDegree_mul (left_ne_zero_of_mul hU) (right_ne_zero_of_mul hU)] at h₃
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hq₀)
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hr₀)
  rw [hQ] at hx
  rw [hR] at hy
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hH

  have hqn : q*N+(7-q)*N=7*N := by rw [←add_mul,show q+(7-q)=7 by omega]
  have hqr : q*N+(5-q)*N=5*N := by rw [←add_mul,show q+(5-q)=5 by omega]
  have ho:=crest_floor (N:=N) he₀
  rw [hl] at ho
  have hw : weighted E N ((7-q)*N+(z+G.natDegree-x)) := crest_weighted_iff.mp (by omega)
  have hw' : weighted D N ((7-q)*N+(z+G.natDegree-x)) := crest_weighted_iff.mp (by omega)
  have hp : weighted (Q*R) N (5*N+(x+y)) := crest_weighted_iff.mp (by
    rw [crest_mul hq₀ hr₀];omega)
  have ht := surf_total hlo hu hQ hR hl hd hq hr he he' hU (crest_weighted_iff.mp hx.le)
    hp hV (right_ne_zero_of_mul hne) hdisc hdR hi hμ hg hc hm hn
  have hh := degree_resultant hw hw'
  rw [hV,natDegree_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne),natDegree_pow] at hh
  unfold surfBill
  rw [hz]
  refine surf_ledger (c:=G.natDegree) (z:=z) hlo hu (by omega) (by omega) hS ?_ ht
  convert Nat.add_le_add_right hh ((7-q)*(7-q)*N) using 1 <;> ring

end
end
end Aster71.Plane.Cramer.Tensor
end
noncomputable section
namespace Aster71.Plane.Cramer.Flux
set_option backward.isDefEq.respectTransparency true
open Polynomial Finset Tensor Koala29.Contact.Syl Tensor.Segre.Wake
open scoped Classical
variable {K:Type} [Field K] {R:Type} [CommRing R]
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000
section
namespace Turning

variable {P Q:(Polynomial K)[X]} {e i j u t w n:ℕ}

theorem readyRes {U:(Polynomial K)} (σ:K→+*K)
    (hp:P.IsPrimitive) (hd:P.natDegree=0)
    (hr:resultant (C U*Q) ((C U*Q).map (mapRingHom σ)) 5 5≠0) :
    resultant (C U*(P*Q)) ((C U*(P*Q)).map (mapRingHom σ)) 5 5≠0 := by
  obtain ⟨d,hd',rfl⟩:=primitive_zero hp hd
  rw [mul_left_comm (C U) (C d),Polynomial.map_mul,Polynomial.map_C,
      resultant_C_mul_left,resultant_C_mul_right]
  exact mul_ne_zero (pow_ne_zero _ hd'.ne_zero)
    (mul_ne_zero (pow_ne_zero _ (hd'.map (mapRingHom σ)).ne_zero) hr)

variable {k:Type} [Field k] [Infinite k] {B:Form4 k}
    {T:Fin 4→Fin 4→k[X]} {U:Flux.R k}
    {H G:(Flux.R k)[X]}

theorem choose_pair (hp:Plucker B T w)
    (hb:MvPolynomial.degreeOf 2 B≤1 ∧ MvPolynomial.degreeOf 3 B≤1)
    (I:Finset k) (hf:Flux.Fresh B G U)
    (hh:H.IsPrimitive) (hg:G.IsPrimitive) (hh':H.natDegree=0)
    (hg':G.natDegree=5) (he:polar k B=C U*(H*G)) :
    ∃ (W:Flux.R k) (σ:Frozen k→+*Frozen k), (∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) ∧
      w≤W.natDegree ∧ (∀x∈I,W.eval (Aster71.Plane.Cramer.incl k x)≠0) ∧
      Wedge (polar k B) ((polar k B).map (mapRingHom σ)) W ∧
      IsRelPrime G (G.map (mapRingHom σ)) ∧
      resultant (polar k B) ((polar k B).map (mapRingHom σ)) 5 5≠0 := by
  obtain ⟨W,σ,hσ,_,hd,hI,h₁,h₂⟩:=hp.pair I hb
  have hn:=hf σ hσ h₂
  rw [hg'] at hn
  refine ⟨W,σ,hσ,hd,hI,h₁,blade_free σ hg hg' hn,?_⟩
  rw [he]
  exact readyRes σ hh hh' hn

end Turning
end
section
namespace Turning

variable {P Q:(Polynomial K)[X]} {e i j u t w n:ℕ}

variable {x y:K}

theorem crown_match (x y:K) (hp:P.natDegree≤5) (hq:Q.natDegree≤5)
    (hr:P.coeff 5*Q.coeff 4-P.coeff 4*Q.coeff 5=0) :
    crown (moved x y P) 5*crown (moved x y Q) 4-
      crown (moved x y P) 4*crown (moved x y Q) 5=0 := by
  have hd:(C (P.coeff 5)*Q-C (Q.coeff 5)*P).natDegree≤3 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [coeff_sub,coeff_C_mul,coeff_C_mul]
    rcases (show n=4∨n=5∨5<n by omega) with rfl|rfl|h
    · rwa [mul_comm (Q.coeff 5)]
    · rw [mul_comm,sub_self]
    rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt h),
      coeff_eq_zero_of_natDegree_lt (hq.trans_lt h),mul_zero,mul_zero,sub_zero]
  have hc:=coeff_eq_zero_of_natDegree_lt (show (moved x y (C (P.coeff 5)*Q-
      C (Q.coeff 5)*P)).natDegree<4 by rw [moved_natDegree];omega)
  rw [map_sub,map_mul,map_mul,moved_cast,moved_cast,coeff_sub,coeff_C_mul,coeff_C_mul] at hc
  have hf:=congrArg (fun p:(Polynomial K)=>p.coeff 0) hc
  simp only [coeff_zero_eq_eval_zero,eval_mul,eval_sub,eval_zero] at hf
  simp only [←coeff_zero_eq_eval_zero,taylor_coeff_zero] at hf
  rw [Segre.Frame.crown_end x y hp,Segre.Frame.crown_end x y hq,mul_comm _ ((Q.coeff 5).eval x)]
  exact hf

theorem aligned_order (hp:P.natDegree≤5) (hq:Q.natDegree≤5)
    (h₁:Aster71.Plane.Cramer.Tensor.Segre.Wake.Heavy P 4) (h₂:Aster71.Plane.Cramer.Tensor.Segre.Wake.Heavy Q 4) (hc:crown P 4≠0)
    (hm:crown P 5*crown Q 4-crown P 4*crown Q 5=0) :
    (Polynomial.X:(Polynomial K))^11 ∣ resultant P Q 5 5 := by
  let c:=-(crown Q 4)/crown P 4
  have hc':crown Q 4+c*crown P 4=0:=by
    rw [div_mul_cancel₀ _ hc,add_neg_cancel]
  have hs':crown Q 5+c*crown P 5=0:=by
    apply mul_right_cancel₀ hc
    linear_combination crown P 5*hc'-hm
  rw [←resultant_add_mul_right _ _ (C (C c)) _ _ (by simp) hp,mul_comm P]
  refine flat_gain h₁.init ?_ ?_ ?_
  · intro j
    rw [coeff_add,coeff_C_mul]
    exact dvd_add (h₂.init j) (dvd_mul_of_dvd_right (h₁.init j) _)
  · intro j hj
    rw [X_dvd_iff,coeff_add,coeff_C_mul,coeff_add,coeff_C_mul]
    rcases (show j<4∨j=4∨j=5 by omega) with h|rfl|rfl
    · rw [h₂.edge j h,h₁.edge j h,mul_zero,add_zero]
    · exact hc'
    exact hs'
  exact natDegree_add_le_of_degree_le hq ((natDegree_C_mul_le ..).trans hp)

theorem aligned (x y:K) (hp:P.natDegree=5) (hc:crown (moved x y P) 4≠0)
    (hh:Aster71.Plane.Cramer.Tensor.Segre.Wake.Heavy (moved x y P) 4)
    (σ:K→+*K) (hx:σ x=x) (hy:σ y=y)
    (hm:P.coeff 5*(P.coeff 4).map σ-P.coeff 4*(P.coeff 5).map σ=0) :
    (Polynomial.X-C x)^11 ∣ resultant P (P.map (mapRingHom σ)) 5 5 := by
  let Q:=P.map (mapRingHom σ)
  have hd:Q.natDegree≤5:=natDegree_map_le.trans hp.le
  have he:=moved_resultant (R:=P) x y hd
  rw [hp] at he
  rw [←xd_taylor,←he]
  apply aligned_order (by rw [moved_natDegree,hp]) (by rwa [moved_natDegree]) hh _ hc
    (crown_match x y hp.le hd (by unfold Q;rw [coeff_map,coeff_map];exact hm))
  unfold Q
  rw [Directions.moved_map σ hx hy]
  refine ⟨Directions.ordinary_map σ hh.init,?_⟩
  intro j hj
  rw [← X_dvd_iff,coeff_map]
  simpa using map_dvd (mapRingHom σ) (X_dvd_iff.mpr (hh.edge j hj))

end Turning
end
end Aster71.Plane.Cramer.Flux
end
noncomputable section
namespace Aster71.Plane.Cramer.Tensor
set_option backward.isDefEq.respectTransparency true
open Polynomial Finset
section
open scoped Classical
section
variable {K : Type} [Field K] {F G H J M P Q R S U V W : (Polynomial K)[X]}
    {a b:(Polynomial K)} {u v:K} {e i : ℕ}
set_option maxHeartbeats 1900000
set_option maxRecDepth 21500
def InPencil (J F : (Polynomial K)[X]) := ∃ a : (Polynomial K), a≠0 ∧ ∃ b : (Polynomial K), C a*F=C b*J

theorem InPencil.zero (J:(Polynomial K)[X]) : InPencil J 0 := ⟨1,one_ne_zero,0,by simp⟩

theorem InPencil.self (J:(Polynomial K)[X]) : InPencil J J := ⟨1,one_ne_zero,1,rfl⟩

theorem InPencil.scale (h : InPencil J F) (q:(Polynomial K)) : InPencil J (C q*F) := by
  obtain ⟨a,ha,b,hb⟩ := h
  exact ⟨a,ha,q*b,by rw [mul_left_comm,hb,map_mul,mul_assoc]⟩

theorem InPencil.unscale (h : InPencil J (C a*F)) (ha:a≠0) : InPencil J F := by
  obtain ⟨q,hq,r,hr⟩ := h
  exact ⟨q*a,mul_ne_zero hq ha,r,by rw [map_mul,mul_assoc,hr]⟩

theorem InPencil.add (h : InPencil J F) (h' : InPencil J G) : InPencil J (F+G) := by
  obtain ⟨a,ha,b,hb⟩ := h
  obtain ⟨c,hc,d,hd⟩ := h'
  refine ⟨a*c,mul_ne_zero ha hc,c*b+a*d,?_⟩
  rw [map_add,map_mul,map_mul,map_mul]
  calc
    _ = C c*(C a*F)+C a*(C c*G) := by ring
    _ = _ := by rw [hb,hd];ring

theorem InPencil.sub (h : InPencil J F) (h' : InPencil J G) : InPencil J (F-G) := by
  have hh := h.add (h'.scale (-1))
  rw [show F+C (-1:(Polynomial K))*G=F-G by rw [map_neg,map_one];ring] at hh
  exact hh

theorem InPencil.span (h : InPencil J P) (h₁ : InPencil J Q)
    (h₂ : InPencil J R) (h₃ : InPencil J S) (u v:K) :
    InPencil J (spanQuad u v P Q R S) :=
  (((h.scale _).add (h₁.scale _)).add (h₂.scale _)).add (h₃.scale _)

theorem InPencil.pair (h : InPencil J F) (h' : InPencil J G) (i:ℕ) :
    C (G.coeff i)*F=C (F.coeff i)*G := by
  obtain ⟨a,ha,b,hb⟩ := h
  obtain ⟨c,hc,d,hd⟩ := h'
  have h₁ := congrArg (fun V:(Polynomial K)[X]=>C (V.coeff i)) hb
  have h₂ := congrArg (fun V:(Polynomial K)[X]=>C (V.coeff i)) hd
  simp only [coeff_C_mul,map_mul] at h₁ h₂
  apply mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr ha) (C_ne_zero.mpr hc))
  calc
    _=C c*C (G.coeff i)*(C a*F) := by ring
    _=C a*C (F.coeff i)*(C c*G) := by rw [h₁,h₂,hb,hd];ring
    _=_ := by ring

def panel (e:ℕ) (F G P Q:(Polynomial K)[X]) := C (G.coeff e)*P-C (Q.coeff e)*F

theorem panel_span (a b : K) (F G P Q R S P' Q' R' S':(Polynomial K)[X]) (e:ℕ) :
    panel e F G (spanQuad a b P Q R S) (spanQuad a b P' Q' R' S') =
      spanQuad a b (panel e F G P P') (panel e F G Q Q')
        (panel e F G R R') (panel e F G S S') := by
  simp only [spanQuad,panel,coeff_add,coeff_C_mul]
  simp only [map_add,map_mul]
  ring


theorem panel_pair (h:InPencil J (panel e F G P Q))
    (h':InPencil J (panel e F G R S)) (hg:G.coeff e≠0) :
    InPencil J (panel e P Q R S) := by
  have hx := (h'.scale (Q.coeff e)).sub (h.scale (S.coeff e))
  have hh : C (G.coeff e)*panel e P Q R S =
      C (Q.coeff e)*panel e F G R S-C (S.coeff e)*panel e F G P Q := by
    unfold panel
    ring
  rw [←hh] at hx
  exact hx.unscale hg

end
section
variable {K : Type} [Field K] {F G H J M P Q R S U V W L : (Polynomial K)[X]}
    {a b:(Polynomial K)} {u v:K} {e i : ℕ}
set_option maxHeartbeats 1900000
set_option maxRecDepth 21500
def paneLine (e:ℕ) (P W:(Polynomial K)[X]) :=
  C (P.coeff e*W.coeff e-P.coeff (e-1)*W.coeff (e+1))+
    C (P.coeff e*W.coeff (e+1))*«X»

theorem pane_linear (e:ℕ) (P W:(Polynomial K)[X]) : (paneLine e P W).natDegree≤1 :=
  (natDegree_add_le ..).trans (max_le (by rw [natDegree_C];decide) ((natDegree_C_mul_le ..).trans (by simp)))

theorem paneLine_scale (e:ℕ) (q:(Polynomial K)) (P W:(Polynomial K)[X]) :
    paneLine e P (C q*W)=C q*paneLine e P W := by
  simp only [paneLine,coeff_C_mul,map_sub,map_mul]
  ring

theorem paneLine_exact (he:0<e) (hP:P.natDegree=e) (hL:L.natDegree≤1) :
    paneLine e P (P*L)=C (P.coeff e^2)*L := by
  have h : L=C (L.coeff 0)+C (L.coeff 1)*«X» := by
    conv_lhs => rw [as_sum_range_C_mul_X_pow' L (show L.natDegree<2 by omega)]
    simp [sum_range_succ]
  have h₁ : (P*L).coeff e=P.coeff e*L.coeff 0+P.coeff (e-1)*L.coeff 1 := by
    conv_lhs => rw [h,mul_add,←mul_assoc,coeff_add,coeff_mul_C]
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega:e≠0)
    rw [coeff_mul_X,coeff_mul_C]
    rfl
  have h₂ : (P*L).coeff (e+1)=P.coeff e*L.coeff 1 := by
    conv_lhs => rw [h,mul_add,←mul_assoc,coeff_add,coeff_mul_C,coeff_mul_X,coeff_mul_C,
      coeff_eq_zero_of_natDegree_lt (by omega:P.natDegree<e+1),zero_mul,zero_add]
  rw [paneLine,h₁,h₂]
  conv_rhs => rw [h]
  simp only [map_mul,map_add,map_sub,map_pow]
  ring

theorem paneLine_accept (he:0<e) (hP:P.natDegree=e) (hf:P.IsPrimitive)
    (hL:L.natDegree≤1) (hr:IsRelPrime P L) (hW:W≠0) (h:InPencil (P*L) W) :
    paneLine e P W≠0 ∧ IsRelPrime P (paneLine e P W) ∧
      P*paneLine e P W=C (P.coeff e^2)*W := by
  obtain ⟨a,ha,b,hb⟩ := h
  have hpn : P.coeff e≠0 := by rw [←hP,←leadingCoeff];exact leadingCoeff_ne_zero.mpr hf.ne_zero
  have hb' : b≠0 := by
    intro h
    rw [h,map_zero,zero_mul] at hb
    exact mul_ne_zero (C_ne_zero.mpr ha) hW hb
  have h₁ : C a*paneLine e P W=C (b*P.coeff e^2)*L := by
    rw [←paneLine_scale,hb,paneLine_scale,paneLine_exact he hP hL,map_mul,mul_assoc]
  have h₂ : P*paneLine e P W=C (P.coeff e^2)*W := by
    apply mul_left_cancel₀ (C_ne_zero.mpr ha)
    rw [mul_left_comm,h₁,map_mul,mul_left_comm (C a),hb]
    ring
  have hx : P*paneLine e P W≠0 := by
    rw [h₂]
    exact mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ hpn)) hW
  refine ⟨right_ne_zero_of_mul hx,?_,h₂⟩
  have h₃ := (prim_relConst hf (mul_ne_zero hb' (pow_ne_zero 2 hpn))).mul_right hr
  exact h₃.of_dvd_right (by rw [←h₁];exact dvd_mul_left _ _)

theorem fan_pencil (hL:L.natDegree≤1) (hM:M.natDegree≤1) (hn:L≠0)
    (hz:fanCross L M=0) (P:(Polynomial K)[X]) : InPencil (P*L) (P*M) := by
  have h (W:(Polynomial K)[X]) (hw:W.natDegree≤1) : W=C (W.coeff 0)+C (W.coeff 1)*«X» := by
    conv_lhs => rw [as_sum_range_C_mul_X_pow' W (show W.natDegree<2 by omega)]
    simp [sum_range_succ]
  have h₀ := congrArg (C:(Polynomial K)→+*(Polynomial K)[X]) (sub_eq_zero.mp hz)
  rw [map_mul,map_mul] at h₀
  by_cases ht:L.coeff 0=0
  · have h₁ : L.coeff 1≠0 := by
      intro h₁
      apply hn
      rw [h L hL,ht,h₁];simp
    refine ⟨_,h₁,M.coeff 1,?_⟩
    conv_lhs => rw [h M hM]
    conv_rhs => rw [h L hL]
    linear_combination P*h₀
  refine ⟨_,ht,M.coeff 0,?_⟩
  conv_lhs => rw [h M hM]
  conv_rhs => rw [h L hL]
  linear_combination -P*«X»*h₀

end
end
section
open QuadTaylor.Singular.Fine.Arrow QuadTaylor.Singular.Fine.Arrow.Origin
open scoped Classical
section
variable {k : Type} [Field k] {A B : MvPolynomial (Fin 4) k} {e:ℕ}
    {J : (Frozen k)[X][X]} {R W : k[X][X]}
set_option maxHeartbeats 2100000
set_option maxRecDepth 23000
def panePair (A: MvPolynomial (Fin 4) k) (s t:k) := fixedPlane k (pane A s t)

theorem pane_anchor (hB : MvPolynomial.degreeOf 2 B≤1 ∧ MvPolynomial.degreeOf 3 B≤1)
    (hn : (polar k B).coeff e≠0) : ∃s t:k,(panePair B s t).coeff e≠0 := by
  by_contra! h
  apply hn
  rw [pane_full hB]
  unfold panePair at h
  simp only [spanQuad,coeff_add,coeff_C_mul,h,mul_zero,add_zero]

theorem pane_moving (hW : (fixedPlane k W).coeff e≠0) (hn : angular k A B e≠0) :
    panel e (polar k A) (polar k B) (fixedPlane k R) (fixedPlane k W) ≠ 0 := by
  obtain ⟨σ,hσ,hh⟩ := nudge_lift k
  intro h
  have h₀ := sub_eq_zero.mp h
  have h₁ := congrArg (fun P:(Frozen k)[X][X]=>P.map (mapRingHom σ)) h₀
  simp only [Polynomial.map_mul,map_C,←coeff_map (mapRingHom σ),fixed_plane_map hσ,hh] at h₁
  apply hn
  apply mul_left_cancel₀ (C_ne_zero.mpr hW)
  rw [mul_zero,angular]
  linear_combination C ((polar k (nudge k B)).coeff e)*h₀-C ((polar k B).coeff e)*h₁

theorem pane_partner
    (hA : MvPolynomial.degreeOf 2 A≤1 ∧ MvPolynomial.degreeOf 3 A≤1)
    (hB : MvPolynomial.degreeOf 2 B≤1 ∧ MvPolynomial.degreeOf 3 B≤1)
    (hn : panel e (polar k A) (polar k B) (fixedPlane k R) (fixedPlane k W) ≠ 0) :
    ∃s t:k,panel e (fixedPlane k R) (fixedPlane k W) (panePair A s t) (panePair B s t)≠0 := by
  by_contra! h
  have hz : panel e (fixedPlane k R) (fixedPlane k W) (polar k A) (polar k B)=0 := by
    rw [pane_full hA,pane_full hB,panel_span]
    unfold panePair at h
    simp only [h,spanQuad,mul_zero,add_zero]
  exact hn (sub_eq_zero.mpr (sub_eq_zero.mp hz).symm)

theorem panel_static (e:ℕ) (P Q R S:k[X][X]) :
    fixedPlane k (panel e P Q R S) =
      panel e (fixedPlane k P) (fixedPlane k Q) (fixedPlane k R) (fixedPlane k S) := by
  simp only [fixedPlane,panel,Polynomial.map_sub,Polynomial.map_mul,map_C,coeff_map]

theorem paneLine_static (e:ℕ) (P W:k[X][X]) :
    fixedPlane k (paneLine e P W) = paneLine e (fixedPlane k P) (fixedPlane k W) := by
  simp only [fixedPlane,paneLine,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,map_C,
    map_X,coeff_map,_root_.map_mul,_root_.map_sub]

theorem pane_choose
    (hA : MvPolynomial.degreeOf 2 A≤1 ∧ MvPolynomial.degreeOf 3 A≤1)
    (hB : MvPolynomial.degreeOf 2 B≤1 ∧ MvPolynomial.degreeOf 3 B≤1)
    (hg : (polar k B).coeff e≠0) (hn : angular k A B e≠0)
    (ha : ∀s t:k,InPencil J (panel e (polar k A) (polar k B) (panePair A s t) (panePair B s t))) :
    ∃ (P H:k[X][X]) (q:k[X]) (i:ℕ),
      let F := C ((polar k B).coeff e)*fixedPlane k P - C (q.map (Aster71.Plane.Cramer.incl k))*polar k A
      q.map (Aster71.Plane.Cramer.incl k)≠0 ∧ (fixedPlane k H).coeff i≠0 ∧ F≠0 ∧ InPencil J F ∧
        InPencil J (fixedPlane k H) := by
  obtain ⟨s,t,h₀⟩ := pane_anchor hB hg
  have hh := pane_moving (R:=pane A s t) (W:=pane B s t) h₀ hn
  obtain ⟨s',t',h₁⟩ := pane_partner hA hB hh
  let H := panel e (pane A s t) (pane B s t) (pane A s' t') (pane B s' t')
  have h₂ : fixedPlane k H≠0 := by rw [show H=panel e _ _ _ _ from rfl,panel_static];exact h₁
  have h₃ : ∃ i,(fixedPlane k H).coeff i≠0 := by
    by_contra! hx
    exact h₂ (Polynomial.ext (fun i=>by rw [hx,coeff_zero]))
  obtain ⟨i,hi⟩ := h₃
  have h₄ : (panePair B s t).coeff e=((pane B s t).coeff e).map (Aster71.Plane.Cramer.incl k) := by
    rw [panePair,fixedPlane,coeff_map];rfl
  refine ⟨pane A s t,H,(pane B s t).coeff e,i,?_⟩
  dsimp only
  rw [←h₄]
  refine ⟨h₀,hi,hh,ha s t,?_⟩
  rw [show H=panel e _ _ _ _ from rfl,panel_static]
  exact panel_pair (ha s t) (ha s' t') hg

end
section
variable {k K : Type} [Field k] [Field K] {A B : MvPolynomial (Fin 4) k} {e:ℕ}
    {L : (Frozen k)[X][X]} {U:(Frozen k)[X]} {P₀:k[X][X]}
set_option maxHeartbeats 2300000
set_option maxRecDepth 23000
private theorem pane_identity {A P L W H : (Polynomial K)[X]} {q p u:(Polynomial K)} {i:ℕ}
    (hl : P*L=C (p^2)*H) (h : C (H.coeff i)*(C (u*p)*W-C q*A)=
      C ((C (u*p)*W-C q*A).coeff i)*H) :
    C (q*H.coeff i*p^2)*A=C u*(C (H.coeff i*p^3)*W)+
      C (-(C (u*p)*W-C q*A).coeff i)*(P*L) := by
  rw [hl,map_neg]
  simp only [map_mul,map_pow] at h ⊢
  linear_combination -(C p)^2*h

theorem pane_descent
    (hA : MvPolynomial.degreeOf 2 A≤1 ∧ MvPolynomial.degreeOf 3 A≤1)
    (hb : MvPolynomial.degreeOf 2 B≤1 ∧ MvPolynomial.degreeOf 3 B≤1)
    (he:0<e) (hp:(fixedPlane k P₀).natDegree=e) (hf:(fixedPlane k P₀).IsPrimitive)
    (hB:polar k B=C U*fixedPlane k P₀) (hu:U≠0)
    (hn : angular k A B e≠0)
    (hL : L.natDegree≤1) (hr:IsRelPrime (fixedPlane k P₀) L)
    (ha : ∀s t:k,InPencil (fixedPlane k P₀*L)
      (panel e (polar k A) (polar k B) (panePair A s t) (panePair B s t))) :
    ∃ (D:k[X]) (R M:k[X][X]) (V:(Frozen k)[X]),
      D≠0 ∧ V≠0 ∧ M≠0 ∧ M.natDegree≤1 ∧ IsRelPrime (fixedPlane k P₀) (fixedPlane k M) ∧
      C (D.map (Aster71.Plane.Cramer.incl k))*polar k A=C U*fixedPlane k R+C V*(fixedPlane k P₀*fixedPlane k M) := by
  have hp₀ : (fixedPlane k P₀).coeff e≠0 := by
    rw [←hp,←leadingCoeff];exact leadingCoeff_ne_zero.mpr hf.ne_zero
  have hg : (polar k B).coeff e≠0 := by rw [hB,coeff_C_mul];exact mul_ne_zero hu hp₀
  obtain ⟨P,H,q,i,hq,hi,hn₀,h₁,h₂⟩ := pane_choose hA hb hg hn ha
  have hH : fixedPlane k H≠0 := by intro h;rw [h,coeff_zero] at hi;contradiction
  obtain ⟨hm,h₃,h₄⟩ := paneLine_accept he hp hf hL hr hH h₂
  rw [←paneLine_static] at hm h₃ h₄
  have hpair := h₁.pair h₂ i
  let F := C ((polar k B).coeff e)*fixedPlane k P-C (q.map (Aster71.Plane.Cramer.incl k))*polar k A
  have h₅ : F.coeff i≠0 := by
    have h' : C (F.coeff i)*fixedPlane k H≠0 := by rw [←hpair];exact mul_ne_zero (C_ne_zero.mpr hi) hn₀
    exact C_ne_zero.mp (left_ne_zero_of_mul h')
  refine ⟨q*H.coeff i*P₀.coeff e^2,C (H.coeff i*P₀.coeff e^3)*P,paneLine e P₀ H,-F.coeff i,
    ?_,neg_ne_zero.mpr h₅,?_,pane_linear _ _ _,h₃,?_⟩
  · have hq' : q≠0 := by intro h;rw [h,Polynomial.map_zero] at hq;contradiction
    have hi' : H.coeff i≠0 := by intro h;rw [fixedPlane,coeff_map,h,map_zero] at hi;contradiction
    have hp' : P₀.coeff e≠0 := by intro h;rw [fixedPlane,coeff_map,h,map_zero] at hp₀;contradiction
    exact mul_ne_zero (mul_ne_zero hq' hi') (pow_ne_zero _ hp')
  · intro h
    rw [h,fixedPlane,Polynomial.map_zero] at hm
    contradiction
  have hh := show C ((fixedPlane k H).coeff i)*F=C (F.coeff i)*fixedPlane k H from hpair
  unfold F at hh ⊢
  rw [hB,coeff_C_mul] at hh ⊢
  have hv := pane_identity h₄ hh
  simp only [fixedPlane,coeff_map,Polynomial.map_mul,Polynomial.map_pow,map_C,
    _root_.map_mul,_root_.map_pow] at hv ⊢
  exact hv

end
section
variable {k : Type} [Field k] {A B A' B' : MvPolynomial (Fin 4) k} {e:ℕ}
    {σ τ:Frozen k→+*Frozen k}
    {L P : (Frozen k)[X][X]} {U:(Frozen k)[X]} {P₀:k[X][X]}
set_option maxHeartbeats 1900000
set_option maxRecDepth 22500
theorem panel_map (hσ : ∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x)
    (hB:polar k B=C U*fixedPlane k P₀)
    (ha:(polar k A).map (mapRingHom σ)=polar k A')
    (hb:(polar k B).map (mapRingHom σ)=polar k B') (e:ℕ) :
    panel e (polar k A) (polar k B) (polar k A') (polar k B')=
      C ((fixedPlane k P₀).coeff e)*swing σ U (polar k A) := by
  rw [panel,←ha,←hb,hB,Polynomial.map_mul,map_C,fixed_plane_map hσ,coeff_C_mul,coeff_C_mul,
    swing,map_mul,map_mul]
  change C U * C ((fixedPlane k P₀).coeff e) * _ - C (U.map σ)*C ((fixedPlane k P₀).coeff e)*_ = _
  ring

theorem swing_join (σ τ:Frozen k→+*Frozen k) (U:(Frozen k)[X]) (P:(Frozen k)[X][X]) :
    C (U.map τ)*swing (τ.comp σ) U P=
      C U*(swing σ U P).map (mapRingHom τ)+C ((U.map σ).map τ)*swing τ U P := by
  simp only [swing,Polynomial.map_sub,Polynomial.map_mul,map_C,Polynomial.map_map,mapRingHom_comp]
  change _=C U*(C (U.map τ)*P.map (mapRingHom (τ.comp σ))-C ((U.map σ).map τ)*P.map (mapRingHom τ))+_
  rw [Polynomial.map_map]
  ring

theorem swing_join_dvd (hτ : ∀x,τ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) (hu:U≠0)
    (hf:(fixedPlane k P₀).IsPrimitive)
    (hs:fixedPlane k P₀∣swing σ U P) (ht:fixedPlane k P₀∣swing τ U P) :
    fixedPlane k P₀∣swing (τ.comp σ) U P := by
  have h₀ := map_dvd (mapRingHom (mapRingHom τ)) hs
  change (fixedPlane k P₀).map (mapRingHom τ) ∣ _ at h₀
  rw [fixed_plane_map hτ] at h₀
  apply (prim_relConst hf (Polynomial.map_ne_zero (f:=τ) hu)).dvd_of_dvd_mul_left
  rw [swing_join]
  exact dvd_add (dvd_mul_of_dvd_right h₀ _) (dvd_mul_of_dvd_right ht _)

theorem pane_deg (ha : (polar k A).natDegree≤e+1)
    (hp:(fixedPlane k P₀).natDegree=e) (hf:(fixedPlane k P₀).IsPrimitive)
    (hL:swing σ U (polar k A)=fixedPlane k P₀*L) :
    L.natDegree≤1 := by
  by_cases hl:L=0
  · simp [hl]
  have h : (swing σ U (polar k A)).natDegree≤e+1 := (natDegree_sub_le ..).trans (max_le
      ((natDegree_C_mul_le ..).trans (natDegree_map_le.trans ha))
      ((natDegree_C_mul_le ..).trans ha))
  rw [hL,natDegree_mul hf.ne_zero hl,hp] at h
  omega

def CommonLine (P:(Frozen k)[X][X]) (U:(Frozen k)[X]) (A:MvPolynomial (Fin 4) k) :=
    ∀ σ τ : Frozen k→+*Frozen k,(∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) → (∀x,τ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) →
      ∀ L M:(Frozen k)[X][X],swing σ U (polar k A)=P*L → swing τ U (polar k A)=P*M → fanCross L M=0

theorem pane_pencil (hσ : ∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x)
    (ha : (polar k A).natDegree≤e+1)
    (hp:(fixedPlane k P₀).natDegree=e) (hf:(fixedPlane k P₀).IsPrimitive)
    (hB:polar k B=C U*fixedPlane k P₀)
    (hL:swing σ U (polar k A)=fixedPlane k P₀*L) (hn:L≠0)
    (hh:CommonLine (fixedPlane k P₀) U A)
    (hτ : ∀x,τ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x)
    (hA':(polar k A).map (mapRingHom τ)=polar k A')
    (hB':(polar k B).map (mapRingHom τ)=polar k B')
    (ht:fixedPlane k P₀∣swing τ U (polar k A)) :
    InPencil (fixedPlane k P₀*L) (panel e (polar k A) (polar k B) (polar k A') (polar k B')) := by
  obtain ⟨M,hM⟩ := ht
  rw [panel_map hτ hB hA' hB',hM]
  exact (fan_pencil (pane_deg ha hp hf hL) (pane_deg ha hp hf hM) hn
    (hh σ τ hσ hτ L M hL hM) (fixedPlane k P₀)).scale _

end
section
variable {k : Type} [Field k] {A B : MvPolynomial (Fin 4) k} {e:ℕ}
    {U:(Frozen k)[X]} {P₀:k[X][X]}
set_option maxHeartbeats 2200000
set_option maxRecDepth 23000
theorem pane_full_line
    (hA : MvPolynomial.degreeOf 2 A≤1 ∧ MvPolynomial.degreeOf 3 A≤1)
    (hb : MvPolynomial.degreeOf 2 B≤1 ∧ MvPolynomial.degreeOf 3 B≤1)
    (ha : (polar k A).natDegree≤e+1)
    (he:0<e) (hp:(fixedPlane k P₀).natDegree=e) (hf:(fixedPlane k P₀).IsPrimitive)
    (hB:polar k B=C U*fixedPlane k P₀) (hu:U≠0)
    (hn : angular k A B e≠0)
    (hs : fixedPlane k P₀∣angular k A B e) (ht : fixedPlane k P₀∣angularT k A B e)
    (hr : ∀L,angular k A B e=fixedPlane k P₀*L → IsRelPrime (fixedPlane k P₀) L)
    (hh:CommonLine (fixedPlane k P₀) U A) :
    ∃ (D:k[X]) (R M:k[X][X]) (V:(Frozen k)[X]),
      D≠0 ∧ V≠0 ∧ M≠0 ∧ M.natDegree≤1 ∧ IsRelPrime (fixedPlane k P₀) (fixedPlane k M) ∧
      C (D.map (Aster71.Plane.Cramer.incl k))*polar k A=C U*fixedPlane k R+C V*(fixedPlane k P₀*fixedPlane k M) := by
  obtain ⟨σ,hσ,hm⟩ := nudge_lift k
  obtain ⟨τ,hτ,ho⟩ := nudgeT_lift k
  have hp₀ : (fixedPlane k P₀).coeff e≠0 := by
    rw [←hp,←leadingCoeff];exact leadingCoeff_ne_zero.mpr hf.ne_zero
  have h₀ : angular k A B e=C ((fixedPlane k P₀).coeff e)*swing σ U (polar k A) :=
    panel_map hσ hB (hm A) (hm B) e
  have h₁ : angularT k A B e=C ((fixedPlane k P₀).coeff e)*swing τ U (polar k A) :=
    panel_map hτ hB (ho A) (ho B) e
  rw [h₀] at hs
  rw [h₁] at ht
  have h₂ := (prim_relConst hf hp₀).dvd_of_dvd_mul_left hs
  have h₃ := (prim_relConst hf hp₀).dvd_of_dvd_mul_left ht
  have h₄ := swing_join_dvd hτ hu hf h₂ h₃
  obtain ⟨L,hL⟩ := h₂
  have hl : L≠0 := by
    intro hz
    rw [h₀,hL,hz,mul_zero,mul_zero] at hn
    contradiction
  have hr' : IsRelPrime (fixedPlane k P₀) L := by
    have h₅ := hr (C ((fixedPlane k P₀).coeff e)*L) (by rw [h₀,hL];ring)
    exact h₅.of_dvd_right (dvd_mul_left L _)
  apply pane_descent hA hb he hp hf hB hu hn (pane_deg ha hp hf hL) hr'
  intro s t
  rw [panePair,panePair,pane_shift _ _ hA,pane_shift _ _ hb,panel_span]
  apply InPencil.span
  · rw [panel,sub_self]
    exact InPencil.zero _
  · exact pane_pencil hσ ha hp hf hB hL hl hh hσ (hm A) (hm B) ⟨L,hL⟩
  · exact pane_pencil hσ ha hp hf hB hL hl hh hτ (ho A) (ho B) h₃
  have hmove (P:MvPolynomial (Fin 4) k) :
      (polar k P).map (mapRingHom (τ.comp σ))=polar k (nudgeT k (nudge k P)) := by
    rw [←mapRingHom_comp,←Polynomial.map_map,hm,ho]
  exact pane_pencil hσ ha hp hf hB hL hl hh
    (fun x=>by simp only [RingHom.comp_apply,hσ,hτ]) (hmove A) (hmove B) h₄

end
end
section
open scoped Classical
variable {k : Type} [Field k] {P H Q R L : k[X][X]}
set_option maxHeartbeats 400000
set_option maxRecDepth 20000
theorem root_gcd {α:Type} [CommMonoidWithZero α] [IsCancelMulZero α] [GCDMonoid α]
    {P:α} (hp:P≠0) (H:α) :
    ∃ Q R L:α, P=Q*R ∧ H=Q*L ∧ IsRelPrime R L := by
  obtain ⟨R,hR⟩ := gcd_dvd_left P H
  obtain ⟨L,hL⟩ := gcd_dvd_right P H
  refine ⟨gcd P H,R,L,hR,hL,?_⟩
  intro T ht hu
  have hg : gcd P H≠0 := ne_zero_of_dvd_ne_zero hp (gcd_dvd_left P H)
  have hz : gcd P H*T∣gcd P H := dvd_gcd
    ((mul_dvd_mul_left _ ht).trans (dvd_of_eq hR.symm))
    ((mul_dvd_mul_left _ hu).trans (dvd_of_eq hL.symm))
  exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left hg).mp (by rwa [mul_one]))

theorem fixed_prod (k:Type) [Field k] (Q R:k[X][X]) :
    fixedPlane k (Q*R)=fixedPlane k Q*fixedPlane k R :=
  Polynomial.map_mul ..

variable {W : (Frozen k)[X][X]}

theorem fixed_excision (hp:P≠0) (h:P=Q*R) (ht:H=Q*L)
    (hr:IsRelPrime R L) (hw:W.IsPrimitive) (h₁:W∣fixedPlane k P)
    (h₂:W∣fixedPlane k H) : W∣fixedPlane k Q := by
  rw [h] at hp h₁
  rw [ht] at h₂
  have hd : L.natDegree≤L.natDegree+1 := by omega
  have hn := Koala29.Contact.resultant_ne_of_relPrime (right_ne_zero_of_mul hp) hr hd
  obtain ⟨a,b,_,_,hab⟩ := exists_mul_add_mul_eq_C_resultant R L le_rfl hd (Or.inr (by omega))
  have hx := congrArg (fixedPlane k) hab
  simp only [fixedPlane,Polynomial.map_add,Polynomial.map_mul,map_C] at hx h₁ h₂
  have hz : mapRingHom (Aster71.Plane.Cramer.incl k) (resultant R L R.natDegree (L.natDegree+1))≠0 :=
    Polynomial.map_ne_zero hn
  apply (prim_relConst hw hz).dvd_of_dvd_mul_right
  rw [←hx,mul_add,←mul_assoc,←mul_assoc]
  exact dvd_add (dvd_mul_of_dvd_left h₁ _) (dvd_mul_of_dvd_left h₂ _)

end
end Aster71.Plane.Cramer.Tensor
end
noncomputable section
namespace Aster71.Plane.Cramer.Flux
set_option backward.isDefEq.respectTransparency true
open Polynomial Finset Koala29.Contact.Syl
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 22000
section
set_option synthInstance.maxSize 4096

variable {k : Type} [Field k] {B:Form4 k} {W:Fin 4→Fin 4→k[X]} {w N h:ℕ}
    {ι:Type} {I:Finset ι} {site value:ι→k} {a:ι→Mark}
    {P Q:(R k)[X]} {U:R k}

theorem bind_pair {A : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
    [GCDMonoid A] {u v:Fin 4→A} {i:Fin 4}
    (hi:u i≠0) (hc:∀ s,u i*v s-u s*v i=0) :
    ∃ (f g:A) (b:Fin 4→A), f≠0 ∧ IsCoprime f g ∧ ∀ s,u s=f*b s ∧ v s=g*b s := by
  obtain ⟨d,f,g,hf,hg,hfg⟩:=Tensor.root_gcd hi (v i)
  rw [hf] at hi
  have hn:=right_ne_zero_of_mul hi
  have h (s:Fin 4) : ∃ z:A,u s=f*z ∧ v s=g*z:=by
    have hl:=sub_eq_zero.mp (hc s)
    rw [hf,hg] at hl
    have he:f*v s=g*u s:=mul_left_cancel₀ (left_ne_zero_of_mul hi) (by
      rw [←mul_assoc,hl];ring)
    have hd:f∣g*u s:=by rw [←he];exact dvd_mul_right ..
    obtain ⟨z,hz⟩:=hfg.dvd_of_dvd_mul_left hd
    refine ⟨z,hz,mul_left_cancel₀ hn ?_⟩
    rw [he,hz];ring
  choose b hb using h
  exact ⟨f,g,b,hn,hfg.isCoprime,hb⟩

def weave (b:Fin 4→k[X]) : R k :=
  ∑ i,C (here k i)*(b i).map (Aster71.Plane.Cramer.incl k)

theorem weave_pull {b:Fin 4→k[X]} {f:k[X]} {n:ℕ}
    (hb:MvPolynomial.degreeOf 2 B≤1 ∧ MvPolynomial.degreeOf 3 B≤1)
    (hs:∀i,panel B n i=f*b i) :
    (polar k B).coeff n=weave b*f.map (Aster71.Plane.Cramer.incl k):=by
  rw [here_expand B hb,weave,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [hs,Polynomial.map_mul]
  ring

theorem weave_cut (hb:MvPolynomial.degreeOf 2 B≤1 ∧ MvPolynomial.degreeOf 3 B≤1)
    (ht:∀r s,blade B 5 4 r s=0) (hn:(polar k B).coeff 5≠0) :
    ∃ (f g:k[X]) (b:Fin 4→k[X]), f≠0 ∧ IsCoprime f g ∧
      (∀s,panel B 5 s=f*b s ∧ panel B 4 s=g*b s) ∧
      (polar k B).coeff 5=weave b*f.map (Aster71.Plane.Cramer.incl k) ∧
      (polar k B).coeff 4=weave b*g.map (Aster71.Plane.Cramer.incl k) := by
  obtain ⟨i,hi⟩:∃i,panel B 5 i≠0:=by
    by_contra! hh
    exact hn (by simp [here_expand B hb,hh])
  obtain ⟨f,g,b,hf,hfg,hb'⟩:=bind_pair (v:=panel B 4) hi (ht i)
  exact ⟨f,g,b,hf,hfg,hb',weave_pull hb (fun s=>(hb' s).1),weave_pull hb (fun s=>(hb' s).2)⟩

end
section
set_option synthInstance.maxSize 4096

variable {K : Type} [Field K] {P Q V E : (Polynomial K)[X]} {U D : (Polynomial K)} {N h j w : ℕ} {x y : K}
    {ι : Type} {I : Finset ι} {site value : ι → K} {a : ι → Mark}

def aim (f g:(Polynomial K)) : (Polynomial K)[X] := C (5*f)*(Polynomial.X (R:=(Polynomial K)))+C g

theorem aim_deg {f g:(Polynomial K)} (h5:(5:K)≠0) (hf:f≠0) : (aim f g).natDegree=1 := by
  have hn:(5:(Polynomial K))≠0:=by rw [←show C (5:K)=(5:(Polynomial K)) by norm_num [map_ofNat]];exact C_ne_zero.mpr h5
  rw [aim,natDegree_add_eq_left_of_natDegree_lt,natDegree_C_mul_X _ (mul_ne_zero hn hf)]
  rw [natDegree_C,natDegree_C_mul_X _ (mul_ne_zero hn hf)];decide

theorem aim_prime {f g:(Polynomial K)} (h5:(5:K)≠0)
    (hf:f≠0) (hc:IsCoprime f g) : Irreducible (aim f g) := by
  apply Tensor.line_prim_irred (aim_deg h5 hf)
  intro d hd
  have h1: d∣5*f:=by
    have ht:=(C_dvd_iff_dvd_coeff ..).mp hd 1
    rwa [aim,coeff_add,coeff_mul_X,coeff_C_zero,coeff_C,if_neg (by decide : (1:ℕ)≠0),add_zero] at ht
  have h0: d∣g:=by
    have ht:=(C_dvd_iff_dvd_coeff ..).mp hd 0
    rwa [aim,coeff_add,coeff_mul_X_zero,coeff_C_zero,zero_add] at ht
  have hu:IsUnit (5:(Polynomial K)):=by
    rw [←show C (5:K)=(5:(Polynomial K)) by norm_num [map_ofNat]]
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr h5)
  exact (hu.isRelPrime_left.mul_left hc.isRelPrime) h1 h0

theorem aim_pass {f g:(Polynomial K)} (he:E.natDegree=5)
    (h₅:E.coeff 5=D*f) (h₄:E.coeff 4=D*g) :
    hasseDeriv 4 E=C D*aim f g := by
  apply Polynomial.ext;intro n
  rcases n with _|(_|n)
  · rw [hasseDeriv_coeff,zero_add,h₄,aim,coeff_C_mul,coeff_add,coeff_mul_X_zero,coeff_C_zero];simp
  · rw [hasseDeriv_coeff,show 1+4=5 by rfl,h₅,show Nat.choose 5 4=5 by decide]
    rw [aim,coeff_C_mul,coeff_add,coeff_mul_X,coeff_C_zero,coeff_C,if_neg (by decide : (1:ℕ)≠0)];push_cast;ring
  rw [hasseDeriv_coeff,coeff_eq_zero_of_natDegree_lt (show E.natDegree<n+2+4 by omega)]
  simp [aim,coeff_C,coeff_mul_X]

theorem aim_still {k:Type} [Field k] (f g:k[X]) {σ:K→+*K} (ρ:k→+*K)
    (hσ:∀x,σ (ρ x)=ρ x) :
    (aim (f.map ρ) (g.map ρ)).map (mapRingHom σ)=aim (f.map ρ) (g.map ρ) := by
  have hh:σ.comp ρ=ρ:=by ext z;exact hσ z
  simp [aim,Polynomial.map_map,hh]

theorem aim_apart {k:Type} [Field k] {f g:k[X]} (h5:(5:K)≠0) (ρ:k→+*K)
    (hf:f≠0) (hc:IsCoprime f g)
    (hs:∃σ:K→+*K,(∀z:k,σ (ρ z)=ρ z) ∧ IsRelPrime Q (Q.map (mapRingHom σ))) :
    IsRelPrime (aim (f.map ρ) (g.map ρ)) Q := by
  have hir:=aim_prime h5 ((Polynomial.map_ne_zero_iff ρ.injective).mpr hf) (hc.map (mapRingHom ρ))
  apply hir.isRelPrime_iff_not_dvd.mpr
  intro hd
  obtain ⟨σ,hσ,hm⟩:=hs
  apply hir.not_isUnit (hm hd ?_)
  have hv:=map_dvd (mapRingHom (mapRingHom σ)) hd
  change (aim (f.map ρ) (g.map ρ)).map (mapRingHom σ) ∣ Q.map (mapRingHom σ) at hv
  rw [aim_still f g ρ hσ] at hv
  exact hv

end
section
set_option synthInstance.maxSize 4096

variable {K : Type} [Field K] {P Q V E : (Polynomial K)[X]} {U D : (Polynomial K)} {N h j w : ℕ} {x y : K}
    {ι : Type} {I : Finset ι} {site value : ι → K} {a : ι → Mark}

theorem aim_top (he:E.natDegree=5) (hf:fiber (moved x y E)≠0)
    (hv:vertical_order (moved x y E) 5) :
    (E.coeff 5).eval x≠0 := by
  intro hz
  apply hf
  ext n
  rw [coeff_zero,fiber_coeff]
  rcases lt_trichotomy n 5 with h|h|h
  · exact X_dvd_iff.mp (hv n h)
  · rw [h,Tensor.top_shift he,taylor_coeff_zero,leadingCoeff,he,hz]
  rw [coeff_eq_zero_of_natDegree_lt (show (moved x y E).natDegree<n by rwa [moved_natDegree,he]),coeff_zero]

theorem aim_point (he:E.natDegree=5) {f:(Polynomial K)} (h₅:E.coeff 5=D*f)
    (hV:hasseDeriv 4 E=C D*V)
    (hf:fiber (moved x y E)≠0)
    (hv:vertical_order (moved x y E) 5) : Koala29.Contact.Syl.ordinary (moved x y V) 1 := by
  have hl:=aim_top he hf hv
  rw [h₅,eval_mul] at hl
  have hm:=Tensor.center_pass (e:=4) hv 0
  rw [hV,map_mul,show moved x y (C D)=C (taylor x D) by
    rw [moved_def,map_C,taylor_C];rfl,coeff_C_mul,Nat.sub_zero,pow_one,X_dvd_iff,
    coeff_zero_eq_eval_zero,eval_mul,←coeff_zero_eq_eval_zero,taylor_coeff_zero] at hm
  intro j
  by_cases hj:j=0
  · rw [hj,Nat.sub_zero,pow_one,X_dvd_iff,coeff_zero_eq_eval_zero]
    exact (mul_eq_zero.mp hm).resolve_left (left_ne_zero_of_mul hl)
  rw [Nat.sub_eq_zero_of_le (by omega),pow_zero]
  exact one_dvd _

theorem aim_vert (hp:P.IsPrimitive) (hq:Q.IsPrimitive) (hu:U≠0)
    (ht:0=U.rootMultiplicity x) (hv:vertical_order (moved x y Q) 5) :
    fiber (moved x y (C U*(P*Q)))≠0 ∧ vertical_order (moved x y (C U*(P*Q))) 5:=by
  rw [Tensor.vertical_equiv,map_mul,map_mul,fiber_mul,fiber_mul]
  refine ⟨mul_ne_zero ?_ (mul_ne_zero (moved_full x y hp) (moved_full x y hq)),
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Tensor.vertical_equiv.mp hv) _) _⟩
  have hu':=(xd_exact hu x).2
  rw [←ht,zero_add,pow_one,X_dvd_iff] at hu'
  rw [moved_def,map_C,taylor_C,fiber,map_C]
  apply C_ne_zero.mpr
  change (taylor x U).eval 0≠0
  rwa [←coeff_zero_eq_eval_zero]

end
section
set_option synthInstance.maxSize 4096

variable {K : Type} [Field K] {P Q V E : (Polynomial K)[X]} {U D : (Polynomial K)} {N h j w : ℕ} {x y : K}
    {ι : Type} {I : Finset ι} {site value : ι → K} {a : ι → Mark}

theorem aim_weight (he:E.natDegree=5)
    (hw:weighted E N (5*N+h)) (hV:hasseDeriv 4 E=C D*V)
    (hv:V.natDegree=1) (hd:D≠0) :
    D.natDegree≤h ∧ weighted V N (1*N+(h-D.natDegree)):=by
  have hn:V≠0:=ne_zero_of_natDegree_gt (by omega:0<V.natDegree)
  have hs:=crest_weighted_iff.mpr (Tensor.center_weight (e:=4) hw)
  rw [hV,crest_mul (C_ne_zero.mpr hd) hn] at hs
  have hu:=Tensor.crest_scalar N hd
  have ht:=crest_floor (N:=N) hn
  rw [hv] at ht
  exact ⟨by omega,crest_weighted_iff.mp (by omega)⟩

theorem aim_limit (hp:P.IsPrimitive) (hq:Q.IsPrimitive) (hu:U≠0)
    (he:E.natDegree=5) (hq5:Q.natDegree=5) (hb:E=C U*(P*Q))
    (hw:weighted E N (5*N+h)) (hV:hasseDeriv 4 E=C D*V)
    (hv:V.natDegree=1) (hd:D≠0) (hc:IsRelPrime V Q)
    {f:(Polynomial K)} (h₅:E.coeff 5=D*f)
    (hi:Set.InjOn site ↑I) (hr:Records I site value P Q U a) :
    (∑i∈I,if (a i).l=5 ∧ (a i).t=0 then (a i).r else 0)+5*D.natDegree≤5*N+6*h:=by
  obtain ⟨hl,hv'⟩:=aim_weight he hw hV hv hd
  have hq':weighted Q N (5*N+h):=by
    have hh:=crest_weighted_iff.mpr hw
    rw [hb,crest_mul (C_ne_zero.mpr hu) (mul_ne_zero hp.ne_zero hq.ne_zero),
      crest_mul hp.ne_zero hq.ne_zero] at hh
    exact crest_weighted_iff.mp (by omega)
  have hn:=Koala29.Contact.resultant_ne_of_isRelPrime (by omega:0<V.natDegree) hq5.le hc
  have hm:(∑i∈I,if (a i).l=5 ∧ (a i).t=0 then (a i).r else 0)≤
      (resultant V Q V.natDegree 5).natDegree:=by
    refine charge_length hn hi ?_
    intro i hi'
    split
    · next h => 
        obtain ⟨_,ha,ht⟩:=hr i hi'
        have hvel:=ha.vertical
        rw [h.1] at hvel
        obtain ⟨ha₀,ha₁⟩:=aim_vert hp hq hu (h.2.symm.trans ht) hvel
        rw [←hb] at ha₀ ha₁
        have hb':=aim_point he h₅ hV ha₀ ha₁
        rw [←xd_taylor,←moved_resultant (site i) (value i) hq5.le]
        have hi'' := order_resultant (show 1≤V.natDegree by omega) hb' ha.ord.low (q:=5)
        rwa [one_mul] at hi''
    rw [pow_zero];exact one_dvd _
  rw [hv] at hm
  have hz:=degree_resultant hv' hq'
  rw [one_mul] at hz
  omega

end
section
set_option synthInstance.maxSize 4096

variable {k : Type} [Field k] {B:Form4 k} {W:Fin 4→Fin 4→k[X]} {w N h:ℕ}
    {ι:Type} {I:Finset ι} {site value:ι→k} {a:ι→Mark}
    {P Q:(R k)[X]} {U:R k}
variable [Infinite k] [CharP k 2130706433]

theorem weave_dvd {A:Type} [CommRing A] {f g d u:A} (hc:IsCoprime f g)
    (hf:u∣d*f) (hg:u∣d*g) : u∣d:=by
  obtain ⟨p,q,hpq⟩:=hc
  have hh:p*(d*f)+q*(d*g)=d:=by
    calc
      _=d*(p*f+q*g):=by ring
      _=d:=by rw [hpq,mul_one]
  exact hh ▸ dvd_add (dvd_mul_of_dvd_right hf p) (dvd_mul_of_dvd_right hg q)

theorem center_cost (hp:Plucker B W w)
    (hb:MvPolynomial.degreeOf 2 B≤1 ∧ MvPolynomial.degreeOf 3 B≤1)
    (hi:Set.InjOn site ↑I)
    (hr:Records I (fun i=>Aster71.Plane.Cramer.incl k (site i)) (fun i=>Aster71.Plane.Cramer.incl k (value i)) P Q U a)
    (hp₀:P.IsPrimitive) (hq:Q.IsPrimitive) (hd:P.natDegree=0)
    (he:Q.natDegree=5) (hu:U≠0) (hb₀:polar k B= C U*(P*Q))
    (hw:weighted (polar k B) N (5*N+h))
    (ht:∀r s,blade B 5 4 r s=0)
    (hs:∃σ:Frozen k→+*Frozen k,(∀z:k,σ (Aster71.Plane.Cramer.incl k z)=Aster71.Plane.Cramer.incl k z) ∧ IsRelPrime Q (Q.map (mapRingHom σ))) :
    ∃ (f:k[X]) (b:Fin 4→k[X]), f≠0 ∧ (∀r,panel B 5 r=f*b r) ∧
      U∣weave b ∧ weave b≠0 ∧
      (∑i∈I,if (a i).l=5 ∧ (a i).t=0 then (a i).r else 0)+5*(weave b).natDegree≤5*N+6*h:=by
  have he':(polar k B).natDegree=5:=by
    rw [hb₀,natDegree_C_mul hu,natDegree_mul hp₀.ne_zero hq.ne_zero,hd,he]
  have hn:(polar k B).coeff 5≠0:=by
    rw [←he',coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega:0<(polar k B).natDegree))
  obtain ⟨f,g,b,hf,hfg,hm,h5,h4⟩:=weave_cut hb ht hn
  rw [h5] at hn
  have hD:=left_ne_zero_of_mul hn
  have hf':=right_ne_zero_of_mul hn
  have hu':U∣weave b:=by
    apply weave_dvd (hfg.map (mapRingHom (Aster71.Plane.Cramer.incl k)))
    · change U∣weave b*f.map (Aster71.Plane.Cramer.incl k)
      rw [←h5,hb₀,coeff_C_mul]
      exact dvd_mul_right ..
    change U∣weave b*g.map (Aster71.Plane.Cramer.incl k)
    rw [←h4,hb₀,coeff_C_mul]
    exact dvd_mul_right ..
  refine ⟨f,b,hf,fun r=>(hm r).1,hu',hD,?_⟩
  have h₅:(5:Frozen k)≠0:=by
    simpa using (Tensor.small_degree (k:=k) (e:=5) Dp Dp)
  have hi':Set.InjOn (fun i=>Aster71.Plane.Cramer.incl k (site i)) ↑I :=
    fun _ hx _ hy hxy => hi hx hy ((Aster71.Plane.Cramer.incl k).injective hxy)
  exact aim_limit hp₀ hq hu he' he hb₀ hw (aim_pass he' h5 h4) (aim_deg h₅ hf') hD
    (aim_apart h₅ (Aster71.Plane.Cramer.incl k) hf hfg hs) h5 hi' hr

theorem center_cheap (hp:Plucker B W w)
    (hb:MvPolynomial.degreeOf 2 B≤1 ∧ MvPolynomial.degreeOf 3 B≤1)
    (hi:Set.InjOn site ↑I)
    (hr:Records I (fun i=>Aster71.Plane.Cramer.incl k (site i)) (fun i=>Aster71.Plane.Cramer.incl k (value i)) P Q U a)
    (hp₀:P.IsPrimitive) (hq:Q.IsPrimitive) (hd:P.natDegree=0)
    (he:Q.natDegree=5) (hu:U≠0) (hb₀:polar k B= C U*(P*Q))
    (hw:weighted (polar k B) N (5*N+h))
    (ht:∀r s,blade B 5 4 r s=0)
    (hs:∃σ:Frozen k→+*Frozen k,(∀z:k,σ (Aster71.Plane.Cramer.incl k z)=Aster71.Plane.Cramer.incl k z) ∧ IsRelPrime Q (Q.map (mapRingHom σ))) :
    (∑i∈I,if (a i).l=5 ∧ (a i).t=0 then (a i).r else 0)≤5*N+6*h:=by
  obtain ⟨f,b,_,_,_,_,hh⟩:=center_cost hp hb hi hr hp₀ hq hd he hu hb₀ hw ht hs
  exact (Nat.le_add_right _ _).trans hh

end
section
set_option synthInstance.maxSize 4096

variable {k : Type} [Field k] {B:Form4 k} {W:Fin 4→Fin 4→k[X]} {w N h:ℕ}
    {ι:Type} {I:Finset ι} {site value:ι→k} {a:ι→Mark}
    {P Q:(R k)[X]} {U:R k}

variable {b:Fin 4→k[X]} {f:k[X]} {n:ℕ} {v:k}

theorem weave_none (hn:(weave b).coeff n=0) (i:Fin 4) : (b i).coeff n=0:=by
  apply here_independent (fun j=>(b j).coeff n) _ i
  simpa only [weave,finsetSum_coeff,coeff_C_mul,coeff_map] using hn

theorem weave_degree (b:Fin 4→k[X]) (i:Fin 4) : (b i).natDegree≤(weave b).natDegree:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  exact weave_none (coeff_eq_zero_of_natDegree_lt hn) i

theorem weave_taylor (b:Fin 4→k[X]) (v:k) :
    taylor (Aster71.Plane.Cramer.incl k v) (weave b)=weave (fun i=>taylor v (b i)):=by
  simp only [weave,map_sum,taylor_mul,taylor_C,map_taylor]

theorem weave_root (hd:(Polynomial.X-C (Aster71.Plane.Cramer.incl k v))^n∣weave b) (i:Fin 4) :
    (Polynomial.X-C v)^n∣b i:=by
  rw [←xd_taylor,X_pow_dvd_iff]
  rw [←xd_taylor,weave_taylor,X_pow_dvd_iff] at hd
  intro j hj
  exact weave_none (hd j hj) i

end
end Aster71.Plane.Cramer.Flux
end
set_option maxHeartbeats 2200000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Aster71.Plane.Cramer.Flux
open Polynomial Finset Koala29.Contact.Syl
open scoped Classical
set_option synthInstance.maxSize 4096

variable {k : Type} [Field k] {B:Form4 k} {W:Fin 4→Fin 4→k[X]} {w N h:ℕ}
    {ι:Type} {I:Finset ι} {site value:ι→k} {a:ι→Mark}
    {P Q:(R k)[X]} {U:R k}

theorem Plucker.proportional (hp:Plucker B W w) (T:Fin 4→Fin 4→k[X])
    {S:Type} [CommRing S] [IsDomain S] (φ:k[X]→+*S) (hi:Function.Injective φ)
    {a b:S} (hb:b≠0) (he:∀i j,a*φ (T i j)=b*φ (W i j)) :
    ∃u:k[X],u≠0 ∧ ∀i j,T i j=u*W i j:=by
  obtain ⟨r,s,hn,_⟩:=hp.peak
  have hu:b*φ (W r s)≠0:=mul_ne_zero hb ((map_ne_zero_iff φ hi).mpr hn)
  rw [←he] at hu
  have ha:=left_ne_zero_of_mul hu
  have hT:=(map_ne_zero_iff φ hi).mp (right_ne_zero_of_mul hu)
  obtain ⟨d,f,g,hf,hg,hfg⟩:=Tensor.root_gcd hn (T r s)
  rw [hf] at hn
  have h (i j:Fin 4) : f*T i j=g*W i j:=by
    apply mul_left_cancel₀ (left_ne_zero_of_mul hn)
    rw [←mul_assoc,←mul_assoc,←hf,←hg]
    apply hi
    apply mul_left_cancel₀ ha
    rw [map_mul,map_mul,mul_left_comm a,he,←mul_assoc a,he]
    ring
  have hv:IsUnit f:=by
    apply hp.primitive
    intro i j
    apply hfg.dvd_of_dvd_mul_left
    rw [←h]
    exact dvd_mul_right ..
  obtain ⟨v,hv⟩:=(hv.dvd : f∣g)
  have hm (i j:Fin 4):T i j=v*W i j:=by
    apply mul_left_cancel₀ (right_ne_zero_of_mul hn)
    rw [h,hv,mul_assoc]
  exact ⟨v,left_ne_zero_of_mul (by rwa [←hm r s]:v*W r s≠0),hm⟩

theorem Plucker.primitive_scale (hp:Plucker B W w) {p u:k[X]} (hn:p≠0)
    (hd:∀r s,p∣u*W r s) : p∣u:=by
  obtain ⟨d,f,g,hf,hg,hfg⟩:=Tensor.root_gcd hn u
  rw [hf] at hn
  have hv:IsUnit f:=by
    apply hp.primitive
    intro i j
    apply hfg.dvd_of_dvd_mul_left
    have he:=hd i j
    rw [hf,hg,mul_assoc] at he
    exact (mul_dvd_mul_iff_left (left_ne_zero_of_mul hn)).mp he
  rw [hf,hg]
  exact mul_dvd_mul_left _ hv.dvd

end Aster71.Plane.Cramer.Flux
end
