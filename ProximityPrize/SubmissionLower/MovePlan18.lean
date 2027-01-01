import ProximityPrize.SubmissionLower.ClaimBasis19
import ProximityPrize.SubmissionLower.YCost18
import ProximityPrize.SubmissionLower.WideRows
import ProximityPrize.SubmissionLower.AngularTier18
import ProximityPrize.SubmissionLower.BrDeep19
set_option autoImplicit false
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Contact.DiscMark18
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
open Aster71.Biv High19 Disc18
local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {fam : Family} {ρ : K →+* k} {T T' : Finset K} {R H F : Form k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

variable {a b u w m n d p q h j r L i c f s δ : ℕ}
variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ χ : ι → ℕ}

/-- Costs for a variable local order m−τχ. -/
structure Row where
  a : ℕ
  w : ℕ
  m : ℕ
  tau : ℕ
  base : ℕ
  slope : ℕ
  gain : ℕ

def Row.budget (x : Row) (h : ℕ) := x.m*178286-x.tau*h

def Row.test (b u n r : ℕ) (x : Row) : Bool :=
  decide (b≤x.a ∧ u≤x.w ∧ x.w≤x.a ∧ x.w-u≤x.a-b ∧
    Quote (118023^2) b u x.a x.w n) &&
  Biv.hot (x.a-b) (x.w-u) x.m &&
  Tests.check (fun j => Tests.check (fun v => decide
    (costFast x.a x.w (x.m-x.tau*j) + x.gain*j ≤
      x.base + x.slope*v + costFast (x.a-b) (x.w-u) (x.m-x.tau*j-v)))
    (b+u+1)) (r+1)

def Row.financed (x : Row) (b u h L S U : ℕ) : Prop :=
  262144*x.base + x.slope*S +
    columns (x.a-b) (x.w-u) (x.w-u) 132178 (x.budget h-L) <
    columns x.a x.w x.w 132178 (x.budget h) + x.gain*U

variable {x : Row}

theorem Row.pick (ht : x.test H.totalDegree (Raw.index H) n r=true)
    (hc : Fintype.card ι=262144) (hm : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : ∀ i, μ i≤H.totalDegree+Raw.index H) (hχ : ∀ i,χ i≤r)
    (hz : x.financed H.totalDegree (Raw.index H) h (altitude 132178 H)
      (∑ i,μ i) (∑ i,χ i)) :
    ∃ F∈physical k x.a x.w x.w 132178 (x.budget h), ¬ H ∣ F ∧
      congruent pin msg (fun i => x.m-x.tau*χ i) H F := by
  let δ (i : ι) := finrank k ((physical k x.a x.w x.w 132178 (x.budget h)).map
    (modTest H (pin i) (msg i) (x.a-H.totalDegree) (x.w-Raw.index H) (x.m-x.tau*χ i)))
  have bill (i : ι) : δ i+x.gain*χ i≤x.base+x.slope*μ i := by
    simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ht
    obtain ⟨⟨⟨hb,hu',hw,hw',_⟩,hhot⟩,hfee⟩ := ht
    obtain ⟨t,hmt,hth⟩ := Biv.hot_sound hw' hhot
    have hfee' := Tests.checked hfee (Nat.lt_succ_of_le (hχ i))
    have hf := of_decide_eq_true (Tests.checked hfee' (Nat.lt_succ_of_le (hu i)))
    have hh := modTest_bound (H:=H) (full_box.mpr ⟨le_rfl,le_rfl⟩)
      hb hu' (hm i) hth (show x.m-x.tau*χ i-μ i ≤ t by omega)
      (physical k x.a x.w x.w 132178 (x.budget h)) phys_le
    rw [cost_fast hw,cost_fast hw'] at hh
    unfold δ
    omega
  apply quotient_sum (δ:=δ) (r₀:=fun i => x.m-x.tau*χ i) (fun _ => le_rfl)
  have hs := sum_le_sum (s:=univ) fun i _ => bill i
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,hc,smul_eq_mul,←mul_sum,←mul_sum] at hs
  unfold financed at hz
  omega

def IsMark (ρ : K →+* k) (fam : Family) (T : Finset K) (χ : I → ℕ) (h : ℕ) : Prop :=
  ∀ z∈T, ∃ J : Finset I,J.card=178286 ∧
    (∀ i∈J, ((fam.g z).map ρ).eval (grid ρ i) = word ρ fam i) ∧ (∑ i∈J, χ i)≤h

theorem Row.quote {μ χ : I → ℕ}
    (hA : Atom R H)
    (hT : Full fam jets (toE H) H.totalDegree (Raw.index H) T)
    (g : MidConcrete k fam jets) (fit : Fits fam 132178)
    (hm : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hχ : ∀ i,χ i≤r)
    (hmark : IsMark ρ fam T χ h)
    (ht : x.test H.totalDegree (Raw.index H) n r=true)
    (hz : x.financed H.totalDegree (Raw.index H) h (altitude 132178 H)
      (∑ i,μ i) (∑ i,χ i)) : (T.card:ℚ) < n := by
  obtain ⟨F,hF,hn,he⟩ := x.pick ht IRSProfile.card_index hm
    (fun y => contact_bound hA (hm y).divides) hχ hz
  have hp : Quote (118023^2) H.totalDegree (Raw.index H) x.a x.w n := by
    simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ht
    exact ht.1.1.2.2.2.2
  have hf : F≠0 := fun he => hn (he ▸ dvd_zero H)
  obtain ⟨v,hv⟩ := support_nonempty.mpr hf
  have hpos := (Nat.zero_le _).trans_lt (phys_mem.mp hF _ hv).2
  obtain ⟨hbox,halt⟩ := (physical_iff hpos).mp hF
  refine (hT.mid_intersection g.toMidSetup (mapped_frame hbox)
    (fun ht => hn ((local_dvd hA.prime hA.degree_pos).mp ht)) ?_).trans_lt hp.basic
  intro z hz
  obtain ⟨J,hc,hJ,hx⟩ := hmark z hz
  apply read_zero.mpr
  apply read_congruent (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (fit z (hT.inside hz)))
    hJ he (read_zero.mp (hT.vanishes z hz))
  have hs := sum_shortfall J χ x.tau x.m
  rw [hc] at hs
  have hh := Nat.mul_le_mul_left x.tau hx
  change altitude 132178 F < ∑ i∈J, (x.m-x.tau*χ i)
  unfold budget at halt
  omega

open Scalar7109.Discs
variable {P : Scalar7109.Discs.Biv k} {f₀ : Polynomial k}

theorem trace_height (hp : Irreducible P) (hd : P.natDegree=1) (hf : f₀.natDegree ≤ d) :
    (tr P f₀).natDegree ≤ height d P := by
  have hh := height_le.mp (show height d P ≤ height d P from le_rfl)
  have hl := hh P.natDegree (by rw [Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr hp.ne_zero)
  rw [Polynomial.coeff_natDegree,hd,mul_one] at hl
  have hz : (P.coeff 0).natDegree ≤ height d P := by
    by_cases h₀ : P.coeff 0=0
    · simp [h₀]
    simpa only [mul_zero,add_zero] using hh 0 h₀
  unfold tr
  rw [hd,Nat.cast_one,one_mul,Nat.sub_self]
  exact (Polynomial.natDegree_add_le ..).trans (max_le hz
    ((Polynomial.natDegree_mul_le ..).trans ((Nat.add_le_add_left hf _).trans hl)))

def agree (pin msg : ι → k) (P : Scalar7109.Discs.Biv k) (i : ι) : ℕ :=
  level (pin i) (msg i) 2 P

theorem agree_le (hp : Irreducible P) (hd : P.natDegree=1)
    (pin msg : ι → k) (i : ι) : agree pin msg P i ≤ 1 :=
  (level_cap hp (by omega) _ _).trans_eq hd

theorem subtotal (hp : Irreducible P) (hd : P.natDegree=1)
    (hi : Function.Injective pin) (hf : f₀.natDegree ≤ d) (hn : tr P f₀≠0)
    (J : Finset ι) (hh : ∀ i∈J, f₀.eval (pin i)=msg i) :
    (∑ i∈J,agree pin msg P i) ≤ height d P := by
  have cell (i : ι) (h : i∈J) :
      agree pin msg P i ≤ Polynomial.rootMultiplicity (pin i) (tr P f₀) := by
    have hz := agree_le hp hd pin msg i
    by_cases h0 : agree pin msg P i=0
    · omega
    have he := max_toll (α:=pin i) (β:=msg i) (by omega : 0<P.natDegree)
      hn (by change _≤agree pin msg P i;omega)
    rw [toll,if_pos (hh i h)] at he
    omega
  exact (sum_le_sum cell).trans (roots_bound hi hn
    (fun i _ => Polynomial.pow_rootMultiplicity_dvd ..) |>.trans (trace_height hp hd hf))

theorem mark_tail (hp : Irreducible P) (hd : P.natDegree=1) (fit : Fits fam 132178)
    (ρ : K →+* k) (hT : T ⊆ fam.labels) (hm : n<T.card) :
    ∃ T'⊆T,n≤T'.card ∧ IsMark ρ fam T' (agree (grid ρ) (word ρ fam) P) (height 132178 P) := by
  have choose_mark (U : Finset K) (hu : U⊆T)
      (he : ∀ z∈U,tr P ((fam.g z).map ρ)≠0) :
      IsMark ρ fam U (agree (grid ρ) (word ρ fam) P) (height 132178 P) := by
    intro z hz
    have hi := hT (hu hz)
    obtain ⟨J,hJ,hc⟩ := chosen ρ fam hi
    exact ⟨J,hJ,hc,subtotal hp hd (grid_inj ρ)
      ((Polynomial.natDegree_map_le ..).trans (fit z hi)) (he z hz) J hc⟩
  by_cases hn : ∀ z∈T,tr P ((fam.g z).map ρ)≠0
  · exact ⟨T,Subset.rfl,hm.le,choose_mark T Subset.rfl hn⟩
  push Not at hn
  obtain ⟨z,hz,he⟩ := hn
  refine ⟨T.erase z,erase_subset ..,?_,choose_mark _ (erase_subset ..) ?_⟩
  · rw [card_erase_of_mem hz];omega
  intro y hy hy'
  have ht := hy'.trans he.symm
  rw [tr,tr,hd,Nat.cast_one,one_mul] at ht
  exact (mem_erase.mp hy).1 (fam.inj (hT (mem_erase.mp hy).2) (hT hz)
    (Polynomial.map_injective _ ρ.injective
      (mul_left_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp.ne_zero) (add_left_cancel ht))))

theorem Row.linear {μ : I → ℕ}
    (hA : Atom R H)
    (hT : Full fam jets (toE H) H.totalDegree (Raw.index H) T)
    (g : MidConcrete k fam jets) (fit : Fits fam 132178)
    (hm : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hp : Irreducible P) (hd : P.natDegree=1)
    (hn : 0<n) (ht : x.test H.totalDegree (Raw.index H) n 1=true)
    (hz : x.financed H.totalDegree (Raw.index H) (height 132178 P)
      (altitude 132178 H) (∑ i,μ i) (∑ i,agree (grid ρ) (word ρ fam) P i)) :
    T.card≤n := by
  by_contra! he
  obtain ⟨U,hU,hc,hmk⟩ := mark_tail hp hd fit ρ hT.inside he
  have hl := hT.restrict hU (card_pos.mp (hn.trans_le hc))
  have hh := x.quote hA hl g fit hm (agree_le hp hd _ _) hmk ht hz
  exact hh.not_ge (Nat.cast_le.mpr hc)


end Aster71.Contact.DiscMark18
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.MarkMove18
open Finset Module MvPolynomial Contact Biv Census Banner Koala73.Geometry Koala73.Loom Raw YClip18
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k E Φ:Type} [Field k][Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {a b c e g u w l t s d n m r h L U:ℕ}
 {ι:Type}{pin msg:ι→k}{μ χ:ι→ℕ}{H R:Form k}
 {S:Axis k}{D:Polynomial k}{π:Labels k →ₗ[k] Labels k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
structure Bill where
 base:ℕ
 slope:ℕ
 gain:ℕ
def Bill.test(b u a w l m e r t:ℕ)(x:Bill):Bool:=
 decide (b≤a∧u≤w∧w≤a∧w-u≤a-b∧a≤l) &&
 Biv.hot (a-b) (w-u) m &&
 Tests.check (fun j=>Tests.check (fun v=>decide
  (costFast a w (m-e*(v+t*j))+x.gain*j ≤
   x.base+x.slope*v+costFast (a-b) (w-u) (m-e*(v+t*j)-v)))
  (b+u+1)) (r+1)
def Bill.pays(b u a w l m e t L h n c s U:ℕ)(x:Bill):Prop:=
 let z:=limitAt (131071+h) (L+t*n) m e
 debit l a w b u z h x.base c+(l+1)*(x.slope*s) <
  credit l a w b u z L h+(l+1)*(x.gain*U)
structure Funding(b u a w l m e r t L h n c s U:ℕ) (x:Bill):Prop where
 test:x.test b u a w l m e r t=true
 allowed:Biv.allowed (131071+h) (L+t*n) m e
 whole:L+131071*(a-b)≤limitAt (131071+h) (L+t*n) m e
 paid:x.pays b u a w l m e t L h n c s U
variable{x:Bill}
theorem Funding.bounds(f:Funding b u a w l m e r t L h n c s U x):
  b≤a∧u≤w∧w≤a∧w-u≤a-b∧a≤l:=by
 have h':=f.test
 simp only[Bill.test,Bool.and_eq_true,decide_eq_true_eq] at h'
 exact h'.1.1
variable[Fintype ι][CharP k 2130706433]
theorem Bill.reserve_bound(h:x.test H.totalDegree (Raw.index H) a w l m e r t=true)
  (hH:Raw.Atom R H)(hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hc:Fintype.card ι=262144)(hχ:∀i,χ i≤r)(d n:ℕ):
  columns a w w d n+x.gain*(∑i,χ i)≤262144*x.base+x.slope*(∑i,μ i)+
   finrank k (reserve pin msg (fun i=>m-e*(μ i+t*χ i)) H a w d n):=by
 let q (i:ι):=m-e*(μ i+t*χ i)
 let f (i:ι):=modTest H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (q i)
 let T (i:ι):=Contact.Image (pin i) (q i) ⧸ shadow H (pin i) (msg i)
  (a-H.totalDegree) (w-Raw.index H) (q i)
 let _:∀i,AddCommGroup (T i):=fun i=>by unfold T;infer_instance
 let _:∀i,Module k (T i):=fun i=>by unfold T;infer_instance
 have ht:=simultaneous (V:=physical k a w w d n)
  (W:=reserve pin msg q H a w d n) (P:=T) f (by
   intro F hF hh
   refine in_reserve.mpr ⟨hF,fun i=> ?_⟩
   obtain⟨G,_,hg⟩:=modTest_zero.mp (hh i)
   exact⟨G,hg⟩)
 rw[physical_dim] at ht
 have bill (i:ι):finrank k ((physical k a w w d n).map (f i))+x.gain*χ i ≤
   x.base+x.slope*μ i:=by
  simp only[test,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain⟨⟨⟨hb,hu,hw,hw',_⟩,hhot⟩,hfee⟩:=h
  obtain⟨z,hm,hth⟩:=Biv.hot_sound hw' hhot
  have hj:=Tests.checked hfee (Nat.lt_succ_of_le (hχ i))
  have hf:=of_decide_eq_true (Tests.checked hj (Nat.lt_succ_of_le (contact_bound hH (hp i).divides)))
  have hh:=modTest_bound (H:=H) (full_box.mpr ⟨le_rfl,le_rfl⟩)
   hb hu (hp i) hth (show q i-μ i≤z by unfold q;omega)
   (physical k a w w d n) phys_le
  rw[cost_fast hw,cost_fast hw'] at hh
  unfold f q
  unfold q at hh
  omega
 have hs:=sum_le_sum (s:=univ) fun i _=>bill i
 rw[sum_add_distrib,sum_add_distrib,sum_const,card_univ,hc,smul_eq_mul,←mul_sum,←mul_sum] at hs
 apply(Nat.add_le_add_right ht _).trans
 rw[add_right_comm]
 exact Nat.add_le_add_right hs _
private theorem pay(z a n L h δ c x y t s v r C₀ C₁ T₀ T₁ P₀ P₁ E₀ E₁ A B:ℕ)
  (h₁:(n+h*a)*C₀≤x+(131071+h)*T₀)
  (h₂:(n+h*a)*C₁=y+(131071+h)*T₁+L*C₁)
  (h₃:t+h*(z*T₀)=h*(z*(a*C₀+P₀)+E₀))
  (h₄:s+h*(z*T₁)=h*(z*(a*C₁+P₁)+E₁))
  (h₅:x+B≤262144*δ+A+v)(h₆:z*v+s≤t+r)
  (h₇:z*(n*C₁+131071*T₀+h*P₀+262144*δ+c)+h*E₀+z*A <
   z*(n*C₀+L*C₁+131071*T₁+h*P₁)+h*E₁+z*B):
  z*c+z*y<r:=by
 have hu:=Nat.mul_le_mul_left z h₁
 have hw:=Nat.mul_le_mul_left z h₅
 have hv:=congrArg (z * ·) h₂
 clear h₁ h₂ h₅
 ring_nf at hu hw hv h₃ h₄ h₆ h₇ ⊢
 omega
theorem archive_surplus(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hp:∀P∈rack k l a w,π P∈rack k l a w)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hχ:∀i,χ i≤r)
  (hM:Funding H.totalDegree (Raw.index H) a w l m e r t (altitude (131071+D.natDegree) H)
   D.natDegree n c (∑i,μ i) (∑i,χ i) x):
  let z:=limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H+t*n) m e
  (l+1)*c+(l+1)*columns (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H)
   (131071+D.natDegree) (z+D.natDegree*a-altitude (131071+D.natDegree) H) <
   finrank k (archive pin msg (fun i=>m-e*(μ i+t*χ i)) H D π l a w (131071+D.natDegree)
    (z+D.natDegree*a)):=by
 obtain⟨hb,hu,ha,hw,hl⟩:=hM.bounds
 let h:=D.natDegree
 let L:=altitude (131071+h) H
 let z:=limitAt (131071+h) (L+t*n) m e
 let b:=H.totalDegree
 let u:=Raw.index H
 have h₁:=linear_lower a w (131071+h) (z+h*a)
 have h₂:=residual_columns hM.whole (w-u) h
 have h₃:=full_rank hD ha le_rfl hl
 have h₄:=full_rank hD hw (Nat.sub_le _ _) hl
 have h₅:=Bill.reserve_bound hM.test hh hf hc hχ (131071+h) (z+h*a)
 have h₆:=archive_rank hh hD hb hu hp pin msg (fun i=>m-e*(μ i+t*χ i))
  (131071+h) (z+h*a)
 exact pay (l+1) a z L h x.base c _ _ _ _ _ _ (sizeBox a w) (sizeBox (a-b) (w-u))
  (degBox a w) (degBox (a-b) (w-u)) (derBox a w) (derBox (a-b) (w-u))
  (poleBox a w) (poleBox (a-b) (w-u)) _ _ h₁ h₂ h₃ h₄ h₅ h₆ hM.paid
private theorem stop{y:ℕ}(hh:Atom R H)(hp:principal φ (toE H))
  (hL:YClip18.Ledger φ pin msg μ H D π l a w d n y c)
  {V:Submodule k (Labels k)} [Module.Finite k V]
  (hv:V≤archive pin msg μ H D π l a w d n)
  (hV:0<y→V≤Bevel.shelf k l a w w w (a+w-y))
  {extra:ℕ}(bound:∀last,(∀P∈layer V H l a w d n last,Polynomial.C H∣P) →
   finrank k (layer V H l a w d n last)≤extra)
  (hs:(l+1)*c+extra<finrank k V):False:=by
 obtain⟨last,cost,hc,hpay,hend⟩:=hL
 have hz:=project_faithful hp hh
 have hh':V≤physically k l a w d n:=hv.trans archive_le
 have hroof (P:Labels k) (hP:P∈V):=project_cap φ (physically_le (hh' hP))
 have hstop:∀P∈layer V H l a w d n last,Polynomial.C H∣P:=by
  intro P hP
  exact zero_factor hz (hend _ (enters ⟨hv hP.1,hP.2⟩) (hroof _ hP.1))
 have hlim:∀r<last,layerLimit E (project k φ) (layer V H l a w d n r) (cost r):=by
  intro r hr t f hf hi
  let U:=fleet E (project k φ) (layer V H l a w d n r)
  have h₀:U≤towerSpace φ pin msg μ H D π l a w d n r:=
   Submodule.span_mono (Set.image_mono fun _ h=>⟨hv h.1,h.2⟩)
  have h₁:U≤roof φ l a w (w+1):=by
   apply Submodule.span_le.mpr
   rintro _ ⟨P,hP,rfl⟩
   exact hroof _ hP.1
  have h₂:0<y→U≤Banner.palette l (clipped φ a w (a+w-y)):=by
   intro hy
   apply Submodule.span_le.mpr
   rintro _ ⟨P,hP,rfl⟩
   exact project_clipped φ (hV hy hP.1)
  letI:Module.Finite E U:=Submodule.finiteDimensional_of_le h₁
  have hx:Submodule.span E (Set.range fun i=>project k φ (f i))≤U:=by
   apply Submodule.span_le.mpr
   rintro _ ⟨i,rfl⟩
   exact enters (hf i)
  have ht:=Submodule.finrank_mono hx
  rw[finrank_span_eq_card hi,Fintype.card_fin] at ht
  exact ht.trans (hpay r hr _ h₀ h₁ h₂)
 have hb:=layer_bill hz hlim
 rw[layer_start hh'] at hb
 exact hs.not_ge (hb.trans (Nat.add_le_add hc (bound _ hstop)))
theorem ledger_forbid(hh:Atom R H)(hD:0<D.natDegree)(S:Axis k)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hχ:∀i,χ i≤r)
  (hp:principal φ (toE H))
  (hM:Funding H.totalDegree (Raw.index H) a w l m e r t (altitude (131071+D.natDegree) H)
   D.natDegree n c (∑i,μ i) (∑i,χ i) x)
  (hL:YClip18.Ledger φ pin msg (fun i=>m-e*(μ i+t*χ i)) H D (S.swap l) l a w (131071+D.natDegree)
   (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H+t*n) m e+D.natDegree*a)
   0 c):False:=by
 have hs:=archive_surplus hh hD (S.stable (l:=l)) hf hc hχ hM
 exact stop hh hp hL le_rfl (by omega) (fun _ h=>layer_stop archive_le h) hs
end Aster71.Swell.MarkMove18
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
namespace MarkMove18
variable{χ:I→ℕ}{T:Finset K}(τ:JetTrace18 ρ fam D S)
include τ
theorem hit_mark(hc:DiscMark18.IsMark ρ fam T χ n)(hz₀:z∈T)
  (hz:z∈fam.labels)(hμ:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hv:eval (state ((fam.g z).map ρ)) H=0)
  (hr:eval (state ((fam.g z).map ρ)) (pderiv 3 H)≠0):
  ∃J:Finset I,∃δ:ℕ,J.card=178286∧(∑i∈J,χ i)≤n ∧
   Sprig.Hit (grid ρ) (word ρ fam) J μ H ((fam.g z).map ρ) (locator (grid ρ) J*D)
    (131071+D.natDegree) (178286-(131071+D.natDegree)) δ 47215:=by
 obtain⟨J,hJ,hits,hcap⟩:=hc z hz₀
 have hp:((fam.g z).map ρ).natDegree≤131071+D.natDegree:=(Polynomial.natDegree_map_le ..).trans (τ.fits z hz)
 have hs:=regular_sum (grid_inj ρ) hp hits hμ hr
 change (∑i∈J,μ i)+(131071+D.natDegree)≤altitude (131071+D.natDegree) H+J.card at hs
 have hn:=τ.tight
 have hh:(∑i∈J,μ i)≤altitude (131071+D.natDegree) H+(178286-(131071+D.natDegree)):=by
  omega
 obtain⟨δ,he⟩:=Nat.exists_eq_add_of_le hh
 refine⟨J,δ,hJ,hcap,grid_inj ρ,by omega,hp,?_,hits,?_,hμ,he.symm,hv,hr⟩
 · refine(Polynomial.natDegree_mul_le ..).trans ?_
   rw[locator_degree,hJ]
   omega
 · intro i hi
   rw[Polynomial.eval_mul,(locator_eval _ _ (grid_inj ρ) i).mpr hi,zero_mul]
variable{G:Form k}{η:I→ℕ}{V:Submodule k (Labels k)}
variable{ε:ℕ}
theorem stair
  (hh:(ε=1∧H.degreeOf 3≤1)∨(ε=2∧H.degreeOf 3≤5))
  (hμ:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hη:DiscMark18.IsMark ρ fam T χ n)
  (hφ:principal φ (toE H))
  (ha:Biv.allowed (131071+D.natDegree)
   (altitude (131071+D.natDegree) H+t*n) m e)
  (hb:b=limitAt (131071+D.natDegree)
   (altitude (131071+D.natDegree) H+t*n) m e+D.natDegree*a)
  (hV:V≤archive (grid ρ) (word ρ fam) (fun i=>m-e*(μ i+t*χ i)) H D
   (S.swap l) l a w (131071+D.natDegree) b)
  (hy:y∈fleet E (project k φ) (layer V H l a w (131071+D.natDegree) b r))
  (hz:z∈T)(h₀:z∈hits fam jets H)(hr:eval (jets z) (pderiv 3 (toE H))≠0)
  (h₁:47215*j+D.natDegree*i≤r)(h₂:ε*j≤e):
  y∈Sprig.touch φ (jets z) (algebraMap E Φ (lifted E (ρ z))) i (j+1):=by
 obtain⟨hl,hv⟩:=mem_filter.mp h₀
 rw[pderiv_map] at hr
 obtain⟨J,δ,hc,hcap,ctx⟩:=hit_mark τ hη hz hl hμ (read_zero.mp hv) (mt read_zero.mpr hr)
 have hzero:φ (toE H)=0:=(hφ _).mpr dvd_rfl
 have hne:=mul_ne_zero (locator_ne (grid ρ) J) τ.nonzero
 have hm:(∑i∈J,t*χ i)≤t*n:=by
  rw[←mul_sum]
  exact Nat.mul_le_mul_left t hcap
 have he:b+e*(altitude (131071+D.natDegree) H+t*n+
   (178286-(131071+D.natDegree)))=m*J.card+D.natDegree*a:=by
  rw[hb,hc,←Nat.add_sub_assoc ha.1]
  unfold limitAt
  have:=ha.fee
  omega
 apply(show fleet E (project k φ) (layer V H l a w (131071+D.natDegree) b r) ≤
  Sprig.touch φ (jets z) (algebraMap E Φ (lifted E (ρ z))) i (j+1) from ?_) hy
 apply Submodule.span_le.mpr
 rintro _ ⟨T,hT,rfl⟩
 rcases hh with ⟨rfl,hu⟩ | ⟨rfl,hu⟩
 · exact ctx.neY1 hne hzero hu τ.nonzero (dvd_mul_left ..)
    (fun i _=>τ.sites i) τ.clean (τ.residue z hl) (hV hT.1) hT.2 hm he h₁ h₂
 exact ctx.ndb9 hne hzero hu τ.nonzero (dvd_mul_left ..)
  (fun i _=>τ.sites i) τ.clean (τ.residue z hl) (hV hT.1) hT.2 hm he h₁ h₂
end MarkMove18
end Aster71.Swell
end
end
section
/-! Combining the angular ledger with physical trimming. -/
namespace Aster71.Swell.Flux18
open Finset Module Contact Banner Biv Raw Deck
open scoped Classical
local notation "Coord" => Fin 4
variable{k E Φ ι:Type} [Field k][Field E][Field Φ][Algebra E Φ]
  [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:Form k}{D:Polynomial k}
  {π:Labels k →ₗ[k] Labels k}{pin msg:ι→k}{μ:ι→ℕ}
  {o:Tiers}{N:ℕ→ℕ→Bool}{L:ℕ→ℕ}{P:ℕ→ Polynomial Φ→ Prop}
  {a w b l t d n y:ℕ}
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
theorem trimmed
  (hr:finrank E (roof φ l a w (w+1))≤b)
  (htest:Ledger18.test o N L b l t=true)
  (hbound:∀i y,N i y=true→ ∀U:Submodule E (Polynomial Φ),U≤roof φ l a w (w+1) →
    (∀h∈U,h≠0→ ¬P i h)→finrank E U≤L i)
  (hend:∀h∈roof φ l a w (w+1),h≠0→ P t h)
  (hp:YClip18.Ledger φ pin msg μ H D π l a w d n y o.cap→False):
  ∃i y,N i y=true∧ ∃h∈towerSpace φ pin msg μ H D π l a w d n y,
   h∈roof φ l a w (w+1)∧h≠0∧P i h:=by
 let W:=fun r=>towerSpace φ pin msg μ H D π l a w d n r
 have hw:Antitone W:=by
  intro i j hij
  exact slower hij
 have hle (r:ℕ):W r≤roof φ l a w (w+1):=by
  apply Submodule.span_le.mpr
  rintro _ ⟨h,hh,rfl⟩
  exact project_cap φ (physically_le (archive_le hh.1))
 have hfin (r:ℕ):Module.Finite E (W r):=Submodule.finiteDimensional_of_le (hle r)
 simp only[Ledger18.test,Bool.and_eq_true,decide_eq_true_eq] at htest
 obtain⟨⟨ht,hpath⟩,hcost⟩:=htest
 by_contra! hbad
 have hc:∀i y,N i y=true→finrank E (W y)≤L i:=
  fun i y h=>hbound i y h _ (hle y) (fun v hv he=>hbad i y h v hv (hle _ hv) he)
 have hi:=(Submodule.finrank_mono (hle 0)).trans hr
 have hsum:=(Ledger18.integrate hfin hw hi hpath hc).2.trans hcost
 rw[Nat.Ico_zero_eq_range] at hsum
 refine hp ⟨o.z,_,hsum,?_,?_⟩
 · intro r _ U hu _ _
   letI:=hfin r
   exact Submodule.finrank_mono hu
 intro h hh h₀
 by_contra hn
 exact hbad t _ ht _ hh h₀ hn (hend _ h₀ hn)
end Aster71.Swell.Flux18
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
noncomputable section
namespace Aster71.Swell.BMSmall18
open Contact Banner
variable{b u g p i j:ℕ}{row:Lane18}
def test(o:Tiers)(row:Lane18)(b u a w l e p:ℕ):Bool:=
 decide (0<e∧12*b*a<2130706433∧l<4000000) &&
 Ledger18.test o (Lane18.nodeTest row b u a w l e p)
  (fun k=>(l-k)*Brunn18.degreeCut b u a w (k+1))
  (Direct18.initial a w b u l) l (Angular18.last 6 row.q u w)
end Aster71.Swell.BMSmall18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Swell.MarkMove18
open Finset Module Biv Contact Census Plane Pool Deck Gauge MvPolynomial Koala73.Geometry Koala73.Loom
open Banner Raw Divisor18 BMSmall18
open scoped Classical
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{P₀:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ₀:Derivation ℤ Φ Φ}
 {a b u w n i p l j m e c d:ℕ}{f h:Polynomial Φ}{V:Submodule E (Polynomial Φ)}
 {o:Tiers}{row:Lane18}
variable{q trim:ℕ}
variable{k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][Infinite E][CharP Φ 2130706433]
 {R H:Form k}{D:Polynomial k}{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
 {π:Labels k →ₗ[k] Labels k}{δ:ℕ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
variable{χ:ι→ℕ}{r t:ℕ}{fee:Bill}
theorem interpolate{x:Fin 4→E}(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (S:Axis k)(hlarge:w≤a)(hsmall:w-Raw.index H≤a-H.totalDegree)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hχ:∀i,χ i≤r)(hφ:principal φ (toE H))(hr:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 (toE H))≠0)(hd:Follows φ (toE H) d₀ δ₀)
  (hv:(toE H).totalDegree<2130706433)
  (hg:(toE H).degreeOf 3=2)(hx:eval x (toE H)=0)(hse:eval x (pderiv 3 (toE H))≠0)
  (hb:8≤H.totalDegree)(hb':H.totalDegree≤39)(hu:0<Raw.index H)
  (hQ:width (toE H)≤row.q)(hcheck:test o row H.totalDegree (Raw.index H) a w l e p=true)
  (hM:Funding H.totalDegree (Raw.index H) a w l m e r t (altitude (131071+D.natDegree) H)
   D.natDegree n o.cap (∑i,μ i) (∑i,χ i) fee):
  ∃i y,Lane18.nodeTest row H.totalDegree (Raw.index H) a w l e p i y=true ∧
   ∃h∈towerSpace φ pin msg (fun i=>m-e*(μ i+t*χ i)) H D (S.swap l) l a w (131071+D.natDegree)
   (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H+t*n) m e+D.natDegree*a) y,
   h∈roof φ l a w (w+1)∧h≠0∧Guarded E δ₀ h i:=by
 have h₁:=ledger_forbid hh hD S hf hc hχ hφ hM
 have hne:(toE H)≠0:=base_ne hh.prime.ne_zero
 have h₂:(toE H).totalDegree≤a:=(base_degree _).le.trans hM.bounds.1
 have h₃:idx (toE H)≤w:=(base_index _).le.trans hM.bounds.2.1
 have h₄:w-idx (toE H)≤a-(toE H).totalDegree:=by rw[base_degree,base_index];exact hsmall
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at hcheck
 obtain⟨⟨he,hc',hl⟩,hcheck⟩:=hcheck
 have hsm:12*(toE H).totalDegree*a<2130706433:=by rwa[base_degree]
 have htest:Lane18.nodeTest row H.totalDegree (Raw.index H) a w l e p
   (Angular18.last 6 row.q (Raw.index H) w) o.z=true:=by
  have htest:=hcheck
  simp only[Ledger18.test,Bool.and_eq_true] at htest
  exact htest.1.1
 have hpos:0<Angular18.last 6 row.q (Raw.index H) w:=by
  simp only[Lane18.nodeTest,Bool.and_eq_true,decide_eq_true_eq] at htest
  exact htest.1.1.1
 refine Flux18.trimmed (P:=fun i h=>Guarded E δ₀ h i)
  ?_ hcheck ?_ ?_ h₁
 · rw[roof,palette_dim,Angle18.rank_main hφ hne h₂ h₃ hlarge h₄,base_degree,base_index]
   exact le_rfl
 · intro i y hnode S hs hbad
   have hi:0< i:=by
    simp only[Lane18.nodeTest,Bool.and_eq_true,decide_eq_true_eq] at hnode
    exact hnode.1.1.1
   have hh':=Brunn18.degreeBound hφ hr hn hd hg hx hse
    (by rwa[base_degree]) (by rwa[base_degree]) (by rwa[base_index])
    hlarge h₂ h₃ hi hl hsm hs hbad
   rwa[base_degree,base_index] at hh'
 intro h h₀ hz
 by_contra hbad
 have hfit:=Angular18.Fits.short (φ:=φ) (δ₀:=δ₀) hg hQ (le_rfl:Angle18.width (toE H)≤_)
 have hh:=Angular18.detect hφ hr hn hd hv hfit hpos hsm hl h₀ hz hbad
 rw[base_index] at hh
 exact Angular18.endpoint hφ hr hn hQ h₀ hz hh
end Aster71.Swell.MarkMove18
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open Koala73.Protocol
open Layers Census
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:Rate}{basis:family.Basis}
open Tests
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
open Plane
namespace Direct18
open Lane18
variable{row:Lane18}{ρ:K →+* k₀}
theorem reject
  (hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (run:Runs18 H g.d J I₀ row.s row.t)(ok:Lane18.Allowed b u₁ row)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0)
  (ht₀:1<I₀.card)(ht:2379734000000*(2*(u₁-3)+1)^2*b<I₀.card)
  (hR:ShortEq k₀ H)
  (hd:Follows φ H g.d δ)
  (hcost:1000000*((p:ℚ)+4)<I₀.card)
  (hr:h∈Banner.roof φ l a w (w+1))(h₀:h≠0)(hg:Guarded E δ h k)
  (he':0<e)(hl:l<4000000)
  (hnode:Lane18.nodeTest row b u₁ a w l e p k n=true)(hd':d≤1107)
  (hsl:∀z∈I₀,∀i' j':ℕ,47215*j'+d*i'≤n →
   row.hazard*j'≤e→h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i' (j'+1)):
  False:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 obtain⟨e₀,m,c,hc⟩:=ok.ticket
 obtain⟨B,v,hB,hSet⟩:=nby8 hh g hφ hf ok.positive ok.spacing he ht₀ ht hR
  ok.maximum ok.speed run hc
 obtain⟨μ,τ,κ,hμ,hk₀,hk',hτ,hκ,hx,hb,hc',htoll⟩:=Lane18.node_sound hnode he' hl ok
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hslant:∀z∈I₀,slanted φ (J z) μ τ (algebraMap E Φ (ζ z)) h:=by
  intro z hz i' j' hij
  have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
  have h₂:(d:ℚ)≤κ*μ:=by rw[hx];exact_mod_cast hd'
  have h₃:κ*(μ*τ)<n+1:=hb.trans_lt (by linarith)
  obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47215:ℕ)≤κ)
   h₂ hμ.le h₃ hc' hij
  exact hsl z hz i' j' h₅ h₆
 have hsum:=hSet.siftedJet hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside he))
  le_rfl (show u₁-3+1≤u₁-2 by have:=hh.low;omega) h₀ hr (hl.trans (by decide)) hμ hk₀ hk' hτ
  (one_ne_zero:(1:Polynomial E)≠0) (fun z hzi _ f hfx hder hcopies hne=>
   (hSet.points z hzi).no_gain (isAlgebraic_algebraMap _) hμ (good h₀ hfx).1.ne_zero hne
    (hg f hfx hder hcopies)) hslant
 rw[Lane18.ticket_pair row hB,Lane18.ticket_pair row hB,Polynomial.natDegree_one,Nat.cast_zero,zero_add] at hsum
 exact hcost.not_ge (hsum.trans htoll)
end Direct18
end Aster71.Swell
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Lane18
variable{I₀:Finset K}{row:Lane18}{loss:ℕ}{o:Tiers}
namespace MarkMove18
open BMSmall18
open Deck
variable{δ₀:Derivation ℤ Φ Φ}
theorem forbid{χ:I→ℕ}{fee:Bill}
  (τ:JetTrace18 ρ fam D S)
  (hA:Atom R H)(h:Full fam jets (toE H) H.totalDegree (Raw.index H) I₀)
  (g:MidConcrete k fam jets)(hR:ShortEq k (toE H))
  (hφ:principal φ (toE H))(hf:Fractions φ.toRingHom)
  (hs:I₀⊆hits fam jets H)
  (he:∀z∈I₀,eval (jets z) (pderiv 3 (toE H))≠0)
  (ht₀:1<I₀.card)
  (ht:2379734000000*(2*(Raw.index H-3)+1)^2*H.totalDegree<I₀.card)
  (hd:Follows φ (toE H) g.d δ₀)
  (hrun:Runs18 (toE H) g.d jets I₀ row.s row.t)
  (hdg:(toE H).degreeOf 3=2)(hhz:row.hazard=2)
  (hbl:8≤H.totalDegree)(hbh:H.totalDegree≤39)(hu:0<Raw.index H)
  (hQ:width (toE H)≤row.q)
  (ok:Lane18.Allowed H.totalDegree (Raw.index H) row)
  (hcost:1000000*((p:ℚ)+4)<I₀.card)
  (hp:test o row H.totalDegree (Raw.index H) a w l e p=true)
  (hμ:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))(hχ:∀i,χ i≤r)
  (hη:DiscMark18.IsMark ρ fam I₀ χ n)
  (hf₀:Funding H.totalDegree (Raw.index H) a w l m e r t (altitude (131071+D.natDegree) H)
   D.natDegree n o.cap (∑i,μ i) (∑i,χ i) fee):False:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 obtain⟨_,_,hlarge,hsmall,_⟩:=hf₀.bounds
 have hsep:φ (pderiv 3 (toE H))≠0:=fun h₀=>
  partial_out h.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h₀))
 have hb:(toE H).totalDegree<2130706433:=
  h.degree.le.trans_lt (h.small.trans_lt (by decide))
 obtain⟨z,hz⟩:=h.nonempty
 obtain⟨j,y,hnode,P,hP,hr,hne,hg⟩:=interpolate hA τ.positive S hlarge hsmall
  hμ IRSProfile.card_index hχ hφ hf hsep hd hb hdg (h.vanishes _ hz) (he _ hz) hbl hbh hu hQ hp hf₀
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at hp
 refine Direct18.reject (ρ:=ρ) h g hrun ok hφ hf he ht₀ ht hR hd hcost hr hne hg hp.1.1 hp.1.2.2 hnode τ.tight ?_
 intro z hz i' j' h1 h2
 have heq:(toE H).degreeOf 3=H.degreeOf 3:=by
  rw[degreeOf,degreeOf,degrees_map_of_injective _ (IsFractionRing.injective ..)]
 rw[heq] at hdg
 exact stair τ (.inr ⟨hhz,by omega⟩) hμ hη hφ hf₀.allowed rfl le_rfl hP hz (hs hz) (he _ hz) h1 h2
end MarkMove18
end Aster71.Swell
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {fam:Family} {ρ:K →+* k} {z:K}
 {R H:Form k} {D:Polynomial k} {S:Axis k} {δ γ:ℕ}
 {μ:I→ℕ} {J:Finset I} {P:Polynomial k}
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
 [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
 [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Lane18
variable {I₀:Finset K} {row:Lane18} {loss:ℕ} {o:Tiers}
namespace MarkMove18
open BMSmall18
open Deck
variable {δ₀:Derivation ℤ Φ Φ}
def Burn (b u L h n s U r p:ℕ) (row:Lane18):Prop:=
 ∃(a w l m e t:ℕ) (o:Tiers) (fee:Bill),
  BMSmall18.test o row b u a w l e p=true ∧
  Funding b u a w l m e r t L h n o.cap s U fee
def Plan (b u N L h n s U r:ℕ):Prop:=
 ∃(m₀ p:ℕ) (row:Lane18),720*m₀+Angular18.screenRate b u≤720*N ∧
  Lane18.Allowed b u row∧Grant18 b u m₀ p 0∧Grant18 b u m₀ (p+1) 0 ∧
  Burn b u L h n s U r p row∧row.hazard=2∧row.q=u ∧
  row.s=2*max b 8-4∧row.t=2*max u 7-10
def Mark (ρ:K →+* k) (fam:Family) (χ:I→ℕ) (n:ℕ):Prop:=
 ∀(T:Finset K),T⊆fam.labels→ ∀m<T.card,
  ∃T'⊆T,m≤T'.card∧DiscMark18.IsMark ρ fam T' χ n
theorem unmarked (ρ:K →+* k) (fam:Family):Mark ρ fam (fun _=>0) 0:=by
 intro T hT m hm
 refine⟨T,Subset.rfl,hm.le,?_⟩
 intro z hz
 obtain⟨J,hc,hh⟩:=chosen ρ fam (hT hz)
 exact⟨J,hc,hh,by simp⟩
open Scalar7109.Discs
theorem linear_mark {P:Scalar7109.Discs.Biv k}
  (hp:Irreducible P) (hd:P.natDegree=1)
  (fit:Contact.Fits fam 132178) (ρ:K →+* k):
  Mark ρ fam (DiscMark18.agree (grid ρ) (word ρ fam) P) (Disc18.height 132178 P):=
 fun _ hT _ hm=>DiscMark18.mark_tail hp hd fit ρ hT hm
variable {G:MvPolynomial Coord E} {χ:I→ℕ} {N:ℕ}
local notation "screen" => visible (toE H) G jets (hits fam jets H)
theorem solo_visible
  (τ:JetTrace18 ρ fam D S)
  (hh:Raw.Rich fam jets R H N) (g:MidConcrete k fam jets)
  (hφ:principal φ (toE H)) (hf:Fractions φ.toRingHom)
  (hd:Follows φ (toE H) g.d δ₀)
  (hdg:(toE H).degreeOf 3=2)
  (hbl:8≤H.totalDegree) (hbh:H.totalDegree≤39) (hu:0<Raw.index H)
  (hG:G∈flat.frame E (H.totalDegree-2) (Raw.index H-6)) (hno:¬ (toE H)∣G)
  (hrun:Runs18 (toE H) g.d jets screen (2*max H.totalDegree 8-4) (2*max (Raw.index H) 7-10))
  (hμ:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hχ:∀i,χ i≤r) (hmark:Mark ρ fam χ n)
  (hplans:Plan H.totalDegree (Raw.index H) N (altitude (131071+D.natDegree) H)
   D.natDegree n (∑i,μ i) (∑i,χ i) r)
  (hj:j≤1100000000)
  (hh₁:altitude (131071+D.natDegree) H≤j):False:=by
 obtain⟨m₀,p,row,hcost,hok,hc,hc',⟨a,w,l,m,e,t,o,fee,hcheck,hfund⟩,hz,hq,hs',ht'⟩:=hplans
 have hQ:width (toE H)≤row.q:=hq.symm ▸ (width_bound _).trans hh.full.index.le
 rw[←hs',←ht'] at hrun
 have hv:=Angular18.regular hc' hh.full g.toMidSetup hh.large hcost hG hno
 have hs:screen⊆hits fam jets H:=(filter_subset _ _).trans (filter_subset _ _)
 obtain⟨T,hT,hcard,hmark'⟩:=hmark _ (hs.trans hh.full.inside) _ hv
 have hv':0+1000000*(p+4)<T.card:=
  (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (show p+4<p+1+4 by omega) (by decide:0<1000000)) 0).trans_le hcard
 have ht:=hc.large.trans_lt hv'
 have h':=hh.full.restrict (hT.trans hs) (card_pos.mp (lt_trans (by decide) ht))
 have hR:ShortEq k (toE H):=
  (polyBox_map (E:=E) (altitude_iff.mp hh₁)).short hj ((base_degree H).le.trans hh.full.small)
 have he:∀z∈T,eval (jets z) (pderiv 3 (toE H))≠0:=
  fun _ hz=>(mem_filter.mp (mem_filter.mp (hT hz)).1).2
 have hrun':Runs18 (toE H) g.d jets T row.s row.t:=by
  obtain⟨M,hreg,ht⟩:=hrun
  exact⟨M,fun z hz=>hreg z (hT hz),ht⟩
 rw[zero_add] at hv'
 exact forbid τ hh.toAtom h' g hR hφ hf (hT.trans hs) he ((by decide:1<10000000000000000).trans ht)
  (hc.smooth.trans_lt (by rwa[zero_add])) hd hrun' hdg hz hbl hbh hu hQ hok (by exact_mod_cast hv')
  hcheck hμ hχ hmark' hfund
end MarkMove18
end Aster71.Swell
end
end
