import ProximityPrize.SubmissionLower.Dual84
import ProximityPrize.SubmissionLower.LowMixed6979
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace Koala6979.Join03
noncomputable section

open Finset
open P1 (I K node)
open K1_13 (Geom Row PoleData embed extend OrderAt InBox Shape)
open K1_13_2_2 (JetExp gradeWeight oldWeight)
open K1_13_6 (GenericField)
open Koala6978.Jet4.Row4Bank24000
open Koala6978.Jet4.Subcase2bCore
open Koala6978.Jet4.Subcase2b (genToGeo orderAtPrimeGen0 orderAtPrimeGen0_of_isPrime
  orderAtPrimeGen_zero_of_not_mem orderAtPrimeGen_ge_of_mem_symPow
  orderAtPrimeGen_pos_of_mem orderAtPrimeGen_mul height_comap_genToGeo_eq)
open Koala6978.Jet4.Subcase2bRoute (mem_symPow_comap_of_vanishesTo
  exists_sep_pair_of_height_two formallySmooth_residueField_of_height_two
  mem_maxPow_span_irred_iff)
open Koala6977.HigherDetect (Sym sym_iff PrimeCases)
open scoped BigOperators Classical
variable {w:Word} {Γ:Finset K} {s:Messages}
open MvPolynomial (pderiv)
variable {T:Finset Surface} {E:Jets}
variable {wt:Surface → ℕ}


section Delays

/-- Generator divisibility giving an upper bound on a factor's delay. -/
def DelayLE (w:Word) (f:Jets) (d:ℕ):Prop:=
  ∀ r:ℕ,∀ W ∈ Part21.bank w (Part21.limit r),f^(r-d) ∣ Part21.generic W

theorem DelayLE.span {f:Jets} {d:ℕ} (h:DelayLE w f d)
    (r:ℕ) {Q:Jets} (hq:Q ∈ Part21.U w r):f^(r-d) ∣ Q:=by
  let V:Ideal Jets:=Ideal.span {f^(r-d)}
  have hle:Part21.U w r ≤ V.restrictScalars GenericField:=by
    unfold Part21.U Part21.spanAt
    apply Submodule.span_le.mpr
    rintro _ ⟨W,rfl⟩
    exact Ideal.mem_span_singleton.mpr (h r W.val W.property)
  exact Ideal.mem_span_singleton.mp (hle hq)

def ν (f:Jets):= (shape4 f).b + 5 * (shape4 f).j

theorem shape_product (S:Finset Jets) (v:Jets → Jets) (h: ∀ f ∈ S,v f ≠ 0) :
    (shape4 (∏ f ∈ S,v f)).b = ∑ f ∈ S,(shape4 (v f)).b ∧
    (shape4 (∏ f ∈ S,v f)).j = ∑ f ∈ S,(shape4 (v f)).j ∧
    (shape4 (∏ f ∈ S,v f)).t = ∑ f ∈ S,(shape4 (v f)).t:=by
  induction S using Finset.induction_on with
  | empty =>
    simp [shape4,MvPolynomial.weightedTotalDegree,MvPolynomial.support_one]
  | @insert f S hf ih =>
    have ht: ∀ g ∈ S,v g ≠ 0:=fun g hg => h g (mem_insert_of_mem hg)
    have hm:=shape4_mul_eq (h f (mem_insert_self _ _)) (prod_ne_zero_iff.mpr ht)
    rw [prod_insert hf,sum_insert hf,sum_insert hf,sum_insert hf]
    rw [hm.1,hm.2.1,hm.2.2,(ih ht).1,(ih ht).2.1,(ih ht).2.2]
    exact ⟨rfl,rfl,rfl⟩

theorem weight_product (S:Finset Jets) (a:Jets → ℕ) (hn: ∀ f ∈ S,f ≠ 0) :
    ν (∏ f ∈ S,f^(a f)) = ∑ f ∈ S,ν f * a f:=by
  have h:=shape_product S (fun f => f^a f) (fun f hf => pow_ne_zero _ (hn f hf))
  unfold ν
  rw [h.1,h.2.1,Finset.mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro f hf
  change (Part42.caps (f^a f)).b + 5 * (Part42.caps (f^a f)).j =
    ((Part42.caps f).b + 5 * (Part42.caps f).j) * a f
  rw [Part42.caps_pow (hn f hf)]
  unfold K1_13.Shape.scale
  ring

theorem bank_box (i:ℕ) {Q:Jets} (hq:Q ∈ Part21.U w i) :
    InBox (shape4 Q) Part41.bank:=by
  have hs:=Part21.support_spanAt (w:=w) (t:=Part21.limit i) hq
  have hh:Q ∈ Box4Submodule GenericField 32160 13920 4320:=by
    rw [Box4Submodule,MvPolynomial.mem_restrictSupport_iff]
    exact fun m hm => columns_box m (hs hm)
  exact mem_box4Submodule_iff.mp hh

def width (x e:ℕ):=101794 - (x-e)
abbrev scale:ℕ:=10*131^3

theorem delay_layer (S:Finset Jets) (d:Jets → ℕ)
    (hn: ∀ f ∈ S,f ≠ 0)
    (hc: ∀ f ∈ S,∀ g ∈ S,f ≠ g → IsRelPrime f g)
    (hd: ∀ f ∈ S,DelayLE w f (d f)) (i:ℕ) :
    Part42.denom * dim w i ≤
      81 * (width (i * ∑ f ∈ S,ν f) (∑ f ∈ S,ν f * d f))^4:=by
  let D:= ∏ f ∈ S,f^(i-d f)
  have hD:D ≠ 0:=prod_ne_zero_iff.mpr fun f hf => pow_ne_zero _ (hn f hf)
  have div: ∀ Q ∈ Part21.U w i,D ∣ Q:=by
    intro Q hQ
    unfold D
    apply Finset.prod_dvd_of_isRelPrime
    · intro f hf g hg hne
      exact (hc f hf g hg hne).pow
    · exact fun f hf => (hd f hf).span i hQ
  have hw:i * (∑ f ∈ S,ν f) ≤ (∑ f ∈ S,ν f * d f) + ν D:=by
    unfold D
    rw [weight_product S (fun f => i-d f) hn,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro f _
    rw [mul_comm i,← mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  have hu:=Part42.divided_rank (Part21.U w i) (fun _ h => bank_box i h) hD div
  refine hu.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ 4))
  have hsub:i * (∑ f ∈ S,ν f) - (∑ f ∈ S,ν f * d f) ≤ ν D:=by omega
  exact Nat.sub_le_sub_left hsub _

private theorem fifth (x t:ℕ) :
    5*t*x^4 + x^5 ≤ (x+t)^5:=by
  calc
    _ ≤ (5*t*x^4 + x^5) + (10*t^2*x^3 + 10*t^3*x^2 + 5*t^4*x + t^5):=
      Nat.le_add_right _ _
    _ = (x+t)^5:=by ring

/-- Split the step at e. Only the portion to its left uses the support
size. The right endpoint value is a lower sum for the quartic integral. -/
private theorem step (x v e n:ℕ) (hs:n ≤ Part28.supportSize)
    (hr:Part42.denom*n ≤ 81*(width (x+v) e)^4) :
    scale * (v*n) + (scale * ((e-(x+v))*Part28.supportSize) + 81*(width (x+v) e)^5)
      ≤ scale * ((e-x)*Part28.supportSize) + 81*(width x e)^5:=by
  let a:=min v (e-x)
  let b:=v-a
  have split:a+b = v:=by unfold b a; omega
  have gap:a+(e-(x+v)) = e-x:=by unfold a; omega
  have hx:5*b*(width (x+v) e)^4 + (width (x+v) e)^5 ≤ (width x e)^5:=by
    by_cases hz:width (x+v) e = 0
    · simp [hz]
    have he:width x e = width (x+v) e + b:=by
      unfold width at hz ⊢
      unfold b a
      omega
    rw [he]
    exact fifth _ _
  have hright:scale * (b*n) + 81*(width (x+v) e)^5 ≤ 81*(width x e)^5:=by
    calc
      _ = 5*b*(Part42.denom*n) + 81*(width (x+v) e)^5:=by
        unfold scale Part42.denom
        ring
      _ ≤ 5*b*(81*(width (x+v) e)^4) + 81*(width (x+v) e)^5:=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ hr) _
      _ = 81 * (5*b*(width (x+v) e)^4 + (width (x+v) e)^5):=by ring
      _ ≤ _:=Nat.mul_le_mul_left _ hx
  have hleft:scale * (a*n) + scale * ((e-(x+v))*Part28.supportSize) ≤
      scale * ((e-x)*Part28.supportSize):=by
    rw [← mul_add,← gap,add_mul]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hs) _)
  rw [show v*n = a*n+b*n by rw [← add_mul,split],mul_add]
  omega

private theorem telescope (v e:ℕ) (n:ℕ → ℕ) (hs: ∀ i,n i ≤ Part28.supportSize)
    (hr: ∀ i,Part42.denom*n i ≤ 81*(width (i*v) e)^4) (k:ℕ) :
    scale * (v * Part41.prefixMass n k) +
      (scale * ((e-k*v)*Part28.supportSize) + 81*(width (k*v) e)^5) ≤
      scale * (e*Part28.supportSize) + 81*101794^5:=by
  induction k with
  | zero => simp [Part41.prefixMass,width]
  | succ k ih =>
    have h:=hr (k+1)
    rw [Nat.succ_mul k v] at h
    have hn:=step (k*v) v e (n (k+1)) (hs _) h
    rw [Nat.succ_mul k v,show Part41.prefixMass n (k+1) =
      Part41.prefixMass n k + n (k+1) by unfold Part41.prefixMass; rw [sum_range_succ]]
    rw [mul_add v,mul_add scale]
    omega

/-- (6.1) with the sharp coefficient 81. The finite set may include
factors of delay larger than the whole mass divided by the support size. -/
theorem delay_budget (S:Finset Jets) (d:Jets → ℕ)
    (hn: ∀ f ∈ S,f ≠ 0)
    (hc: ∀ f ∈ S,∀ g ∈ S,f ≠ g → IsRelPrime f g)
    (hd: ∀ f ∈ S,DelayLE w f (d f)):Part28.DelayBudget S ν d:=by
  let U:=S.filter fun f => d f * Part28.supportSize ≤ Part28.mass
  have sub:U ⊆ S:=filter_subset _ _
  let v:= ∑ f ∈ U,ν f
  let e:= ∑ f ∈ U,ν f * d f
  have ht:=telescope v e (dim w) (Part21.dim_le w)
    (delay_layer U d (fun f hf => hn f (sub hf)) (fun f hf g hg => hc f (sub hf) g (sub hg))
      (fun f hf => hd f (sub hf))) Part21.layers
  have heq: (∑ f ∈ S,ν f * (Part28.mass - d f * Part28.supportSize)) +
      e * Part28.supportSize = v * Part28.mass:=by
    have eq: (∑ f ∈ U,ν f * (Part28.mass - d f * Part28.supportSize)) =
        ∑ f ∈ S,ν f * (Part28.mass - d f * Part28.supportSize):=by
      apply sum_subset sub
      intro f hf hfu
      have h: ¬ d f * Part28.supportSize ≤ Part28.mass:=
        fun h => hfu (mem_filter.mpr ⟨hf,h⟩)
      rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),mul_zero]
    unfold e v
    rw [← eq,sum_mul,sum_mul,← sum_add_distrib]
    refine sum_congr rfl ?_
    intro f hf
    rw [mul_assoc,← mul_add,Nat.sub_add_cancel (mem_filter.mp hf).2]
  have hm:=Nat.mul_le_mul_left scale (Nat.mul_le_mul_left v (source_mass w))
  change scale * (v * Part28.mass) ≤ _ at hm
  rw [← heq,mul_add] at hm
  unfold Part28.DelayBudget
  change scale * _ ≤ _
  omega

/-- Retain the whole layer mass when every delay in a set has a common upper bound. -/
theorem common_delay_weight (w:Word) (S:Finset Jets) (d:ℕ)
    (hn: ∀ f ∈ S,f ≠ 0)
    (hc: ∀ f ∈ S,∀ g ∈ S,f ≠ g → IsRelPrime f g)
    (hd: ∀ f ∈ S,DelayLE w f d) :
    scale * ((∑ f ∈ S,ν f) * 857501823622682453) ≤
      scale * (((∑ f ∈ S,ν f) * d) * Part28.supportSize) + 81*101794^5:=by
  have hr:=delay_layer S (fun _ => d) hn hc hd
  simp only [← Finset.sum_mul] at hr
  have ht:=telescope _ _ (dim w) (Part21.dim_le w) hr Part21.layers
  exact (Nat.mul_le_mul_left scale (Nat.mul_le_mul_left _ (strong_source_mass w))).trans
    ((Nat.le_add_right _ _).trans ht)

theorem early_weight_tight {f:Jets} (hn:f ≠ 0) (he:Early w f) : ν f ≤ 47:=by
  have h:=common_delay_weight w {f} 14 (by simpa using hn)
    (by simp) (by simpa using (show DelayLE w f 14 from he))
  rw [Finset.sum_singleton] at h
  unfold scale Part28.supportSize at h
  omega

/-- The head and the point factors that still need their extra rate
consume disjoint portions of the same dimension sum. -/
theorem point_credit {f:Jets} (hn:f ≠ 0) (he:Early w f) (S:Finset Jets)
    (hS: ∀ g ∈ S,g ≠ 0) (hc: ∀ g ∈ S,∀ u ∈ S,g ≠ u → IsRelPrime g u)
    (hfu: ∀ g ∈ S,IsRelPrime f g) (hnot:f ∉ S)
    (hd: ∀ g ∈ S,DelayLE w g 89) :
    63 * (12500000000000 * ν f) + 660000000000000 * (∑ g ∈ S,ν g) ≤
      63 * 610000000000000:=by
  let δ:=fun g:Jets => if g=f then 14 else 89
  have cp: ∀ a ∈ insert f S,∀ b ∈ insert f S,a ≠ b → IsRelPrime a b:=by
    intro a ha b hb ne
    rcases mem_insert.mp ha with ea|ha <;> rcases mem_insert.mp hb with eb|hb
    · exact (ne (ea.trans eb.symm)).elim
    · rw [ea]; exact hfu _ hb
    · rw [eb]; exact (hfu _ ha).symm
    · exact hc _ ha _ hb ne
  have sub (g:Jets) (hg:g ∈ S):δ g = 89:=by
    have hne:g ≠ f:=by rintro rfl; exact hnot hg
    simp [δ,hne]
  have t:=delay_layer (w:=w) (insert f S) δ (by
      intro g hg
      rcases mem_insert.mp hg with rfl|hg
      · exact hn
      · exact hS _ hg) cp (by
      intro g hg
      rcases mem_insert.mp hg with rfl|hg
      · simpa [δ] using (show DelayLE w _ 14 from he)
      · rw [sub g hg]; exact hd _ hg)
  have e:(∑ g ∈ S,ν g * δ g) = (∑ g ∈ S,ν g)*89:=by
    rw [sum_mul]
    exact sum_congr rfl fun g hg => by rw [sub g hg]
  simp only [sum_insert hnot,e,show δ f = 14 by simp [δ]] at t
  have bound:=telescope _ _ (dim w) (Part21.dim_le w) t Part21.layers
  have p:scale * ((ν f + ∑ g ∈ S,ν g) * 857501823622682453) ≤
      scale * ((ν f*14+(∑ g ∈ S,ν g)*89)*Part28.supportSize) + 81*101794^5:=
    (Nat.mul_le_mul_left scale (Nat.mul_le_mul_left _ (strong_source_mass w))).trans
      ((Nat.le_add_right _ _).trans bound)
  unfold scale Part28.supportSize at p
  omega

end Delays


section Shapes

theorem shape_eq (f:Jets) :
    (shape4 f).b = Part27.wd Part27.grade f ∧
    (shape4 f).j = Part27.wd Part27.idx f ∧
    (shape4 f).t = Part27.wd Part27.topExp f:=by
  have h₀: (fun m:JetExp => m.sum fun _ c => c) = Part27.grade:=by
    funext m
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_four]
    rfl
  have h₁: (fun m:JetExp => m.weight (fun i:Fin 4 => i.val)) = Part27.idx:=by
    funext m
    rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (fun _ => by simp),Fin.sum_univ_four]
    simp only [Part27.idx,smul_eq_mul,Fin.val_zero,Fin.val_one,Fin.val_two]
    omega
  refine ⟨?_,?_,?_⟩
  · change f.support.sup (fun m => m.sum fun _ c => c) = _
    exact congrArg (fun v => f.support.sup v) h₀
  · change f.support.sup (fun m => m.weight (fun i:Fin 4 => i.val)) = _
    exact congrArg (fun v => f.support.sup v) h₁
  · exact MvPolynomial.degreeOf_eq_sup 3 f

theorem residual_term {f g:Jets} (hf:f ≠ 0) (ht:1 ≤ (shape4 f).t)
    (i:ℕ) (h:InBox (shape4 (f^i * g)) Part41.bank)
    (m:JetExp) (hm:m ∈ g.support) :
    Part28.Residual (shape4 f).b (shape4 f).j i m:=by
  have hg:=MvPolynomial.support_nonempty.mp ⟨m,hm⟩
  have hmul:=shape4_mul_eq (pow_ne_zero i hf) hg
  have hp:shape4 (f^i) = (shape4 f).scale i:=Part42.caps_pow hf i
  rw [hp] at hmul
  have hj:=Koala6978.Jet4.Subcase2bSound.shape4_j_le_two_b_add_t f
  have hthird:Part28.third (shape4 f).b (shape4 f).j ≤ (shape4 f).t:=by
    unfold Part28.third
    omega
  have hcost:=Nat.mul_le_mul_left i hthird
  have hm₁:Part27.grade m ≤ (shape4 g).b:=
    (Finset.le_sup (f:=Part27.grade) hm).trans_eq (shape_eq g).1.symm
  have hm₂:Part27.idx m ≤ (shape4 g).j:=
    (Finset.le_sup (f:=Part27.idx) hm).trans_eq (shape_eq g).2.1.symm
  have hm₃:Part27.topExp m ≤ (shape4 g).t:=
    (Finset.le_sup (f:=Part27.topExp) hm).trans_eq (shape_eq g).2.2.symm
  simp only [InBox,Part41.bank,K1_13.Shape.scale] at h hmul
  unfold Part27.grade at hm₁
  unfold Part27.idx at hm₂
  unfold Part27.topExp at hm₃
  unfold Part28.Residual
  omega

/-- The box test in (6.2), before any retained prime is selected. -/
def Feasible (b j:ℕ):Prop:=
  (b = 0 ∧ j = 0) ∨
  Part28.mass ≤ 14*Part28.supportSize +
    ∑ i ∈ Icc 1 92299,Part28.earlyLayer b j i

theorem quotient_layers {f:Jets} {d:ℕ} (hf:f ≠ 0) (ht:1 ≤ (shape4 f).t)
    (he:DelayLE w f d) :
    ∃ V:ℕ → Submodule GenericField Jets,
      (∀ i,Module.finrank GenericField (V i) = dim w (d+i)) ∧
      ∀ i,∀ g ∈ V i,∀ m ∈ g.support,Part28.Residual (shape4 f).b (shape4 f).j i m:=by
  let L (i:ℕ):=LinearMap.mulLeft GenericField (f^i)
  let V (i:ℕ):= (Part21.U w (d+i)).comap (L i)
  refine ⟨V,?_,?_⟩
  · intro i
    let M:= ((L i).domRestrict (V i)).codRestrict (Part21.U w (d+i))
      (fun g => g.property)
    have inj:Function.Injective M:=by
      intro g h eq
      have eq' :f^i * g.val = f^i * h.val:=congrArg Subtype.val eq
      exact Subtype.ext (mul_left_cancel₀ (pow_ne_zero i hf) eq')
    have surj:Function.Surjective M:=by
      rintro ⟨g,hg⟩
      have h:=he.span (d+i) hg
      rw [Nat.add_sub_cancel_left] at h
      obtain ⟨q,hq⟩:=h
      exact ⟨⟨q,by change f^i * q ∈ Part21.U w (d+i); rwa [← hq]⟩,Subtype.ext hq.symm⟩
    exact (LinearEquiv.ofBijective M ⟨inj,surj⟩).finrank_eq
  · intro i g hg
    exact residual_term hf ht i (bank_box (w:=w) (Q:=f^i*g) (d+i) hg)

theorem early_feasible {f:Jets} (hf:f ≠ 0) (ht:1 ≤ (shape4 f).t)
    (he:Early w f):Feasible (shape4 f).b (shape4 f).j:=by
  obtain ⟨V,hdim,hres⟩:=quotient_layers (w:=w) (d:=14) hf ht he
  refine Or.inr (Part28.early_test _ _ 92299 V ?_ ?_ ?_)
  · have hs:Part27.mass ≤ 14*Part27.sourceSize + ∑ i ∈ range 92299,dim w (14+i+1):=
      shifted_mass_fixed w
    refine hs.trans (Nat.add_le_add_left (le_of_eq ?_) _)
    refine sum_bij (fun i _ => i+1) ?_ ?_ ?_ ?_
    · intro i hi
      have:=mem_range.mp hi
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    · intro i _ j _ eq
      omega
    · intro i hi
      obtain ⟨hl,hu⟩:=mem_Icc.mp hi
      exact ⟨i-1,mem_range.mpr (by omega),by omega⟩
    · intro i _
      rw [hdim,Nat.add_assoc]
  · exact fun i _ => hres i
  · intro i _
    rw [hdim]
    exact Part21.dim_le w _

theorem Head.shape (H:Head w) :
    (shape4 H.product).b = (∑ f ∈ H.factors,(shape4 f).b) ∧
    (shape4 H.product).j = (∑ f ∈ H.factors,(shape4 f).j) ∧
    (shape4 H.product).t = ∑ f ∈ H.factors,(shape4 f).t:=
  shape_product H.factors id (fun f hf => (H.irr f hf).ne_zero)

theorem Head.feasible (H:Head w) (S:Finset Jets) (sub:S ⊆ H.factors) :
    Feasible (∑ f ∈ S,(shape4 f).b) (∑ f ∈ S,(shape4 f).j):=by
  rcases S.eq_empty_or_nonempty with hz | ⟨g,hg⟩
  · rw [hz,sum_empty,sum_empty]
    exact Or.inl ⟨rfl,rfl⟩
  let f:= ∏ a ∈ S,a
  have hn: ∀ a ∈ S,a ≠ 0:=fun a ha => (H.irr a (sub ha)).ne_zero
  have he:=shape_product S id hn
  have ht:1 ≤ (shape4 f).t:=by
    change 1 ≤ (shape4 (∏ a ∈ S,id a)).t
    rw [he.2.2]
    exact Nat.le_trans (H.top g (sub hg)).1
      (single_le_sum (f:=fun a => (shape4 (id a)).t) (fun _ _ => Nat.zero_le _) hg)
  have hd:f ∣ H.product:=Finset.prod_dvd_prod_of_subset _ _ id sub
  have hE:Early w f:=fun i W hW =>
    (pow_dvd_pow_of_dvd hd _).trans (H.early i W hW)
  have h:=early_feasible (prod_ne_zero_iff.mpr hn) ht hE
  change Feasible (shape4 (∏ a ∈ S,id a)).b (shape4 (∏ a ∈ S,id a)).j at h
  rw [he.1,he.2.1] at h
  exact h

end Shapes


section Costs

theorem delay_exists (w:Word) (f:Jets): ∃ d,DelayLE w f d:=by
  refine ⟨Part21.layers,?_⟩
  intro r W hW
  by_cases h:r ≤ Part21.layers
  · rw [Nat.sub_eq_zero_of_le h,pow_zero]
    exact one_dvd _
  · have hm:Part21.generic W ∈ Part21.U w r:=Part21.generator_mem hW
    rw [Part21.exhausted w (lt_of_not_ge h),Submodule.mem_bot] at hm
    rw [hm]
    exact dvd_zero _

def delay (w:Word) (f:Jets):=Nat.find (delay_exists w f)

theorem delay_spec (w:Word) (f:Jets):DelayLE w f (delay w f):=
  Nat.find_spec (delay_exists w f)

/-- Minimality gives an attaining generator, including its true physical
weight. In particular a numerator cut need not use a rational combination. -/
theorem attaining {f:Jets} {e:ℕ} (he:0 < e) (hd:e ≤ delay w f) :
    ∃ (W:Row 4) (r a:ℕ),W ∈ Part21.bank w (Part21.limit r) ∧
      K1_13.TrueWeightLE W 4344999999 ∧ a+e ≤ r ∧
      f^a ∣ Part21.generic W ∧ ¬ f^(a+1) ∣ Part21.generic W:=by
  have hn: ¬ DelayLE w f (delay w f-1):=by
    intro h
    have hle:delay w f ≤ delay w f-1:=Nat.find_min' (delay_exists w f) h
    omega
  unfold DelayLE at hn
  push Not at hn
  obtain ⟨r,W,hW,hfail⟩:=hn
  have hr:delay w f ≤ r:=by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le (by omega:r ≤ delay w f - 1),pow_zero] at hfail
    exact hfail (one_dvd _)
  refine ⟨W,r,r-delay w f,hW,Part21.generator_weight (r:=r) hW,by omega,
    delay_spec w f r W hW,?_⟩
  rwa [show r-(delay w f-1) = r-delay w f+1 by omega] at hfail


private theorem layer_cap {b j i:ℕ} (V:Submodule GenericField Jets)
    (hv: ∀ g ∈ V,∀ m ∈ g.support,Part28.Residual b j i m)
    (hc:Module.finrank GenericField V ≤ Part28.supportSize) :
    Module.finrank GenericField V ≤ Part28.earlyLayer b j i:=by
  unfold Part28.earlyLayer
  split
  · rename_i hx
    have hz:V = ⊥ :=by
      apply eq_bot_iff.mpr
      intro g hg
      change g = 0
      by_contra hn
      obtain ⟨m,hm⟩:=MvPolynomial.support_nonempty.mpr hn
      have hr:=hv g hg m hm
      unfold Part28.Residual at hr
      omega
    rw [hz,finrank_bot]
  · refine le_min hc (le_min (Part28.simplex_dim _ _ ?_) ?_)
    · intro g hg m hm
      have:= (hv g hg m hm).1
      omega
    obtain ⟨C,hC,hsize⟩:=Part28.rect_cover (32160-i*b) (13920-i*j) (4320-i*Part28.third b j)
    have hle:V ≤ MvPolynomial.restrictSupport GenericField (C:Set JetExp):=by
      intro g hg
      rw [MvPolynomial.mem_restrictSupport_iff]
      intro m hm
      apply hC
      have hr:=hv g hg m hm
      unfold Part28.Residual at hr
      unfold Part28.Fits
      omega
    have _:Module.Finite GenericField
        (MvPolynomial.restrictSupport GenericField (C:Set JetExp)):=
      MvPolynomial.restrictSupport_finite C.finite_toSet
    have h:=Submodule.finrank_mono hle
    rw [MvPolynomial.finrank_restrictSupport_finset] at h
    exact h.trans hsize

/-- Individual box test with a variable shift. A failed test proves that
the next integer is a safe lower bound for the derivative price. -/
theorem delay_box {f:Jets} (hf:f ≠ 0) (ht:1 ≤ (shape4 f).t)
    {d:ℕ} (hd:d ≤ Part21.layers)
    (hfail:d * Part28.supportSize +
      (∑ i ∈ range (Part21.layers-d),Part28.earlyLayer (shape4 f).b (shape4 f).j (i+1)) <
      Part28.mass) :
    d < delay w f:=by
  by_contra! h
  have he:DelayLE w f d:=fun r W hW =>
    (pow_dvd_pow _ (Nat.sub_le_sub_left h r)).trans (delay_spec w f r W hW)
  obtain ⟨V,hdim,hres⟩:=quotient_layers hf ht he
  have hs:=source_mass w
  unfold Part41.prefixMass at hs
  rw [← Nat.add_sub_of_le hd,sum_range_add] at hs
  apply hfail.not_ge
  refine hs.trans (Nat.add_le_add ?_ ?_)
  · calc
      _ ≤ ∑ _i ∈ range d,Part28.supportSize:=
        sum_le_sum fun i _ => Part21.dim_le w (i+1)
      _ = _:=by rw [sum_const,card_range,smul_eq_mul]
  · refine sum_le_sum fun i _ => ?_
    rw [Nat.add_assoc,← hdim]
    exact layer_cap (V (i+1)) (hres (i+1)) (by rw [hdim]; exact Part21.dim_le w _)

theorem Head.delay_bound (H:Head w) (f:Jets) (hf:f ∈ H.factors):delay w f ≤ 14:=by
  have hd:f ∣ H.product:=dvd_prod_of_mem (fun x:Jets => x) hf
  have he:DelayLE w f 14:=fun r Q hQ =>
    (pow_dvd_pow_of_dvd hd _).trans (H.early r Q hQ)
  exact Nat.find_min' (delay_exists w f) he

theorem Head.weight_le (H:Head w): (∑ f ∈ H.factors,ν f) ≤ 70:=
  Part28.early_weight H.factors ν (delay w)
    (delay_budget H.factors (delay w) (fun f hf => (H.irr f hf).ne_zero) H.rel
      (fun f _ => delay_spec w f)) H.delay_bound

/-- A shape comparison for an incident factor. The lower branch needs
a linear lift. The positive-top branch needs only a numerical choice of e
and a comparison to the delay on the original word. -/
def Small (H:Head w) (T:Finset Surface) (u:ℕ) (f:Jets) (cost:ℕ):Prop:=
  (∀ P ∈ T,f ∉ P) ∨
  ((shape4 f).t = 0 ∧
    (∃ L:Jets,(shape4 L).t = 1 ∧ InBox (shape4 L) (Part41.lowerBox (shape4 f)) ∧
      ∀ P ∈ T,f ∈ P → L ∈ P ∧ pderiv 3 L ∉ P) ∧
    u * B_A (Part41.chart (Part41.lowerBox (shape4 f))) (Part41.ch (shape4 f))
      (Part41.clip (Part41.lowerBox (shape4 f))) ≤ cost) ∨
  (Irreducible f ∧ 0 < (shape4 f).t ∧ (shape4 f).t < K1.p ∧
    ((∃ e,10 < e ∧ e ≤ delay w f ∧
      u * B_A (Part41.chart (shape4 f)) (Part41.ch (shape4 f))
        (Part41.clip (Part41.residual (shape4 H.product) (e-14))) ≤ (e-3)*cost) ∨
    ((shape4 f).b < K1.p ∧ 313 ≤ (shape4 f).b+5*(shape4 f).j ∧
      u * B_A (Part41.chart (shape4 f)) (Part41.ch (shape4 f))
        (Part41.clip Part41.bank) ≤ 293*cost)))

/-- For an individual medium factor a proper companion also follows from
the simultaneous two-variable comparison. It is not necessary to use
the same companion for different factors on this part of the list. -/
theorem Small.input {H:Head w} {f:Jets} {u cost:ℕ} (hc:Small H T u f cost)
    (hb: ∀ P ∈ T,Branch w P) (ha: ∀ P ∈ T,H.product ∉ P) :
    Part41.DirectInput (data wt hb) u f cost:=by
  rcases hc with hout | hl | ⟨hi,ht,hp,heither⟩
  · exact Or.inl hout
  · exact Or.inr (Or.inl hl)
  rcases heither with ⟨e,he,hd,hprice⟩ | ⟨hdeg,hw,hbill⟩
  case inr =>
    let D := data wt hb
    letI : Infinite GenericField := Infinite.of_injective _ (IsFractionRing.injective (Polynomial Geom) GenericField)
    have hht : ∀ i ∈ D.T,(D.P i).height = 2 := fun P hP => (hb P hP).height
    have hl := Part41.losses_of_prime_cases D columns_down columns_box hht
      (cases_on hb) (by decide : 399 < 766)
    obtain ⟨Q,hQ,hproper⟩ := Part41.escape_large_factor D (Part41.box_volume GenericField)
      columns_down columns_box columns_card Part41.divided_cert hl
      (retained_supply wt hb) hi hdeg hw
    have horder := ((Part41.mem_layer D).mp hQ).2
    have hbox := mem_box4Submodule_iff.mp (Part41.layer_box D columns_box 293 hQ)
    refine Or.inr (Or.inr ⟨hi,ht,hp,Q,1,0,296,296,by decide,by decide,hbox,horder,
      by simp,by simpa only [zero_add,pow_one] using hproper,?_,?_,by simp,?_⟩)
    · exact isRelPrime_one_right
    · exact fun P hP => (hb P hP).prime.one_notMem
    · have hshape : shape4 (1:Jets) = ⟨0,0,0⟩ := by
        simp [shape4,MvPolynomial.weightedTotalDegree,MvPolynomial.support_one]
      rw [hshape]
      exact hbill
  by_cases hout: ∀ P ∈ T,f ∉ P
  · exact Or.inl hout
  push Not at hout
  obtain ⟨P,hP,hmem⟩:=hout
  have hrel:IsRelPrime f H.product:=
    hi.isRelPrime_iff_not_dvd.mpr (fun h => ha P hP (P.mem_of_dvd h hmem))
  obtain ⟨W,r,a,hW,_,hr,hfa,hn⟩:=attaining (by omega:0 < e) hd
  have hm:Part21.generic W ∈ Part21.U w r:=Part21.generator_mem hW
  refine Or.inr (Or.inr ⟨hi,ht,hp,Part21.generic W,H.product,a,e,r,he,hr,
    bank_box r hm,?_,hfa,hn,hrel,ha,?_,hprice⟩)
  · intro Q hQ
    letI:Q.IsPrime:= (hb Q hQ).prime
    exact (sym_iff (P:=Q) (r:=r-3) (f:=Part21.generic W)).mpr
      ((hb Q hQ).retains r W hW)
  · exact (pow_dvd_pow _ (by omega:e-14 ≤ r-14)).trans (H.early r W hW)

def PrefixPrices (H:Head w) (T:Finset Surface) (box:Shape) (cap:ℕ):Prop:=
  ∃ fee:Jets → ℕ,∀ f:Jets,Irreducible f → Part27.Fits box.b box.j box.t f →
    2 ≤ Part27.wd Part27.idx f →
    Small H T 1 f (1920 * fee f + 1919) ∧ box.j * fee f / Part27.wd Part27.idx f ≤ cap

theorem PrefixPrices.cuts {H:Head w} {box:Shape} {cap:ℕ}
    (hc:PrefixPrices H T box cap) (hb: ∀ P ∈ T,Branch w P)
    (ha: ∀ P ∈ T,H.product ∉ P) (mixed:Part41.MixedPairs (data wt hb)) :
    Part27.CutPrices T wt box cap:=by
  obtain ⟨fee,hfee⟩:=hc
  refine ⟨fee,?_⟩
  intro f hi hf hj
  obtain ⟨hs,hr⟩:=hfee f hi hf hj
  refine ⟨?_,hr⟩
  have hc:=Part41.direct_price (data wt hb) mixed hi.ne_zero (hs.input hb ha)
  rw [mul_one] at hc
  change 1920 * Part41.mass (data wt hb) T f ≤ 1920 * fee f + 1919 at hc
  have hm:Part41.mass (data wt hb) T f ≤ fee f:=by omega
  refine le_trans ?_ hm
  change (∑ P ∈ T with f ∈ P,wt P) ≤ ∑ P ∈ T,orderAtPrimeGen0 P f * wt P
  rw [sum_filter]
  apply sum_le_sum
  intro P hP
  split
  · rename_i h
    letI:P.IsPrime:= (hb P hP).prime
    rw [orderAtPrimeGen0_of_isPrime]
    exact Nat.le_mul_of_pos_left _ (orderAtPrimeGen_pos_of_mem P h hi.ne_zero)
  · exact Nat.zero_le _

/-- Factorization and a chart partition for the simultaneous equation.
The two finite index sets number chart groups and occurrences respectively.
The final comparison is strict before rounding down. -/
def Prices (H:Head w) (hb: ∀ P ∈ T,Branch w P) (wt:Surface → ℕ)
    (m u r cap:ℕ) (W:Jets):Prop:=
  ∃ (A:Finset ℕ) (part:ℕ → Finset Surface) (c:ℕ → Shape)
    (big:Jets) (B:Finset ℕ) (f:ℕ → Jets) (cost:ℕ → ℕ),
    T = A.biUnion part ∧ (A:Set ℕ).PairwiseDisjoint part ∧
    (∀ z ∈ A,Part41.CommonChart (data wt hb) (part z) (c z)) ∧
    W = big * (∏ z ∈ B,f z) ∧
    (∀ g:Jets,Irreducible g → g ∣ big → Dual84.Large m (shape4 g).b (shape4 g).j) ∧
    (∀ z ∈ B,Small H T u (f z) (cost z)) ∧
    (∑ z ∈ A,B_A (c z) (Part41.ch (shape4 big)) Part41.bank) +
      (∑ z ∈ B,cost z) < 1920*u*r*(cap+1)

theorem Prices.bound {H:Head w} {hb: ∀ P ∈ T,Branch w P} {m u k r cap:ℕ}
    {W:Jets} (hp:Prices H hb wt m u r cap W) (ha: ∀ P ∈ T,H.product ∉ P)
    (mixed:Part41.MixedPairs (data wt hb)) (mode:Part41.Mode m u k)
    (hn:W ≠ 0) (hbox:InBox (shape4 W) Part41.bank)
    (ho:Part41.OnAll (data wt hb) r W): (∑ P ∈ T,wt P) ≤ cap:=by
  obtain ⟨A,part,c,big,B,f,cost,hc,hdis,hchart,eq,hbig,hsmall,hprice⟩:=hp
  rw [eq] at hn hbox ho
  have:Infinite GenericField:=Infinite.of_injective _ (IsFractionRing.injective (Polynomial Geom) GenericField)
  have h:=Dual84.retained_price (data wt hb) mixed (additive wt hb)
    columns_down columns_box columns_card (fun P hP => (hb P hP).height) (cases_on hb)
    mode (retained_supply wt hb) A part c hc hdis hchart big B f cost hn hbox ho hbig
    (fun z hz => (hsmall z hz).input hb ha)
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (h.trans_lt hprice))

/-- Any one of the four methods suffices at a given early shape. -/
def Strategy (H:Head w) (hb: ∀ P ∈ T,Branch w P) (wt:Surface → ℕ) (cap:ℕ):Prop:=
  (∀ W G:Jets,W ≠ 0 → InBox (shape4 W) Part41.bank →
    Part41.OnAll (data wt hb) 456 W → G ≠ 0 → InBox (shape4 G) ⟨141,61,18⟩ →
    (∀ P ∈ T,G ∈ P) → (Prices H hb wt 350 306 456 cap W ∨ (∑ P ∈ T,wt P) ≤ cap)) ∨
  (InBox ⟨1,3,1⟩ (shape4 H.product) ∧
    ∀ W G:Jets,W ≠ 0 → InBox (shape4 W) (Part41.residual (shape4 H.product) 439) →
    Part41.OnAll (data wt hb) 439 W → G ≠ 0 → InBox (shape4 G) ⟨144,57,17⟩ →
    (∀ P ∈ T,G ∈ P) → Prices H hb wt 313 293 439 cap W) ∨
  (1 ≤ (shape4 H.product).t ∧ (∀ P ∈ T,Part27.FreePair P Part27.primeSize) ∧
    ∃ n:ℕ,Part27.prefixBound (shape4 H.product).b (shape4 H.product).j n < Part27.mass ∧
      (PrefixPrices H T (Part27.rootBox (shape4 H.product).b (shape4 H.product).j n) cap ∨
       let b:= (shape4 H.product).b
       let j:= (shape4 H.product).j
       (b = 23 ∧ j = 8 ∧ n = 1339) ∨ (b = 18 ∧ j = 9 ∧ n = 1264) ∨
       (b = 11 ∧ j = 10 ∧ n = 1158) ∨ (b = 12 ∧ j = 10 ∧ n = 1158)))

theorem Strategy.bound {H:Head w} {hb: ∀ P ∈ T,Branch w P} {cap:ℕ}
    (h:Strategy H hb wt cap) (ha: ∀ P ∈ T,H.product ∉ P)
    (mixed:Part41.MixedPairs (data wt hb)): (∑ P ∈ T,wt P) ≤ cap:=by
  rcases h with full | ⟨hshape,div⟩ | ⟨ht,free,n,hshort,route⟩
  · obtain ⟨W,G,hn,hbW,ho,hg,hbG,hi⟩:=full_blocks wt hb
    rcases full W G hn hbW ho hg hbG hi with hp | hpaid
    · exact hp.bound ha mixed (k:=405) (Or.inl ⟨rfl,rfl,rfl⟩) hn hbW ho
    · exact hpaid
  · obtain ⟨W,G,hn,hbW,ho,hg,hbG,hi⟩:=divided_blocks wt hb H hshape ha
    have h₁:InBox (shape4 W) Part41.bank:=
      ⟨hbW.1.trans (Nat.sub_le _ _),hbW.2.1.trans (Nat.sub_le _ _),
        hbW.2.2.trans (Nat.sub_le _ _)⟩
    exact (div W G hn hbW ho hg hbG hi).bound ha mixed (k:=399)
      (Or.inr ⟨rfl,rfl,rfl⟩) hn h₁ ho
  · have hs:=shape_eq H.product
    rw [hs.2.2] at ht
    rw [hs.1,hs.2.1] at hshort route
    let L:=prefixLayers H.early H.ne ht hb ha
    rcases route with price | endpoint
    · exact Part27.prefix_count L free (fun P hP => (hb P hP).height.le) hshort wt
        (price.cuts hb ha mixed)
    · have he:=Part27.empty_at_endpoints L free hshort endpoint
      rw [he,sum_empty]
      exact Nat.zero_le _

end Costs

end
end Koala6979.Join03
