import ProximityPrize.SubmissionLower.Proof07Geometry
import ProximityPrize.SubmissionLower.Merge03Base
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 20000
namespace Koala6979.Proof07
noncomputable section
open Finset
open K1 (K)
open K1_13 (Geom Shape InBox embed)
open K1_13_6 (GenericField)
open Koala6978.Jet4.Subcase2b
open Koala6978.Jet4.Subcase2bCore
open Koala6978.Jet4.Subcase2bCertBase (baFast_eq_B_A)
open Part41 (chart ch clip bank residual lowerBox mass weight)
open Part19 (Messages6979)
open scoped Classical BigOperators

local instance:CharP Geom K1.p:=charP_of_injective_ringHom embed.injective K1.p
local instance:CharP (Polynomial Geom) K1.p:=
  charP_of_injective_ringHom (Polynomial.C_injective (R:=Geom)) K1.p
local instance:CharP GenericField K1.p:=
  charP_of_injective_ringHom (IsFractionRing.injective (Polynomial Geom) GenericField) K1.p

theorem wd_shape (f:GenJets) :
    (shape4 f).b = Part27.wd Part27.grade f ∧
    (shape4 f).j = Part27.wd Part27.idx f ∧
    (shape4 f).t = Part27.wd Part27.topExp f:=by
  refine ⟨?_,?_,MvPolynomial.degreeOf_eq_sup 3 f⟩
  · change f.support.sup (fun m => m.sum fun _ c => c) = f.support.sup Part27.grade
    congr 1
    funext m
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_four]
    rfl
  · change f.support.sup (fun m => m.weight (fun i:Fin 4 => i.val)) = f.support.sup Part27.idx
    congr 1
    funext m
    rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (fun _ => by simp),Fin.sum_univ_four]
    simp only [Part27.idx,smul_eq_mul,Fin.val_zero,Fin.val_one,Fin.val_two]
    omega

theorem index_range (f:GenJets): (shape4 f).j ≤ 2*(shape4 f).b + (shape4 f).t ∧
    3*(shape4 f).t ≤ (shape4 f).j:=by
  refine ⟨?_,Part42.top_le_index f⟩
  rw [(wd_shape f).2.1,(wd_shape f).1,(wd_shape f).2.2]
  apply Finset.sup_le
  intro m hm
  have hb:Part27.grade m ≤ Part27.wd Part27.grade f:=Finset.le_sup hm
  have ht:Part27.topExp m ≤ Part27.wd Part27.topExp f:=Finset.le_sup hm
  unfold Part27.grade at hb
  unfold Part27.topExp at ht
  unfold Part27.idx Part27.grade Part27.topExp
  omega

theorem fits_shape {s:Shape} {f:GenJets} (hf:Part27.Fits s.b s.j s.t f) :
    InBox (shape4 f) s:=by
  unfold InBox
  rw [(wd_shape f).1,(wd_shape f).2.1,(wd_shape f).2.2]
  exact Part27.fits_iff.mp hf

theorem clip_shape {s:Shape} {f:GenJets} (h:InBox (shape4 f) s) :
    InBox (ch (shape4 f)) (clip s):=by
  have:= (index_range f).2
  simp only [InBox,ch,clip] at h ⊢
  omega

theorem clip_chamber (s:Shape): (clip s).j ≤ (clip s).b ∧ 3*(clip s).t ≤ (clip s).j:=by
  simp only [clip]
  omega

theorem pad_shape {s a:Shape} (h:InBox a s):InBox a (chart s):=
  ⟨h.1.trans (le_max_left _ _),h.2.1.trans (le_max_left _ _),h.2.2⟩

private theorem exact_exponent {a:ℕ} {f W:GenJets} (h: ¬ f^a ∣ W) :
    ∃ n < a,f^n ∣ W ∧ ¬ f^(n+1) ∣ W:=by
  induction a with
  | zero => exact (h (by simp)).elim
  | succ a ih =>
    by_cases ha:f^a ∣ W
    · exact ⟨a,Nat.lt_succ_self _,ha,h⟩
    obtain ⟨n,hn,h'⟩:=ih ha
    exact ⟨n,Nat.lt_succ_of_lt hn,h'⟩

abbrev scale:ℕ:=10*131^3
def width (x y:ℕ):=101794 - (x-y)

private theorem fifth_area (x v:ℕ):5*v*x^4 + x^5 ≤ (x+v)^5:=by
  apply le_trans (Nat.le_add_right _ (10*v^2*x^3+10*v^3*x^2+5*v^4*x+v^5))
  apply le_of_eq
  ring

/-- Integral bound for a tail starting at contact eleven. The offset is
spent once, even when it falls strictly inside an interval of length v. -/
theorem tail_volume (d:ℕ → ℕ) (v y:ℕ) (size: ∀ i,d i ≤ Part27.sourceSize)
    (h: ∀ i,Part42.denom * d i ≤ 81 * width ((i+1)*v) y ^ 4) (k:ℕ) :
    scale * (v * ∑ i ∈ range k,d i) + 81 * width (k*v) y ^ 5 +
      scale * ((y-k*v)*Part27.sourceSize) ≤
    scale * (y*Part27.sourceSize) + 81 * 101794^5:=by
  induction k with
  | zero =>
    simp only [range_zero,sum_empty,mul_zero,zero_mul,zero_add,width,Nat.zero_sub,Nat.sub_zero]
    exact le_of_eq (Nat.add_comm _ _)
  | succ k ih =>
    let a:=min v (y-k*v)
    let b:=v-a
    have hab:a+b = v:=by unfold b a; omega
    have hgap:a + (y-(k+1)*v) = y-k*v:=by rw [Nat.succ_mul]; unfold a; omega
    have hw:5*b*width ((k+1)*v) y ^ 4 + width ((k+1)*v) y ^ 5 ≤ width (k*v) y ^ 5:=by
      by_cases hz:width ((k+1)*v) y = 0
      · simp [hz]
      have he:width (k*v) y = width ((k+1)*v) y + b:=by
        rw [Nat.succ_mul] at hz ⊢
        unfold width at hz ⊢
        unfold b a
        omega
      rw [he]
      exact fifth_area _ _
    have hr:scale*(b*d k) + 81*width ((k+1)*v) y ^ 5 ≤ 81*width (k*v) y ^ 5:=by
      rw [show scale*(b*d k) = 5*b*(Part42.denom*d k) by unfold scale Part42.denom; ring]
      refine (Nat.add_le_add_right (Nat.mul_le_mul_left _ (h k)) _).trans ?_
      rw [show 5*b*(81*width ((k+1)*v) y ^ 4) = 81*(5*b*width ((k+1)*v) y ^ 4) by ring,
        ← mul_add]
      exact Nat.mul_le_mul_left _ hw
    have hl:scale*(a*d k) + scale*((y-(k+1)*v)*Part27.sourceSize) ≤
        scale*((y-k*v)*Part27.sourceSize):=by
      rw [← mul_add,← hgap,add_mul a]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (size k)) _)
    rw [sum_range_succ,mul_add v,show v*d k = a*d k + b*d k by rw [← add_mul,hab],
      mul_add scale,mul_add scale (a*d k)]
    omega

/-- A numerical contradiction test on the two weights, with no
hypothesis on the number of early irreducibles. -/
def Test (a v e:ℕ):Prop:=
  scale * ((v*(e-11))*Part27.sourceSize) + 81*101794^5 <
    scale * ((a+v)*(Part27.mass-10*Part27.sourceSize))

variable {w:Word} {Γ:Finset K} {s:Scalar} {hm:Messages6979 w Γ s}
namespace Retained
variable (D:Retained hm)

def meets (f:GenJets):= ∃ P ∈ D.T,f ∈ P

def labelsOn (f:GenJets):= (D.T.filter fun P => f ∈ P).biUnion D.bin

theorem incidence {f:GenJets} (hf:f ≠ 0) :
    (∑ P ∈ D.T with f ∈ P,(D.bin P).card) ≤ mass D.data D.T f:=by
  change _ ≤ ∑ P ∈ D.T,orderAtPrimeGen0 P f * (D.bin P).card
  rw [sum_filter]
  apply sum_le_sum
  intro P hP
  split
  · rename_i h
    letI:P.IsPrime:=D.prime P hP
    rw [orderAtPrimeGen0_of_isPrime]
    exact Nat.le_mul_of_pos_left _ (orderAtPrimeGen_pos_of_mem P h hf)
  · exact Nat.zero_le _

theorem label_incidence {f:GenJets} (hf:f ≠ 0) :
    D.labelsOn f ⊆ D.paid ∧ (D.labelsOn f).card ≤ mass D.data D.T f:=by
  refine ⟨?_,card_biUnion_le.trans (D.incidence hf)⟩
  intro a ha
  obtain ⟨P,hP,h⟩:=mem_biUnion.mp ha
  exact mem_biUnion.mpr ⟨P,(mem_filter.mp hP).1,h⟩

theorem miss {f:GenJets} (h: ¬ D.meets f):mass D.data D.T f = 0:=by
  apply sum_eq_zero
  intro P hP
  rw [D.data.outside P hP f (fun hf => h ⟨P,hP,hf⟩),zero_mul]

structure Rows (E:GenJets) where
  V:ℕ → Submodule GenericField GenJets
  box: ∀ k,∀ W ∈ V k,InBox (shape4 W) bank
  size: ∀ k,Module.finrank GenericField (V k) ≤ Part27.sourceSize
  supply: ∃ t,Part27.mass ≤ 10*Part27.sourceSize + ∑ k ∈ range t,Module.finrank GenericField (V k)
  order: ∀ k,∀ W ∈ V k,Part41.OnAll D.data (k+8) W
  early: ∀ k,∀ W ∈ V k,E^(k+1) ∣ W
  avoid: ∀ P ∈ D.T,E ∉ P

variable {D} {E f:GenJets}

def ofLayers {b j:ℕ} (L:Part27.Layers E b j D.T)
    (box: ∀ k,∀ W ∈ L.row k,InBox (shape4 W) bank):D.Rows E where
  V:=L.row
  box:=box
  size:=L.size
  supply:=L.supply
  early:=L.divisible
  avoid:=L.avoids
  order k W h P hP:=by
    letI:P.IsPrime:=D.prime P hP
    exact (Koala6977.HigherDetect.sym_iff (P:=P) (r:=k+8) (f:=W)).mpr
      (L.orders P hP k W h)

namespace Rows
variable (R:D.Rows E)

def escapes (f:GenJets) (e:ℕ):Prop:=
  ∃ k,∃ W ∈ R.V k,¬ f^(k+1-(e-11)) ∣ W

include R in
theorem coprime (hf:Irreducible f) (hi:D.meets f):IsRelPrime f E:=by
  obtain ⟨P,hP,hm⟩:=hi
  exact hf.isRelPrime_iff_not_dvd.mpr fun hd => R.avoid P hP (P.mem_of_dvd hd hm)

theorem test_escape (hf:Irreducible f) (hi:D.meets f) {e:ℕ}
    (h:Test (weight E) (weight f) e):R.escapes f e:=by
  have hr:=R.coprime hf hi
  have hE:E ≠ 0:=fun hz => hf.not_isUnit (hr (dvd_refl f) (by rw [hz]; exact dvd_zero _))
  by_contra hn
  have hd (i:ℕ) (W:GenJets) (hw:W ∈ R.V i):f^(i+1-(e-11)) ∣ W:=
    Classical.byContradiction fun h' => hn ⟨i,W,hw,h'⟩
  let d:=fun i => Module.finrank GenericField (R.V i)
  let a:=weight E
  let v:=weight f
  have hv (i:ℕ):Part42.denom*d i ≤ 81*width ((i+1)*(a+v)) (v*(e-11)) ^ 4:=by
    let n:=i+1-(e-11)
    have hdiv (W:GenJets) (hw:W ∈ R.V i):E^(i+1)*f^n ∣ W:=
      (hr.symm.pow_left.pow_right).mul_dvd (R.early i W hw) (hd i W hw)
    have hu:=Part42.divided_rank (R.V i) (R.box i)
      (mul_ne_zero (pow_ne_zero _ hE) (pow_ne_zero n hf.ne_zero)) hdiv
    unfold width
    refine hu.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le_sub_left ?_ _) 4))
    have he:Part42.weight (E^(i+1)*f^n) = (i+1)*a+n*v:=by
      change _ = (i+1)*Part42.weight E + n*Part42.weight f
      unfold Part42.weight
      rw [Part42.caps_mul (pow_ne_zero _ hE) (pow_ne_zero _ hf.ne_zero),
        Part42.caps_pow hE,Part42.caps_pow hf.ne_zero]
      unfold K1_13.Shape.scale K1_13.Shape.plus
      ring
    have hv' : (i+1)*v ≤ (n+(e-11))*v:=Nat.mul_le_mul_right _ (by unfold n; omega)
    rw [add_mul n,mul_comm (e-11)] at hv'
    rw [he,mul_add (i+1) a v]
    omega
  obtain ⟨t,ht⟩:=R.supply
  have hm' :Part27.mass - 10*Part27.sourceSize ≤ ∑ i ∈ range t,d i:=by
    unfold d
    omega
  have hb:=Nat.mul_le_mul_left scale (Nat.mul_le_mul_left (a+v) hm')
  exact (not_lt_of_ge (hb.trans (le_trans (Nat.le_add_right _ _)
    (le_trans (Nat.le_add_right _ _) (tail_volume d (a+v) (v*(e-11)) R.size hv t))))) h

/-- Obtain the actual f-exponent and a single residual equation of
order e−3 at all retained primes. -/
theorem residual_cut (hf:Irreducible f) (hi:D.meets f) (ht:1 ≤ (shape4 f).t)
    (hp: (shape4 f).t < K1.p) {e:ℕ} (he:11 ≤ e) (hex:R.escapes f e) :
    ∃ q:GenJets,q ≠ 0 ∧ IsRelPrime f q ∧
      InBox (shape4 q) (Part41.residual (shape4 E) (e-10)) ∧ Part41.OnAll D.data (e-3) q:=by
  obtain ⟨k,W,hW,hmiss⟩:=hex
  obtain ⟨n,hn,hd,hn'⟩:=exact_exponent hmiss
  have hE:= (pow_dvd_pow E (show e-10 ≤ k+1 by omega)).trans (R.early k W hW)
  exact Part41.derivative_companion D.data hf ht hp (R.box k W hW)
    (Part41.onAll_mono D.data (R.order k W hW) (show e-3+n ≤ k+8 by omega)) hd hn'
    (R.coprime hf hi) R.avoid hE

end Rows

/-- For both direct prices the chart is chosen *after* enlargement. We
only use monotonicity in the two equation slots. -/
theorem top_price (R:D.Rows E) (hf:Irreducible f) (hi:D.meets f)
    (ht:1 ≤ (shape4 f).t) (hp: (shape4 f).t < K1.p)
    {e:ℕ} (he:11 ≤ e) (hex:R.escapes f e) {x y:Shape}
    (hx:InBox (shape4 f) x) (hy:InBox y (shape4 E)) :
    1920*(e-3)*mass D.data D.T f ≤
      B_A (chart x) (clip x) (clip (Part41.residual y (e-10))):=by
  obtain ⟨q,hq,hcop,hb,ho⟩:=R.residual_cut hf hi ht hp he hex
  have hq' :InBox (shape4 q) (Part41.residual y (e-10)):=by
    unfold InBox Part41.residual at hb ⊢
    exact ⟨hb.1.trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hy.1) _),
      hb.2.1.trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hy.2.1) _),
      hb.2.2.trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hy.2.2) _)⟩
  have hs:Part41.through D.data f ⊆ D.T:=fun _ h => ((Part41.mem_through D.data).mp h).1
  have hc:Part41.CommonChart D.data (Part41.through D.data f) (chart x):=
    ⟨le_max_right _ _,ht.trans hx.2.2,le_max_right _ _,f,hf,ht,hp,pad_shape hx,
      fun _ h => ((Part41.mem_through D.data).mp h).2⟩
  change 1920*(e-3)*mass D.data D.data.T f ≤ _
  rw [← Part41.mass_through]
  exact (Part41.price_of_companion D.data D.mixed hs hc hf.ne_zero hq hcop hq'
    (r:=e-3) (fun P h => ho P (hs h))).trans
    (B_A_mono_left hc.1 hc.2.1 hc.2.2.1 (clip_chamber _) (clip_shape hx))

theorem lower_chart (D:Retained hm) (hf:Irreducible f) (hi:D.meets f)
    (ht: (shape4 f).t = 0) (hp: (shape4 f).b < K1.p) {x:Shape}
    (hx:InBox (shape4 f) x) :
    ∃ g:GenJets,Irreducible g ∧ (shape4 g).t = 1 ∧ IsRelPrime f g ∧
      InBox (shape4 g) (lowerBox x) ∧ ∀ P ∈ D.T,f ∈ P → g ∈ P:=by
  obtain ⟨g,hg,hgt,hgb,hinc⟩:=D.lower_lift hf ht hp hi
  have hc:IsRelPrime g f:=by
    apply hg.isRelPrime_iff_not_dvd.mpr
    rintro ⟨a,ha⟩
    have hn:a ≠ 0:=fun h => hf.ne_zero (by rw [ha,h,mul_zero])
    have h:= (shape4_mul_eq hg.ne_zero hn).2.2
    rw [← ha] at h
    omega
  refine ⟨g,hg,hgt,hc.symm,?_,fun P hP hm' => (hinc P hP hm').1⟩
  simp only [InBox,lowerBox] at hgb hx ⊢
  omega

theorem bottom_price (D:Retained hm) (hf:Irreducible f) (hi:D.meets f)
    (ht: (shape4 f).t = 0) (hp: (shape4 f).b < K1.p) {x:Shape}
    (hx:InBox (shape4 f) x) :
    1920 * mass D.data D.T f ≤ B_A (chart (lowerBox x)) (clip x) (clip (lowerBox x)):=by
  obtain ⟨g,hg,hgt,hcop,hgb,hm'⟩:=D.lower_chart hf hi ht hp hx
  have hs:Part41.through D.data f ⊆ D.T:=fun _ h => ((Part41.mem_through D.data).mp h).1
  have hc:Part41.CommonChart D.data (Part41.through D.data f) (chart (lowerBox x)):=
    ⟨le_max_right _ _,le_rfl,le_max_right _ _,g,hg,hgt.ge,by rw [hgt]; decide,
      pad_shape hgb,fun P h => hm' P (hs h) ((Part41.mem_through D.data).mp h).2⟩
  change 1920 * mass D.data D.data.T f ≤ _
  rw [← Part41.mass_through]
  have ho (P) (h:P ∈ Part41.through D.data f) :
      @MemSymbolicPower 4 GenericField _ P (D.prime P (hs h)) 1 g:=by
    letI:P.IsPrime:=D.prime P (hs h)
    exact (Koala6977.HigherDetect.sym_one (P:=P) (f:=g)).mpr
      (hm' P (hs h) ((Part41.mem_through D.data).mp h).2)
  exact (Part41.price_of_companion D.data D.mixed hs hc hf.ne_zero hg.ne_zero hcop hgb
    (r:=1) ho).trans (B_A_mono_left hc.1 hc.2.1 hc.2.2.1 (clip_chamber _) (clip_shape hx))

/-- The only data in this check are integers. Individual witnesses x
can range over rectangles or singletons. -/
def PrefixRate (root early:Shape) (cap:ℕ):Prop:=
  ∀ a:Shape,InBox a root → 1 ≤ a.b → 2 ≤ a.j → 3*a.t ≤ a.j → a.j ≤ 2*a.b+a.t →
    (a.t = 0 → ∃ x:Shape,InBox a x ∧
      root.j * (B_A (chart (lowerBox x)) (clip x) (clip (lowerBox x)) / 1920) / a.j ≤ cap) ∧
    (1 ≤ a.t → ∃ (x:Shape) (e:ℕ),InBox a x ∧ 11 ≤ e ∧
      Test (early.b+5*early.j) (a.b+5*a.j) e ∧
      root.j * (B_A (chart x) (clip x) (clip (Part41.residual early (e-10))) /
        (1920*(e-3))) / a.j ≤ cap)

theorem prefix_cuts (R:D.Rows E) {root:Shape} {cap:ℕ}
    (hb:root.b < K1.p) (ht:root.t < K1.p) (h:PrefixRate root (shape4 E) cap) :
    Part27.CutPrices D.T (fun P => (D.bin P).card) root cap:=by
  refine ⟨mass D.data D.T,?_⟩
  intro g hg hbox hj
  refine ⟨D.incidence hg.ne_zero,?_⟩
  by_cases hi:D.meets g
  · obtain ⟨P,hP,hgP⟩:=hi
    obtain ⟨hgj,hgb⟩:=D.indices hP hg.ne_zero hgP
    have hfit:=fits_shape (s:=root) hbox
    obtain ⟨h₁,h₂⟩:=h (shape4 g) hfit hgb hgj (index_range g).2 (index_range g).1
    rw [← (wd_shape g).2.1]
    by_cases hz: (shape4 g).t = 0
    · obtain ⟨x,hx,hr⟩:=h₁ hz
      have hc:=D.bottom_price hg ⟨P,hP,hgP⟩ hz (hfit.1.trans_lt hb) hx
      rw [mul_comm] at hc
      exact (Nat.div_le_div_right (Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le
        (by decide:0 < 1920)).mpr hc))).trans hr
    have hgt:1 ≤ (shape4 g).t:=Nat.one_le_iff_ne_zero.mpr hz
    obtain ⟨x,e,hx,he,htest,hr⟩:=h₂ hgt
    have hc:=top_price R hg ⟨P,hP,hgP⟩ hgt (hfit.2.2.trans_lt ht) he
      (R.test_escape hg ⟨P,hP,hgP⟩ htest) hx (y:=shape4 E) ⟨le_rfl,le_rfl,le_rfl⟩
    rw [mul_comm (1920*(e-3))] at hc
    exact (Nat.div_le_div_right (Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le
      (show 0 < 1920*(e-3) by omega)).mpr hc))).trans hr
  rw [D.miss hi,mul_zero,Nat.zero_div]
  exact Nat.zero_le _

theorem prefix_payment (D:Retained hm) {b j n cap:ℕ} (L:Part27.Layers E b j D.T)
    (box: ∀ k,∀ W ∈ L.row k,InBox (shape4 W) bank)
    (hs:Part27.prefixBound b j n < Part27.mass)
    (hb: (Part27.rootBox b j n).b < K1.p) (ht: (Part27.rootBox b j n).t < K1.p)
    (rate:PrefixRate (Part27.rootBox b j n) (shape4 E) cap) :
    D.paid.card ≤ cap:=by
  rw [D.paid_card]
  exact Part27.prefix_count L D.free (fun P hP => (D.height P hP).le) hs
    (fun P => (D.bin P).card) (prefix_cuts (ofLayers (D:=D) L box) hb ht rate)

theorem endpoints (D:Retained hm) {b j n:ℕ} (L:Part27.Layers E b j D.T)
    (hs:Part27.prefixBound b j n < Part27.mass)
    (state: (b = 23 ∧ j = 8 ∧ n = 1339) ∨ (b = 18 ∧ j = 9 ∧ n = 1264) ∨
      (b = 11 ∧ j = 10 ∧ n = 1158) ∨ (b = 12 ∧ j = 10 ∧ n = 1158)) :
    D.paid = ∅ :=by
  unfold paid
  simp [Part27.empty_at_endpoints L D.free hs state]

private theorem fee_pos :
    B_A (chart ⟨25,7,2⟩) (clip ⟨25,7,2⟩) (clip (Part41.residual ⟨17,9,1⟩ (290-10))) =
      595691517208485504000:=by
  rw [← baFast_eq_B_A]
  decide +kernel

private theorem fee_low :
    B_A (chart (lowerBox ⟨25,7,0⟩)) (clip ⟨25,7,0⟩) (clip (lowerBox ⟨25,7,0⟩)) =
      166802621136537120:=by
  rw [← baFast_eq_B_A]
  decide +kernel

theorem prefix_rate_17_9 {x:Shape} (hb:x.b = 17) (hj:x.j = 9) (ht:1 ≤ x.t) :
    PrefixRate ⟨25,7,5⟩ x 2522406492244601:=by
  intro a ha hb' hj' htop hindex
  change a.b ≤ 25 ∧ a.j ≤ 7 ∧ a.t ≤ 5 at ha
  constructor
  · intro h
    refine ⟨⟨25,7,0⟩,⟨ha.1,ha.2.1,h.le⟩,?_⟩
    rw [fee_low]
    exact (Nat.div_le_div_left hj' (by decide:0 < 2)).trans (by decide)
  intro h
  have hj3:3 ≤ a.j:=by omega
  refine ⟨⟨25,7,2⟩,290,⟨ha.1,ha.2.1,by change a.t ≤ 2; omega⟩,by decide,?_,?_⟩
  · rw [hb,hj]
    unfold Test scale Part27.mass Part27.sourceSize
    have hv:16 ≤ a.b+5*a.j:=by omega
    omega
  · have he:InBox (clip (Part41.residual x (290-10))) (clip (Part41.residual ⟨17,9,1⟩ (290-10))):=by
      simp only [InBox,clip,Part41.residual,hb,hj]
      omega
    have hle:=B_A_mono_right (g₀:=chart ⟨25,7,2⟩) (by decide) (by decide) (by decide)
      (clip_chamber ⟨25,7,2⟩) he
    rw [fee_pos] at hle
    refine (Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.div_le_div_right hle))).trans ?_
    exact (Nat.div_le_div_left hj3 (by decide:0 < 3)).trans (by decide)

theorem payment_17_9 (D:Retained hm) (L:Part27.Layers E 17 9 D.T)
    (box: ∀ k,∀ W ∈ L.row k,InBox (shape4 W) bank)
    (hs:Part27.prefixBound 17 9 1077 < Part27.mass)
    (hb: (shape4 E).b = 17) (hj: (shape4 E).j = 9) (ht:1 ≤ (shape4 E).t) :
    D.paid.card ≤ 2522406492244601:=by
  refine D.prefix_payment L box hs ?_ ?_ ?_ <;> rw [Part27.crossing_box_17_9]
  · decide
  · decide
  exact prefix_rate_17_9 hb hj ht

end Retained
end
end Koala6979.Proof07
