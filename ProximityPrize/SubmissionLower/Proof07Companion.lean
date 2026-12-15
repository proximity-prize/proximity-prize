import ProximityPrize.SubmissionLower.Proof07Charts
import ProximityPrize.SubmissionLower.Jet4_Subcase2bRoute

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 16000
namespace Koala6979.Proof07
noncomputable section

open Finset
open K1 (K)
open K1_13 (Shape InBox Geom embed)
open K1_13_6 (GenericField cycleLength)
open Koala6978.Jet4.Subcase2b (GenJets genToGeo)
open Koala6978.Jet4.Subcase2bCore
open Koala6978.Jet4.Subcase2bRoute (exists_sep_pair_of_height_two formallySmooth_residueField_of_height_two)
open Part41 (weight mass bank ch chart clip residual lowerBox)
open Part19 (Messages6979)
open scoped Classical BigOperators

local instance:Fact (Nat.Prime K1.p):= ⟨Koala6978.Jet4.AlgGeo.k1_p_prime⟩
local instance:CharP Geom K1.p:=charP_of_injective_ringHom embed.injective K1.p
local instance:CharP (Polynomial Geom) K1.p:=
  charP_of_injective_ringHom (Polynomial.C_injective (R:=Geom)) K1.p
local instance:CharP GenericField K1.p:=
  charP_of_injective_ringHom (IsFractionRing.injective (Polynomial Geom) GenericField) K1.p
local instance:Infinite GenericField:=
  Infinite.of_injective (algebraMap (Polynomial Geom) GenericField)
    (IsFractionRing.injective (Polynomial Geom) GenericField)

def debit (p:ℕ) (x:Shape):=min x.b (p*x.j/13920)
def smallCost (p:ℕ) (v x:Shape):=v.b*debit p x + v.j*x.j

theorem debit_bound (p:ℕ) (x:Shape) :
    debit p x ≤ x.b ∧ 13920*debit p x ≤ p*x.j:=by
  unfold debit
  omega

theorem small_mul (p:ℕ) (v:Shape) {f g:GenJets} (hf:f ≠ 0) (hg:g ≠ 0) :
    smallCost p v (shape4 f) + smallCost p v (shape4 g) ≤ smallCost p v (shape4 (f*g)):=by
  obtain ⟨hb,hj,_⟩:=shape4_mul_eq hf hg
  have hc:debit p (shape4 f) + debit p (shape4 g) ≤ debit p (shape4 (f*g)):=by
    have ha:=debit_bound p (shape4 f)
    have hb' :=debit_bound p (shape4 g)
    unfold debit
    rw [hb,hj,mul_add]
    unfold debit at ha hb'
    omega
  unfold smallCost
  rw [hj,mul_add v.j]
  have h:=Nat.mul_le_mul_left v.b hc
  rw [mul_add] at h
  omega

theorem weight_mono {f g:GenJets} (hg:g ≠ 0) (hd:f ∣ g):weight f ≤ weight g:=
  Nat.add_le_add (divisor_box hg hd).1 (Nat.mul_le_mul_left _ (divisor_box hg hd).2.1)

/-- Split by the weight of prime divisors. A prime can be encountered
more than once in this induction. -/
theorem split_weight (m:ℕ) (W:GenJets) (hw:W ≠ 0) :
    ∃ H R:GenJets,W = H*R ∧
      (∀ g:GenJets,Irreducible g → g ∣ H → m ≤ weight g) ∧
      (∀ g:GenJets,Irreducible g → g ∣ R → weight g < m):=by
  induction W using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hw rfl).elim
  | h₂ u hu =>
    refine ⟨1,u,(one_mul u).symm,?_,?_⟩
    · exact fun _ hg hd => (hg.not_isUnit (isUnit_of_dvd_one hd)).elim
    exact fun _ hg hd => (hg.not_isUnit (isUnit_of_dvd_unit hd hu)).elim
  | h₃ a f ha hf ih =>
    obtain ⟨H,R,he,hH,hR⟩:=ih ha
    by_cases h:m ≤ weight f
    · refine ⟨f*H,R,by rw [he,mul_assoc],?_,hR⟩
      intro g hg hd
      rcases hg.prime.dvd_or_dvd hd with hgf | hgH
      · exact h.trans (weight_mono hg.ne_zero (hg.dvd_symm hf.irreducible hgf))
      exact hH g hg hgH
    refine ⟨H,f*R,by rw [he,mul_left_comm],hH,?_⟩
    intro g hg hd
    rcases hg.prime.dvd_or_dvd hd with hgf | hgR
    · exact (weight_mono hf.ne_zero hgf).trans_lt (lt_of_not_ge h)
    exact hR g hg hgR

def smallBox (x:Shape):Shape:= ⟨x.b,x.j,x.j/3⟩

/-- Price verification is purely a finite shape calculation. No
geometric family, factorization or order occurs in these tests. -/
def SmallCheck (m u p:ℕ) (v y:Shape) (e:Shape → ℕ):Prop:=
  ∀ x:Shape,Eligible bank x → x.b + 5*x.j < m →
    (x.t = 0 → u * B_A (chart (lowerBox x)) (clip x) (clip (lowerBox x)) ≤ smallCost p v x) ∧
    (1 ≤ x.t → 11 ≤ e x ∧ u * B_A (chart (smallBox x)) (clip (smallBox x))
      (clip (Part41.residual y (e x-10))) ≤ (e x-3) * smallCost p v x)

namespace Retained
variable {w:Word} {Γ:Finset K} {s:Scalar} {hm:Messages6979 w Γ s}
variable {D:Retained hm} {E:GenJets}

/-- Only delays not supplied by the two-factor volume proof remain.
For e=11 this is exactly the exclusion of early factors. -/
def Exceptions (R:D.Rows E) (m:ℕ) (e:Shape → ℕ):Prop:=
  ∀ f:GenJets,Irreducible f → D.meets f → 1 ≤ (shape4 f).t → weight f < m →
    ¬ Test (weight E) (weight f) (e (shape4 f)) → R.escapes f (e (shape4 f))

theorem small_prime (R:D.Rows E) {m u p:ℕ} {v y:Shape} {e:Shape → ℕ}
    (test:SmallCheck m u p v y e) (hy:InBox y (shape4 E)) (hex:Exceptions R m e)
    {f:GenJets} (hf:Irreducible f) (hb:InBox (shape4 f) bank) (hs:weight f < m) :
    1920*u*mass D.data D.T f ≤ smallCost p v (shape4 f):=by
  by_cases hi:D.meets f
  case neg => rw [D.miss hi,mul_zero]; exact Nat.zero_le _
  have he:Eligible bank (shape4 f):=by
    obtain ⟨P,hP,hfP⟩:=hi
    obtain ⟨hj,hb'⟩:=D.indices hP hf.ne_zero hfP
    exact ⟨hb,hb',hj,(index_range f).2,(index_range f).1⟩
  obtain ⟨h1,h2⟩:=test _ he hs
  by_cases hz: (shape4 f).t = 0
  · have h:=D.bottom_price hf hi hz (hb.1.trans_lt (by decide:bank.b < K1.p))
      (x:=shape4 f) ⟨le_rfl,le_rfl,le_rfl⟩
    rw [mul_comm 1920 u,mul_assoc]
    exact (Nat.mul_le_mul_left _ h).trans (h1 hz)
  have ht:=Nat.one_le_iff_ne_zero.mpr hz
  obtain ⟨hd,hcost⟩:=h2 ht
  have hw:R.escapes f (e (shape4 f)):=by
    by_cases h:Test (weight E) (weight f) (e (shape4 f))
    · exact R.test_escape hf hi h
    exact hex f hf hi ht hs h
  have hx:InBox (shape4 f) (smallBox (shape4 f)):=
    ⟨le_rfl,le_rfl,by have:= (index_range f).2; change (shape4 f).t ≤ (shape4 f).j / 3; omega⟩
  have h:=top_price R hf hi ht (hb.2.2.trans_lt (by decide:bank.t < K1.p)) hd hw hx hy
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < e (shape4 f)-3 by omega)
  rw [show (e (shape4 f)-3)*(1920*u*mass D.data D.T f) =
    u*(1920*(e (shape4 f)-3)*mass D.data D.T f) by ring]
  exact (Nat.mul_le_mul_left _ h).trans hcost

theorem all_small (R:D.Rows E) {m u p:ℕ} {v y:Shape} {e:Shape → ℕ}
    (test:SmallCheck m u p v y e) (hy:InBox y (shape4 E)) (hex:Exceptions R m e)
    (F:GenJets) (hn:F ≠ 0) (hb:InBox (shape4 F) bank)
    (hs: ∀ g:GenJets,Irreducible g → g ∣ F → weight g < m) :
    1920*u*mass D.data D.T F ≤ smallCost p v (shape4 F):=by
  induction F using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hn rfl).elim
  | h₂ a ha =>
    change 1920*u*mass D.data D.data.T a ≤ _
    rw [Part41.mass_unit D.data ha,mul_zero]
    exact Nat.zero_le _
  | h₃ a f ha hf ih =>
    have hbox {g:GenJets} (hd:g ∣ f*a):InBox (shape4 g) bank:=by
      have h:=divisor_box hn hd
      exact ⟨h.1.trans hb.1,h.2.1.trans hb.2.1,h.2.2.trans hb.2.2⟩
    have h1:=small_prime R test hy hex hf.irreducible (hbox (dvd_mul_right _ _))
      (hs f hf.irreducible (dvd_mul_right _ _))
    have h2:=ih ha (hbox (dvd_mul_left _ _))
      (fun g hg hd => hs g hg (hd.trans (dvd_mul_left _ _)))
    change 1920*u*mass D.data D.data.T (f*a) ≤ _
    rw [Part41.mass_mul D.data D.additive hf.ne_zero ha,mul_add]
    exact (Nat.add_le_add h1 h2).trans (small_mul p v hf.ne_zero ha)

/-- The native alternatives for a retained geometric component follow
from the small length of its closed fibre. -/
def Thin (D:Retained hm):Prop:=
  ∀ P,∀ hP:P ∈ D.T,cycleLength (((D.over P).comap genToGeo).map genToGeo)
    (D.over P) (D.good P hP).hZ_prime < (K1.p:ℕ∞)

private theorem cases_at {«Z» :Site} (hp: «Z».IsPrime) (hh: «Z».height = 2)
    (hl:cycleLength ((«Z».comap genToGeo).map genToGeo) «Z» hp < (K1.p:ℕ∞))
    (h: («Z».comap genToGeo).IsPrime) :
    @Koala6977.HigherDetect.PrimeCases GenericField _ («Z».comap genToGeo) h:=by
  letI: («Z».comap genToGeo).IsPrime:=h
  obtain ⟨i,f,j,g,hf,hdf,hg,hdg,_⟩:=
    exists_sep_pair_of_height_two (q:=K1.p) hp hh hl
  exact Or.inl ⟨formallySmooth_residueField_of_height_two (q:=K1.p) hp hh hl,
    Koala6977.Shadow.minor_of_sep_pair _ i f j g hf hdf hg hdg⟩

theorem prime_cases (h:D.Thin) (P:Surface) (hP:P ∈ D.T) :
    @Koala6977.HigherDetect.PrimeCases GenericField _ P (D.prime P hP):=by
  suffices ∀ hp:P.IsPrime,@Koala6977.HigherDetect.PrimeCases GenericField _ P hp from
    this (D.prime P hP)
  rw [← D.back P hP]
  exact cases_at (D.good P hP).hZ_prime (D.good P hP).hZ_ht (h P hP)

structure Source (D:Retained hm) (J:Part41.Columns):Prop where
  down:Part41.Down J
  box:Part41.BankColumns J
  count:J.card = Part41.supportSize
  thin:D.Thin
  rows: ∃ U:ℕ → Submodule GenericField GenJets,
    (∀ i,∀ W ∈ U i,W.support ⊆ J ∧ Part41.OnAll D.data (i-3) W) ∧
    ∃ t,Part41.sourceMass ≤ Part41.prefixMass (fun i => Module.finrank GenericField (U i)) t

variable {J:Part41.Columns}

theorem Source.supply (h:D.Source J) :
    ∃ t,Part41.sourceMass - 3*Part41.supportSize ≤ Part41.prefixMass (Part41.ranks D.data J) t:=by
  obtain ⟨U,hu,hs⟩:=h.rows
  exact Part41.supply_from_rows D.data h.count U 3 hu hs

theorem large_product (h:D.Source J) {m u k:ℕ} (mode:Part41.Mode m u k)
    {r v:Shape} (pack:Packing r v) (hp:r.b < K1.p) (ht:r.t < K1.p)
    {G:GenJets} (hg:G ≠ 0) (hbox:InBox (shape4 G) r) (hon: ∀ P ∈ D.T,G ∈ P)
    {H:GenJets} (hn:H ≠ 0) (hb: (shape4 H).b < K1.p)
    (hl: ∀ g:GenJets,Irreducible g → g ∣ H → m ≤ weight g) :
    1920*u*mass D.data D.T H ≤ dot v (ch (shape4 H)):=by
  obtain ⟨A,part,fit,eq,dis,chart'⟩:=D.charts hg hbox hp ht hon
  have hbig:=Part41.large_price D.data D.mixed h.down h.box h.count D.height
    (prime_cases h.thin) mode h.supply A part (fun f => coverChart r (shape4 f))
    eq dis chart' hn hb hl
  exact hbig.trans (packing_sum A shape4 fit pack (ch (shape4 H))
    ⟨le_max_right _ _,(index_range H).2⟩)

/-- The same branch order pays the entire product. The two kinds of
factors may meet the very same surfaces. -/
theorem payment (R:D.Rows E) (src:D.Source J) {m u k p d:ℕ} (mode:Part41.Mode m u k)
    {r v y «X» :Shape} {e:Shape → ℕ} (pack:Packing r v)
    (small:SmallCheck m u p v y e) (hy:InBox y (shape4 E)) (hex:Exceptions R m e)
    (hp:r.b < K1.p) (ht:r.t < K1.p) (hbank:InBox «X» bank)
    (gap:p = 13920 ∨ (p = 32160 ∧ «X» = bank))
    {G:GenJets} (hg:G ≠ 0) (hbox:InBox (shape4 G) r) (hon: ∀ P ∈ D.T,G ∈ P)
    {W:GenJets} (hw:W ≠ 0) (hb:InBox (shape4 W) «X») (ho:Part41.OnAll D.data d W) :
    1920*u*d*D.paid.card ≤ dot v (clip «X»):=by
  obtain ⟨H,F,he,hbig,hsmall⟩:=split_weight m W hw
  subst W
  obtain ⟨hh,hf⟩:=mul_ne_zero_iff.mp hw
  obtain ⟨b,j,t⟩:=shape4_mul_eq hh hf
  have hb' :InBox (shape4 F) bank:=by
    unfold InBox at hb hbank ⊢
    omega
  have hh' : (shape4 H).b < K1.p:=by
    have:=hb.1.trans hbank.1
    exact (show (shape4 H).b ≤ bank.b by omega).trans_lt (by decide)
  have h1:=large_product src mode pack hp ht hg hbox hon hh hh' hbig
  have h2:=all_small R small hy hex F hf hb' hsmall
  have h3:d*D.paid.card ≤ mass D.data D.T (H*F):=by
    rw [D.paid_card,mul_sum]
    exact sum_le_sum fun P hP =>
      Nat.mul_le_mul_right _ (D.data.order P hP d _ hw (ho P hP))
  rw [mul_assoc (1920*u) d]
  refine (Nat.mul_le_mul_left _ h3).trans ?_
  change 1920*u*mass D.data D.data.T (H*F) ≤ _
  rw [Part41.mass_mul D.data D.additive hh hf,mul_add]
  refine (Nat.add_le_add h1 h2).trans ?_
  have hc:=debit_bound p (shape4 F)
  have hbc:max (shape4 H).b (shape4 H).j + debit p (shape4 F) ≤ max «X».b «X».j:=by
    unfold InBox at hb
    rcases gap with rfl | ⟨rfl,rfl⟩
    · omega
    · dsimp only [bank] at hb ⊢
      omega
  have hjc: (shape4 H).j + (shape4 F).j ≤ «X».j:=j.ge.trans hb.2.1
  have htc: (shape4 H).t ≤ min «X».t («X».j/3):=by
    have:= (index_range H).2
    have:=hb.2.2
    omega
  have hc1:=Nat.mul_le_mul_left v.b hbc
  have hc2:=Nat.mul_le_mul_left v.j hjc
  have hc3:=Nat.mul_le_mul_left v.t htc
  rw [mul_add] at hc1 hc2
  simp only [dot,ch,clip,smallCost]
  omega

def vFull:Shape:= ⟨670502023064976384000,3533312334911373158400,66269550037997721600⟩
def vDiv:Shape:= ⟨505153056986825011200,3011812341607140710400,46040399032082227200⟩

theorem full (R:D.Rows E) (src:D.Source J) {e:Shape → ℕ}
    (pack:Packing ⟨129,56,17⟩ vFull)
    (small:SmallCheck 300 315 32160 vFull ⟨0,0,0⟩ e) (hex:Exceptions R 300 e) :
    D.paid.card ≤ 237271315068342502:=by
  obtain ⟨W,G,hw,hb,ho,hg,hbox,hon⟩:=Part41.full_equation_and_block D.data src.down src.box
    src.count D.height (prime_cases src.thin) src.supply
  have h:=payment R src («X» :=bank) (m:=300) (u:=315) (k:=423) (Or.inl ⟨rfl,rfl,rfl⟩) pack small
    ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩ hex (by decide) (by decide)
    ⟨le_rfl,le_rfl,le_rfl⟩ (Or.inr ⟨rfl,rfl⟩) hg hbox hon hw hb ho
  rw [mul_comm _ D.paid.card] at h
  exact ((Nat.le_div_iff_mul_le (by decide:0 < 1920*315*495)).mpr h).trans (by decide)

theorem divided (R:D.Rows E) (src:D.Source J) {e:Shape → ℕ}
    (pack:Packing ⟨128,49,15⟩ vDiv) (hy:InBox ⟨2,4,1⟩ (shape4 E))
    (small:SmallCheck 260 300 13920 vDiv ⟨2,4,1⟩ e) (hex:Exceptions R 260 e)
    {W:GenJets} (hw:W ≠ 0) (hb:InBox (shape4 W) bank)
    (ho:Part41.OnAll D.data 484 W) (hd:E^484 ∣ W) :
    D.paid.card ≤ dot vDiv (clip (Part41.residual (shape4 E) 484)) / (1920*300*484):=by
  obtain ⟨F,G,_,hf,hbox,hord,hg,hgbox,hon⟩:=
    Part41.divided_equation_and_block D.data D.height hw hb ho hy hd R.avoid
  have hl:InBox (Part41.residual (shape4 E) 484) bank:=
    ⟨Nat.sub_le _ _,Nat.sub_le _ _,Nat.sub_le _ _⟩
  have h:=payment R src (m:=260) (u:=300) (k:=415) (Or.inr ⟨rfl,rfl,rfl⟩) pack small hy hex
    (by decide) (by decide) hl (Or.inl rfl) hg hgbox hon hf hbox hord
  rw [mul_comm _ D.paid.card] at h
  exact (Nat.le_div_iff_mul_le (by decide:0 < 1920*300*484)).mpr h

theorem divided_worst :
    dot vDiv (clip (Part41.residual ⟨2,4,1⟩ 484)) / (1920*300*484) = 186620839883350864:=by decide

end Retained
end
end Koala6979.Proof07
