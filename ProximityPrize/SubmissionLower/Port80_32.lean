import ProximityPrize.SubmissionLower.FrontBranch3

/-! Terminal cuts for the two upper windows of allocation 01. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false

namespace Koala6980.Part32
noncomputable section
open Finset
open scoped Classical
open K1 (K I)
open K1_14 (Shape Jet L Banks jetAt liftPoly seedEmbedding)
open K1_14_1 (PoleData CRTLift MarkResidues evaluated evaluated_shape nodeL)
open K1_14_2 (Ambient toJet OnJet jetMarkHom eval_toJet CoordinateRing
  JetSeedSection JetYSection SeedField)
open K1_14_2_2 (Active dual CurveGeometry Fits mass mass_mono sectionDegree dot weight sum_dot)
open K1_14_2_2_7 (cutComponents ConstantSeed movingComponents constantComponents
  cutComponent_curve seed_value_eq)
open K1_14_3 (Surface Parent RowCaps)
open P0_10R.Bridge (surfaceOf parent_of_dual cut_seed_mass cut_ordinate_mass cut_constant_count)

abbrev Model (u:P1.Words) (d:Finset I):=P1.ModelAt 34203 u d
abbrev Family {u:P1.Words} {d:Finset I} (M:Model u d):=P1.FamilyAt 179506 M
abbrev Box:=Fin 4 → ℕ
abbrev Pool:=Finset (Ideal Ambient)

structure Window where
  a:ℕ
  deg:ℕ
  env:Shape
  pos:0 < a
  hits:a ≤ 179506
  gap:deg < a
  endpoint: (262144 - deg) * a ≤ 262144 * deg * (a - deg)
  slope:env.J ≤ env.B

def middle:Window:= ⟨179506,134133,⟨2103,2921,644,277280⟩,
  by decide,le_rfl,by decide,by decide,by decide⟩
def upper:Window:= ⟨179506,164670,⟨2000,2788,592,400000⟩,
  by decide,by decide,by decide,by decide,by decide⟩

/-- At evaluated rows and a surface ideal this unfolds to TerminalBanks.Pass.
The envelope multiplier imposes no upper bound on the test multiplier. -/
def Test (rows:Banks) (w:Window) (J:Ideal Jet):Prop:=
  ∀ s:Shape,(0 < s.m ∧ s.B ≤ w.env.B ∧ s.J ≤ w.env.J ∧ s.U ≤ w.env.U) →
    ∀ P ∈ rows s (s.m * w.a - 1),P ∈ J

def keep (rows:Banks) (w:Window) («X» :Pool):Pool:=
  «X».filter fun J => Test rows w (J.comap toJet)

/-- A canonical inverse avoids choosing a fresh origin after each restriction. -/
def source (q:Surface):Ideal Ambient:=q.asIdeal.map toJet
def origins (S:Finset Surface):Pool:=S.image source

theorem source_iff (q:Surface) (J:Ideal Ambient) :
    source q = J ↔ q.asIdeal = J.comap toJet:=by
  have bij:Function.Bijective toJet:=by
    rw [K1_14_2_2_4_1.toJet_equiv]
    exact K1_14_2_2_4_1.ambientToJet.symm.bijective
  constructor
  · rintro rfl
    exact (Ideal.comap_map_of_bijective toJet bij (I:=q.asIdeal)).symm
  · intro h
    unfold source
    rw [h]
    exact Ideal.map_comap_of_surjective toJet bij.2 J

theorem incidence_iff (q:Surface) (z:K) (f:Polynomial K) :
    OnJet (source q) z f ↔ ∀ P ∈ q.asIdeal,jetAt P z f = 0:=by
  unfold OnJet source
  rw [Ideal.map_le_iff_le_comap]
  constructor
  · intro h P hP
    rw [← eval_toJet]
    exact RingHom.mem_ker.mp (h hP)
  · intro h P hP
    exact RingHom.mem_ker.mpr ((eval_toJet z f P).trans (h P hP))

theorem source_injective:Function.Injective source:=by
  intro q t e
  exact PrimeSpectrum.ext_iff.mpr
    (((source_iff q _).mp e).trans ((source_iff t _).mp rfl).symm)

theorem origins_mono {S T:Finset Surface} (h:T ⊆ S):origins T ⊆ origins S:=by
  intro J m
  obtain ⟨q,hq,rfl⟩:=mem_image.mp m
  exact mem_image.mpr ⟨q,h hq,rfl⟩

theorem origins_filter (S:Finset Surface) (p:Surface → Prop) (r:Ideal Ambient → Prop)
    [DecidablePred p] [DecidablePred r] (same: ∀ q ∈ S,p q ↔ r (source q)) :
    origins (S.filter p) = (origins S).filter r:=by
  ext J
  constructor
  · intro h
    obtain ⟨q,hq,rfl⟩:=mem_image.mp h
    obtain ⟨m,t⟩:=mem_filter.mp hq
    exact mem_filter.mpr ⟨mem_image.mpr ⟨q,m,rfl⟩,(same q m).mp t⟩
  · intro h
    obtain ⟨m,t⟩:=mem_filter.mp h
    obtain ⟨q,hq,rfl⟩:=mem_image.mp m
    exact mem_image.mpr ⟨q,mem_filter.mpr ⟨hq,(same q hq).mpr t⟩,rfl⟩

theorem owner_origins (S:Finset Surface) (G:Jet) :
    origins (S.filter fun q => G ∈ q.asIdeal) =
      (origins S).filter fun J => toJet G ∈ J:=by
  apply origins_filter
  intro q _
  change G ∈ q.asIdeal ↔ G ∈ (source q).comap toJet
  exact Iff.of_eq (congrArg (fun J:Ideal Jet => G ∈ J) ((source_iff q _).mp rfl))

structure Ready (rows:Banks) (w:Window) (S:Finset Surface):Prop where
  geo: ∀ q ∈ S,Parent q
  pass: ∀ q ∈ S,Test rows w q.asIdeal
  live: ∀ J ∈ origins S,Active J ∧ dual J

variable {rows:Banks} {w:Window} {S T:Finset Surface}

theorem Ready.restrict (h:Ready rows w S) (sub:T ⊆ S):Ready rows w T:=
  ⟨fun q m => h.geo q (sub m),fun q m => h.pass q (sub m),
    fun J m => h.live J (origins_mono sub m)⟩

/-- Inputs to JointProjection.measures on the exact restricted pool. -/
theorem Ready.measures_input (h:Ready rows w S) (sub:T ⊆ S) :
    (∀ J ∈ origins T,Active J) ∧
    (∀ q ∈ T,∃ J ∈ origins T,q.asIdeal = J.comap toJet) ∧
    (∀ k,mass (origins T) k ≤ mass (origins S) k):=
  ⟨fun J m => ((h.restrict sub).live J m).1,
    fun q m => ⟨source q,mem_image.mpr ⟨q,m,rfl⟩,(source_iff q _).mp rfl⟩,
    mass_mono (origins_mono sub)⟩

theorem Ready.union (h:Ready rows w S) (g:Ready rows w T) :
    Ready rows w (S ∪ T):=by
  refine ⟨fun q m => (mem_union.mp m).elim (h.geo q) (g.geo q),
    fun q m => (mem_union.mp m).elim (h.pass q) (g.pass q),?_⟩
  intro J m
  obtain ⟨q,mq,rfl⟩:=mem_image.mp m
  rcases mem_union.mp mq with a|b
  · exact h.live _ (mem_image.mpr ⟨q,a,rfl⟩)
  · exact g.live _ (mem_image.mpr ⟨q,b,rfl⟩)

/-- Split a joint terminal payment back into the original groups, indexed
by ambient ideals. The same mark may be incident with several groups. -/
def group (S:Finset Surface) («Y» :Pool):=S.filter fun q => source q ∈ «Y»

theorem Ready.group_pool {«X» «Y» :Pool} (h:Ready rows w S)
    (e:origins S = keep rows w «X») (sub: «Y» ⊆ «X») :
    Ready rows w (group S «Y») ∧ origins (group S «Y») = keep rows w «Y» :=by
  have incl:group S «Y» ⊆ S:=filter_subset _ _
  refine ⟨h.restrict incl,?_⟩
  have eq:=origins_filter S (fun q => source q ∈ «Y») (fun J => J ∈ «Y») (fun _ _ => Iff.rfl)
  rw [group,eq,e]
  ext J
  simp only [keep,mem_filter]
  exact ⟨fun m => ⟨m.2,m.1.2⟩,fun m => ⟨⟨sub m.1,m.2⟩,m.1⟩⟩

theorem group_union {«X» «Y» :Pool} (e:origins S = keep rows w («X» ∪ «Y»)) :
    group S «X» ∪ group S «Y» = S:=by
  ext q
  constructor
  · intro m
    exact (mem_union.mp m).elim (fun a => (mem_filter.mp a).1) (fun a => (mem_filter.mp a).1)
  · intro m
    have z:source q ∈ origins S:=mem_image.mpr ⟨q,m,rfl⟩
    rw [e] at z
    rcases mem_union.mp (mem_filter.mp z).1 with a|b
    · exact mem_union_left _ (mem_filter.mpr ⟨m,a⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨m,b⟩)

/-- All and only passing ideals occur, including when the output is empty. -/
theorem realize (rows:Banks) (w:Window) («X» :Pool)
    (live: ∀ J ∈ «X»,Active J ∧ dual J) :
    ∃ S:Finset Surface,Ready rows w S ∧ origins S = keep rows w «X» :=by
  let kept:=keep rows w «X»
  have sub:kept ⊆ «X» :=filter_subset _ _
  let act (J:kept):= (live J.val (sub J.property)).1
  let view (J:kept):=surfaceOf J.val (act J).prime
  have origin (j:kept):source (view j) = j.val:=
    (source_iff (view j) j.val).mpr rfl
  let V:=kept.attach.image view
  have e:origins V = kept:=by
    ext J
    constructor
    · intro m
      obtain ⟨q,mq,rfl⟩:=mem_image.mp m
      obtain ⟨j,_,rfl⟩:=mem_image.mp mq
      rw [origin j]
      exact j.property
    · intro m
      let j:kept:= ⟨J,m⟩
      exact mem_image.mpr ⟨view j,mem_image.mpr ⟨j,mem_attach _ _,rfl⟩,origin j⟩
  refine ⟨V,⟨?_,?_,?_⟩,e⟩
  · intro q m
    obtain ⟨j,_,rfl⟩:=mem_image.mp m
    exact parent_of_dual (act j) (K1_14_2_2_4_4.active_height (act j))
      (live j.val (sub j.property)).2
  · intro q m
    obtain ⟨j,_,rfl⟩:=mem_image.mp m
    exact (mem_filter.mp j.property).2
  · intro J m
    rw [e] at m
    exact live J (sub m)

variable {u:P1.Words} {d:Finset I} {M:Model u d} {Γ:Finset K}
  {D:PoleData M.overhead.toNat}

def word (M:Model u d):I → L:=fun i => algebraMap K L (M.word i)

/-- The failure witness is outside this very ideal. Agreement is weakened
on the support field of the original mark, without selecting new sites. -/
theorem failed_test (F:Family M Γ) (crt:CRTLift D)
    (regular: ∀ j i,(D.block j).eval (nodeL i) ≠ 0)
    (residue: ∀ γ ∈ Γ,MarkResidues D (M.label γ) (F.scalar γ))
    {J:Ideal Ambient}
    (fail: ¬ Test (evaluated crt (word M)) w (J.comap toJet)) :
    ∃ P:Jet,RowCaps P w.env ∧ toJet P ∉ J ∧
      ∀ γ ∈ Γ,jetAt P (M.label γ) (F.scalar γ) = 0:=by
  unfold Test at fail
  push Not at fail
  obtain ⟨s,⟨pos,b,j,t⟩,P,hP,out⟩:=fail
  refine ⟨P,?_,out,?_⟩
  · intro i y ny
    obtain ⟨b',j',t'⟩:=evaluated_shape crt (word M) hP i y ny
    exact ⟨b'.trans b,j'.trans j,t'.trans t⟩
  · intro γ m
    let a:=F.mark γ m
    have deg: (liftPoly (F.scalar γ)).natDegree ≤ 131071 + M.overhead.toNat:=by
      rw [liftPoly,Polynomial.natDegree_map]
      rcases a.scalar_degree with z | h
      · simp [z]
      · change ((F.scalar γ).natDegree:ℤ) ≤ 131071 + M.overhead at h
        omega
    refine P0_10_1.contact_vanish crt (word M) regular _ _ (residue γ m) deg
      a.bad.support (w.hits.trans a.bad.agreement) ?_ s _
      (Nat.sub_lt (Nat.mul_pos pos w.pos) (by decide:0 < 1)) P hP
    intro i hi
    rw [word,liftPoly,nodeL,Polynomial.eval_map,Polynomial.eval₂_hom]
    exact congrArg (algebraMap K L) (a.scalar_hits i hi)

def marks (F:Family M Γ) (Δ:Finset K) (J:Ideal Ambient):Finset K:=
  Δ.filter fun γ => OnJet J (M.label γ) (F.scalar γ)

def Covered (F:Family M Γ) (Δ paid:Finset K) («X» :Pool):Prop:=
  ∀ γ ∈ Δ,γ ∈ paid ∨ ∃ J ∈ «X»,OnJet J (M.label γ) (F.scalar γ)

structure Paid (F:Family M Γ) (rows:Banks) (w:Window)
    (Δ paid:Finset K) (S:Finset Surface):Prop where
  toReady:Ready rows w S
  cover: ∀ γ ∈ Δ,γ ∈ paid ∨ ∃ q ∈ S,∀ P ∈ q.asIdeal,jetAt P (M.label γ) (F.scalar γ) = 0

variable {F:Family M Γ} {Δ Δ' paid paid' :Finset K}

theorem Paid.union (h:Paid F rows w Δ paid S) (g:Paid F rows w Δ' paid' T) :
    Paid F rows w (Δ ∪ Δ') (paid ∪ paid') (S ∪ T):=by
  refine ⟨h.toReady.union g.toReady,?_⟩
  intro γ m
  rcases mem_union.mp m with a|b
  · rcases h.cover γ a with p|⟨q,hq,z⟩
    · exact Or.inl (mem_union_left _ p)
    · exact Or.inr ⟨q,mem_union_left _ hq,z⟩
  · rcases g.cover γ b with p|⟨q,hq,z⟩
    · exact Or.inl (mem_union_right _ p)
    · exact Or.inr ⟨q,mem_union_right _ hq,z⟩

/-- Only keep surfaces actually incident with a remaining unpaid mark.
The new origin set is computed before any further charge or projection. -/
theorem Paid.restrict_marks (h:Paid F rows w Δ paid S) (sub:Δ' ⊆ Δ) :
    ∃ T ⊆ S,Paid F rows w Δ' (paid ∩ Δ') T ∧
      origins T = (origins S).filter fun J => (marks F (Δ' \ paid) J).Nonempty:=by
  let p (J:Ideal Ambient):= (marks F (Δ' \ paid) J).Nonempty
  let T:=S.filter fun q => p (source q)
  have small:T ⊆ S:=filter_subset _ _
  refine ⟨T,small,⟨h.toReady.restrict small,?_⟩,
    origins_filter S (fun q => p (source q)) p (fun _ _ => Iff.rfl)⟩
  intro γ m
  by_cases a:γ ∈ paid
  · exact Or.inl (mem_inter.mpr ⟨a,m⟩)
  obtain ⟨q,hq,z⟩:= (h.cover γ (sub m)).resolve_left a
  have onq:= (incidence_iff q (M.label γ) (F.scalar γ)).mpr z
  have hit:p (source q):= ⟨γ,mem_filter.mpr ⟨mem_sdiff.mpr ⟨m,a⟩,onq⟩⟩
  exact Or.inr ⟨q,mem_filter.mpr ⟨hq,hit⟩,z⟩

/-- Section lengths for an individual moving curve. -/
abbrev l (Q:Ideal Ambient):=Module.finrank SeedField (JetSeedSection Q)
abbrev v (Q:Ideal Ambient):=Module.finrank SeedField (JetYSection Q)

def curveRate (F:Family M Γ) (Δ:Finset K) (α β:ℕ):Prop:=
  ∀ Q:Ideal Ambient,CurveGeometry Q → l Q ≤ α →
    (marks F Δ Q).card ≤ (α+1) * l Q + β * v Q

open K1_14_2_3 (SeedSlice seedImage DefinedOverConstants on_seed on_root
  moving_graph_count seed_graph_count equal_image_degree)
open K1_14_2_4 (RegularChart taylorPower ordinateBound)
open P1_7_3 (persistentNodes hits_persistent regular_chart persistent_taylor section_bounds)
open ProximityPrize.Benchmark

/-- Clear the denominator a(a-D) in the site and exception rates. -/
def scale (w:Window):=w.a * (w.a - w.deg)
def siteCost (w:Window) (g:ℕ):=
  2 * 262144 * w.deg * (w.a - w.deg) * taylorPower g + (262144 - w.deg) * w.a
def unitCost (w:Window) (g:ℕ):=siteCost w g + scale w * taylorPower g

structure RateOK (w:Window) (α β:ℕ):Prop where
  small:α < K1.p
  large:K1.p + 1 ≤ α * 81
  mix: ∀ g:ℕ,0 < g → g ≤ 80 →
    (K1.p + 1 - α*g) * unitCost w g ≤ (K1.p + 1) * scale w * β

def gradeRate (w:Window) (α g:ℕ):ℕ:=
  let den:= (K1.p+1) * scale w
  ((K1.p+1-α*g) * unitCost w g + (den-1)) / den

def beta (w:Window) (α:ℕ):ℕ:= (range 80).sup fun i => gradeRate w α (i+1)

theorem beta_valid (w:Window) {α:ℕ} (small:α < K1.p) (large:K1.p+1 ≤ α*81) :
    RateOK w α (beta w α):=by
  refine ⟨small,large,?_⟩
  intro g pos top
  have h:=Finset.le_sup (f:=fun i => gradeRate w α (i+1))
    (show g-1 ∈ range 80 from mem_range.mpr (by omega))
  change gradeRate w α (g-1+1) ≤ beta w α at h
  rw [Nat.sub_add_cancel pos] at h
  refine le_trans ?_ (Nat.mul_le_mul_left _ h)
  have rounded (n d:ℕ) (hd:0 < d):n ≤ d * ((n + (d-1)) / d):=by
    have a:=Nat.mod_lt (n+(d-1)) hd
    have b:=Nat.mod_add_div (n+(d-1)) d
    omega
  exact rounded _ _ (Nat.mul_pos (Nat.succ_pos K1.p) (Nat.mul_pos w.pos (Nat.sub_pos_of_lt w.gap)))

private theorem site_budget {z t:ℕ} (hz:z ≤ w.deg) (ht:t = max 1 (w.deg-z)) (g:ℕ) :
    scale w * (262144-z) * (taylorPower t * taylorPower g + 1) ≤
      (w.a-z) * siteCost w g:=by
  have gap:=w.gap
  have ha:=w.hits
  have one: (262144-z) * (w.a-w.deg) ≤ (262144-w.deg) * (w.a-z):=by
    rw [show 262144-z = (262144-w.deg)+(w.deg-z) by omega,
      show w.a-z = (w.a-w.deg)+(w.deg-z) by omega,Nat.add_mul,Nat.mul_add]
    apply Nat.add_le_add le_rfl
    rw [Nat.mul_comm (262144-w.deg)]
    exact Nat.mul_le_mul_left _ (by omega)
  have many: (262144-z) * t * w.a ≤ 262144 * w.deg * (w.a-z):=by
    by_cases e:z = w.deg
    · subst z
      simpa [ht] using w.endpoint
    rw [ht,max_eq_right (show 1 ≤ w.deg-z by omega),Nat.mul_assoc]
    have ratio: (w.deg-z) * w.a ≤ w.deg * (w.a-z):=by
      rw [Nat.sub_mul,Nat.mul_sub,Nat.mul_comm w.deg z]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left z gap.le) _
    rw [Nat.mul_assoc 262144]
    exact Nat.mul_le_mul (Nat.sub_le _ _) ratio
  have first:=Nat.mul_le_mul_left (2 * (w.a-w.deg) * taylorPower g) many
  have second:=Nat.mul_le_mul_left w.a one
  have pad:taylorPower t ≤ 2*t:=Nat.sub_le _ _
  calc
    _ ≤ scale w * (262144-z) * (2*t * taylorPower g + 1):=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_right _ pad) le_rfl)
    _ = 2*(w.a-w.deg)*taylorPower g * ((262144-z)*t*w.a) +
        w.a * ((262144-z)*(w.a-w.deg)):=by unfold scale; ring
    _ ≤ _:=Nat.add_le_add first second
    _ = _:=by unfold siteCost; ring

private theorem count_sites (F:Family M Γ) (w:Window) {U:Finset K} (sub:U ⊆ Γ)
    (b:ℕ) (per: ∀ i:I,(∃ γ ∈ U,(F.scalar γ).eval (P1.node i) ≠ M.word i) →
      (U.filter fun γ => (F.scalar γ).eval (P1.node i) = M.word i).card ≤ b) :
    (w.a - (persistentNodes M.word U F.scalar).card) * U.card ≤
      (262144 - (persistentNodes M.word U F.scalar).card) * b:=by
  let sites:=persistentNodes M.word U F.scalar
  let B:Finset I:=univ \ sites
  let hits (γ:K):=B.filter fun i => (F.scalar γ).eval (P1.node i) = M.word i
  let votes (i:I):=U.filter fun γ => (F.scalar γ).eval (P1.node i) = M.word i
  have need (γ:K) (m:γ ∈ U):w.a - sites.card ≤ (hits γ).card:=by
    let a:=F.mark γ (sub m)
    have cover:a.bad.support.card ≤ (a.bad.support \ sites).card + sites.card:=
      card_le_card_sdiff_add_card
    have many:=Nat.sub_le_of_le_add ((w.hits.trans a.bad.agreement).trans cover)
    refine many.trans (card_le_card ?_)
    intro i mi
    obtain ⟨x,y⟩:=mem_sdiff.mp mi
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ i,y⟩,a.scalar_hits i x⟩
  have cap (i:I) (m:i ∈ B): (votes i).card ≤ b:=by
    apply per i
    by_contra! common
    exact (mem_sdiff.mp m).2 (mem_filter.mpr ⟨mem_univ _,common⟩)
  have size:B.card = 262144 - sites.card:=by
    unfold B
    rw [card_sdiff_of_subset (subset_univ sites),card_univ,IRSProfile.card_index]
  calc
    _ = ∑ _γ ∈ U,(w.a-sites.card):=by rw [sum_const,smul_eq_mul,Nat.mul_comm]
    _ ≤ ∑ γ ∈ U,(hits γ).card:=sum_le_sum need
    _ = ∑ i ∈ B,(votes i).card:=by
      simp only [hits,votes,card_filter]
      rw [sum_comm]
    _ ≤ ∑ _i ∈ B,b:=sum_le_sum cap
    _ = _:=by rw [sum_const,smul_eq_mul,size]

/-- Cancel the positive number of required hits after removing common sites.
Only natural numbers occur in this calculation. -/
private theorem scaled_count_le {z t g H n:ℕ} (hz:z ≤ w.deg)
    (ht:t = max 1 (w.deg - z))
    (count: (w.a - z) * n ≤
      (262144 - z) * (taylorPower t * (g * H) + ordinateBound t g * H)) :
    scale w * n ≤ siteCost w g * H:=by
  have eq:taylorPower t * (g * H) + ordinateBound t g * H =
      (taylorPower t * taylorPower g + 1) * H:=by
    rw [show taylorPower g = g + (g-1) by unfold taylorPower; omega]
    unfold ordinateBound
    ring
  rw [eq] at count
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.sub_pos_of_lt (hz.trans_lt w.gap))
  calc
    (w.a - z) * (scale w * n) = scale w * ((w.a - z) * n):=Nat.mul_left_comm _ _ _
    _ ≤ _:=Nat.mul_le_mul_left (scale w) count
    _ = scale w * (262144-z) * (taylorPower t * taylorPower g + 1) * H:=by
      simp only [Nat.mul_assoc]
    _ ≤ _:=Nat.mul_le_mul_right H (site_budget (w:=w) hz ht g)
    _ = _:=Nat.mul_assoc _ _ _

private theorem regular_bill {U:Finset K} {g H n:ℕ}
    (height:131071 + M.overhead.toNat ≤ w.deg) (sub:U ⊆ Γ)
    (hg:0 < g) (chart:RegularChart U F.scalar g H n) :
    scale w * U.card ≤ siteCost w g * H + scale w:=by
  by_cases one:U.card ≤ 1
  · exact (Nat.mul_le_mul_left _ one).trans (by rw [Nat.mul_one]; exact Nat.le_add_left _ _)
  have deg (γ:K) (m:γ ∈ U): (F.scalar γ).natDegree ≤ w.deg:=by
    rcases (F.mark γ (sub m)).scalar_degree with z|h
    · simp [z]
    · change ((F.scalar γ).natDegree:ℤ) ≤ 131071 + M.overhead at h
      omega
  let sites:=persistentNodes M.word U F.scalar
  let t:=max 1 (w.deg - sites.card)
  have distinct:Set.InjOn F.scalar (U:Set K):=F.distinct.mono sub
  have hz:sites.card ≤ w.deg:=by
    obtain ⟨a,ha,b,hb,diff⟩:=one_lt_card.mp (lt_of_not_ge one)
    have ne:F.scalar a - F.scalar b ≠ 0:=
      sub_ne_zero.mpr fun e => diff (distinct ha hb e)
    refine (FrobeniusLocator.Strata.root_nodes_card_le P1.node IRSProfile.domain.injective
      (F.scalar a - F.scalar b) ne sites ?_).trans
      ((Polynomial.natDegree_sub_le _ _).trans (max_le (deg a ha) (deg b hb)))
    intro i m
    rw [Polynomial.eval_sub,hits_persistent ha m,hits_persistent hb m,sub_self]
  have ht:0 < t:= (by decide:0 < 1).trans_le (le_max_left _ _)
  have deg_lt:w.deg < K1.p:=w.gap.trans_le (w.hits.trans (by decide:179506 ≤ K1.p))
  have small:t < K1.p:=
    max_lt (by decide:1 < K1.p) ((Nat.sub_le w.deg sites.card).trans_lt deg_lt)
  have hdt:w.deg ≤ sites.card + t:=by
    calc
      w.deg = sites.card + (w.deg - sites.card):= (Nat.add_sub_of_le hz).symm
      _ ≤ _:=Nat.add_le_add le_rfl (le_max_right 1 _)
  obtain ⟨C,recov⟩:=persistent_taylor sites M.word hdt small hg
    chart.equation chart.equation_degree
  have cells:=section_bounds (w:=M.word) chart ht distinct C
    (fun γ m => recov _ _ (deg γ m) (fun _ h => hits_persistent m h)
      (chart.root γ m) (chart.simple γ m))
  have count:=count_sites F w sub (taylorPower t * (g * H) + ordinateBound t g * H) cells
  exact (scaled_count_le (w:=w) (t:=t) (g:=g) (H:=H) (n:=U.card) hz rfl count).trans
    (Nat.le_add_right _ _)

private theorem graph_bill {U:Finset K} {g H:ℕ}
    (height:131071 + M.overhead.toNat ≤ w.deg) (sub:U ⊆ Γ)
    (hg:0 < g) (small:g ≤ 80) {R:Ideal K1_14_2.RootAmbient}
    (geom:K1_14_2.SmallRootCurve R g H)
    (onR: ∀ γ ∈ U,K1_14_2.OnRoot R (M.label γ) (F.scalar γ)) :
    scale w * U.card ≤ unitCost w g * H + scale w * g:=by
  have inj:Function.Injective M.label:=fun _ _ e => sub_left_inj.mp e
  obtain ⟨V,inc,exc,n,⟨chart⟩⟩:=regular_chart U M.label F.scalar R g H hg
    (small.trans_lt (by decide)) geom inj.injOn onR
  have main:=regular_bill (F:=F) height (inc.trans sub) hg chart
  calc
    _ = scale w * (U \ V).card + scale w * V.card:=by
      rw [← Nat.mul_add,card_sdiff_add_card_eq_card inc]
    _ ≤ _:=Nat.add_le_add (Nat.mul_le_mul_left (scale w) exc) main
    _ ≤ scale w * (taylorPower g * H) + (siteCost w g * H + scale w * g):=
      Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (Nat.le_mul_of_pos_right _ hg))
    _ = _:=by unfold unitCost; ring

private theorem mix_cost {α β g D n a b:ℕ} (ok:RateOK w α β)
    (pos:0 < D) (hg:0 < g) (le:D*g ≤ a) (direct:n ≤ (K1.p+1)*D)
    (alt:g ≤ 80 → scale w * n ≤ unitCost w g * b + scale w * g) :
    n ≤ (α+1)*a + β*b:=by
  let q:=K1.p+1
  have first:α*g*D ≤ α*a:=by
    rw [Nat.mul_assoc,Nat.mul_comm g D]
    exact Nat.mul_le_mul_left _ le
  by_cases big:q ≤ α*g
  · have h:=direct.trans ((Nat.mul_le_mul_right D big).trans first)
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have small:g ≤ 80:=by
    by_contra! high
    exact big (ok.large.trans (Nat.mul_le_mul_left α high))
  let r:=q - α*g
  have split:α*g+r = q:=Nat.add_sub_of_le (le_of_not_ge big)
  have gl:g ≤ a:= (Nat.le_mul_of_pos_left g pos).trans le
  have s:0 < scale w:=Nat.mul_pos w.pos (Nat.sub_pos_of_lt w.gap)
  have qp:0 < q:=Nat.succ_pos K1.p
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.mul_pos qp s)
  calc
    _ = (α*g+r)*scale w*n:=by rw [split]
    _ = scale w*(α*g)*n + r*(scale w*n):=by ring
    _ ≤ _:=Nat.add_le_add (Nat.mul_le_mul_left (scale w*(α*g)) direct)
      (Nat.mul_le_mul_left r (alt small))
    _ = q*scale w*(α*g*D) + (r*unitCost w g)*b + scale w*(r*g):=by
      unfold q
      ring
    _ ≤ q*scale w*(α*a) + (q*scale w*β)*b + scale w*(q*a):=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ first)
        (Nat.mul_le_mul_right b (ok.mix g hg small)))
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.sub_le q (α*g)) gl))
    _ = _:=by ring

/-- Reduction of the geometric curve rate to at most eighty scalar tests.
There is no degree bound on a terminal row's multiplier in this argument. -/
theorem curve_bound {α β:ℕ} (height:131071 + M.overhead.toNat ≤ w.deg)
    (sub:Δ ⊆ Γ) (ok:RateOK w α β):curveRate F Δ α β:=by
  intro J geom bound
  have slice:SeedSlice J:= ⟨geom.1,geom.2.1,geom.2.2.1,geom.2.2.2.1⟩
  obtain ⟨f,irr,eq,pos,le⟩:=K1_14_2_3_1.proof J slice
  let U:=marks F Δ J
  have zero: ∀ z ∈ U.image M.label,K1_14.graphEval z f = 0:=by
    intro z m
    obtain ⟨γ,mγ,rfl⟩:=mem_image.mp m
    apply on_seed (mem_filter.mp mγ).2
    rw [eq]
    exact Ideal.mem_span_singleton_self f
  have size: (U.image M.label).card = U.card:=
    card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
  have da:f.totalDegree ≤ α:=le.trans bound
  by_cases c:DefinedOverConstants (seedImage J)
  · obtain ⟨C,hC,e⟩:=c
    have ed:=equal_image_degree f irr.ne_zero C (eq.symm.trans e)
    have project:K1_14_2_3.c2:=
      K1_14_2_3_2.of_children K1_14_2_3_2_1.proof K1_14_2_3_2_2.proof
    obtain ⟨g,hg,root,len⟩:=project J C slice geom.2.2.2.2 hC e
    rw [← ed] at len
    have direct:=seed_graph_count f irr.ne_zero (da.trans_lt ok.small) _ zero
    rw [size] at direct
    apply mix_cost ok pos hg len direct
    intro small
    have inc:U ⊆ Γ:= (filter_subset _ _:U ⊆ Δ).trans sub
    exact graph_bill (F:=F) height inc hg small root
      (fun _ m => on_root (mem_filter.mp m).2)
  · have h:=moving_graph_count K1.p f irr (eq ▸ c) (U.image M.label) zero
    rw [size,pow_two] at h
    exact h.trans ((Nat.mul_le_mul (da.trans (Nat.le_succ α)) le).trans (Nat.le_add_right _ _))

def price (s:Shape) (α β:ℕ):Box:=
  fun k => (α+1) * weight s 0 k + β * weight s 1 k + weight s 2 k

private theorem price_dot (s:Shape) (α β:ℕ) (b:Box) :
    dot (price s α β) b =
      (α+1) * dot (weight s 0) b + β * dot (weight s 1) b + dot (weight s 2) b:=by
  unfold dot price
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- A single cut uses the parent's own sections. Vanishing is needed
only on its incident marks, so this also accepts a local chain cutter. -/
theorem proper_count {J:Ideal Ambient} {P:Jet} {s:Shape} {α β:ℕ}
    (act:Active J) (sl:s.J ≤ s.B) (cap:RowCaps P s) (out:toJet P ∉ J)
    (zero: ∀ γ ∈ marks F Δ J,jetAt P (M.label γ) (F.scalar γ) = 0)
    (bound:dot (weight s 0) (sectionDegree J) ≤ α) (rate:curveRate F Δ α β) :
    (marks F Δ J).card ≤ dot (price s α β) (sectionDegree J):=by
  let A:=movingComponents J P
  let B:=constantComponents J P
  have seed: (∑ Q ∈ A,l Q) ≤ dot (weight s 0) (sectionDegree J):=
    cut_seed_mass s J P sl act cap out
  have ordinate: (∑ Q ∈ A,v Q) ≤ dot (weight s 1) (sectionDegree J):=
    cut_ordinate_mass s J P sl act cap out
  have curves (Q:Ideal Ambient) (m:Q ∈ A) :
      (marks F Δ Q).card ≤ (α+1) * l Q + β * v Q:=by
    obtain ⟨c,n⟩:=mem_filter.mp m
    obtain ⟨pr,dim⟩:=cutComponent_curve act out c
    exact rate Q ⟨pr,dim,K1_14_2_2_7_1.proof Q pr dim n⟩
      ((single_le_sum (f:=l) (fun _ _ => Nat.zero_le _) m).trans (seed.trans bound))
  have points (Q:Ideal Ambient) (m:Q ∈ B): (marks F Δ Q).card ≤ 1:=by
    obtain ⟨c,k⟩:=mem_filter.mp m
    let _:Q.IsPrime:= (cutComponent_curve act out c).1
    apply card_le_one.mpr
    intro γ mg δ md
    have inj:Function.Injective M.label:=fun _ _ e => sub_left_inj.mp e
    apply inj
    apply seedEmbedding.injective
    apply (algebraMap K1_14.FX (CoordinateRing Q)).injective
    exact (seed_value_eq k (mem_filter.mp mg).2).trans (seed_value_eq k (mem_filter.mp md).2).symm
  have cover:marks F Δ J ⊆ A.biUnion (marks F Δ) ∪ B.biUnion (marks F Δ):=by
    intro γ m
    let f:=jetMarkHom (M.label γ) (F.scalar γ)
    obtain ⟨dγ,onJ⟩:=mem_filter.mp m
    have inc:J ⊔ Ideal.span {toJet P} ≤ RingHom.ker f:=
      sup_le onJ ((Ideal.span_singleton_le_iff_mem _).mpr
        (RingHom.mem_ker.mpr ((eval_toJet _ _ _).trans (zero γ m))))
    have: (RingHom.ker f).IsPrime:=RingHom.ker_isPrime f
    obtain ⟨Q,minimal,onQ⟩:=Ideal.exists_minimalPrimes_le inc
    have c:Q ∈ cutComponents J P:=Ideal.mem_minimalPrimesFinset.mpr minimal
    have mark:γ ∈ marks F Δ Q:=mem_filter.mpr ⟨dγ,onQ⟩
    by_cases k:ConstantSeed Q
    · exact mem_union_right _ (mem_biUnion.mpr ⟨Q,mem_filter.mpr ⟨c,k⟩,mark⟩)
    · exact mem_union_left _ (mem_biUnion.mpr ⟨Q,mem_filter.mpr ⟨c,k⟩,mark⟩)
  rw [price_dot]
  refine (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
  · refine card_biUnion_le.trans ((sum_le_sum curves).trans ?_)
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ seed) (Nat.mul_le_mul_left _ ordinate)
  · refine card_biUnion_le.trans ((sum_le_sum points).trans ?_)
    simpa using (show B.card ≤ dot (weight s 2) (sectionDegree J) from
      cut_constant_count s J P sl act cap out)

/-- A different curve bound may be used in each source group. The price
vector can be their coordinatewise maximum on a jointly capped pool. -/
def Priced (w:Window) (s:Shape) («X» :Pool) (fee:Box):Prop:=
  ∀ J ∈ «X»,∃ α β:ℕ,dot (weight s 0) (sectionDegree J) ≤ α ∧
    RateOK w α β ∧ ∀ k,price s α β k ≤ fee k

variable {«X» «Y» :Pool} {s:Shape} {fee cap:Box}

theorem priced_box {α β:ℕ} (fit:Fits «X» cap) (seed:dot (weight s 0) cap ≤ α)
    (rate:RateOK w α β) (le: ∀ k,price s α β k ≤ fee k) :
    Priced w s «X» fee:=by
  intro J hJ
  refine ⟨α,β,le_trans ?_ seed,rate,le⟩
  unfold dot
  exact sum_le_sum fun k _ => Nat.mul_le_mul_left _
    ((K1_14_2_2_2.length_le_mass hJ k).trans (fit k))

def alpha (s:Shape) (base:ℕ) (cap:Box):=max base (dot (weight s 0) cap)

def cutPrice (w:Window) (s:Shape) (base:ℕ) (cap:Box):Box:=
  price s (alpha s base cap) (beta w (alpha s base cap))

theorem priced_default (w:Window) (s:Shape) (base:ℕ) (fit:Fits «X» cap)
    (small:alpha s base cap < K1.p) (large:K1.p+1 ≤ base*81) :
    Priced w s «X» (cutPrice w s base cap):=by
  have high:base ≤ alpha s base cap:=le_max_left _ _
  have seed:dot (weight s 0) cap ≤ alpha s base cap:=le_max_right _ _
  unfold cutPrice
  exact priced_box fit seed (beta_valid w small (large.trans (Nat.mul_le_mul_right 81 high)))
    (fun _ => le_rfl)

theorem Priced.union {fee' :Box} (a:Priced w s «X» fee) (b:Priced w s «Y» fee') :
    Priced w s («X» ∪ «Y») (fun k => max (fee k) (fee' k)):=by
  intro J m
  rcases mem_union.mp m with h|h
  · obtain ⟨α,β,x,y,z⟩:=a J h
    exact ⟨α,β,x,y,fun k => (z k).trans (le_max_left _ _)⟩
  · obtain ⟨α,β,x,y,z⟩:=b J h
    exact ⟨α,β,x,y,fun k => (z k).trans (le_max_right _ _)⟩

/-- Actual loss, with no assumption of disjointness of marked subsets. -/
theorem cut_bill (height:131071 + M.overhead.toNat ≤ w.deg) (domain:Δ ⊆ Γ)
    (live: ∀ J ∈ «X»,Active J) (sl:s.J ≤ s.B)
    (cost:Priced w s «X» fee)
    (cuts: ∀ J ∈ «X» \ «Y»,∃ P:Jet,RowCaps P s ∧ toJet P ∉ J ∧
      ∀ γ ∈ marks F Δ J,jetAt P (M.label γ) (F.scalar γ) = 0) :
    ((«X» \ «Y»).biUnion (marks F Δ)).card ≤ dot fee (mass («X» \ «Y»)):=by
  have each (J:Ideal Ambient) (m:J ∈ «X» \ «Y») :
      (marks F Δ J).card ≤ dot fee (sectionDegree J):=by
    have hx:J ∈ «X» := (mem_sdiff.mp m).1
    obtain ⟨P,b,out,zero⟩:=cuts J m
    obtain ⟨α,β,seed,rate,le⟩:=cost J hx
    have cr:curveRate F Δ α β:=curve_bound (F:=F) height domain rate
    refine (proper_count (F:=F) (Δ:=Δ) (live J hx) sl b out zero seed cr).trans ?_
    unfold dot
    exact sum_le_sum fun k _ => Nat.mul_le_mul_right _ (le k)
  calc
    _ ≤ ∑ J ∈ «X» \ «Y»,(marks F Δ J).card:=card_biUnion_le
    _ ≤ ∑ J ∈ «X» \ «Y»,dot fee (sectionDegree J):=sum_le_sum each
    _ = _:=sum_dot _ fee

def carry (old fee:Box):Box:=fun k => max (old k) (fee k)
def extra (old fee:Box):Box:=fun k => fee k - old k

/-- Charge only the price increment on the incoming box, retaining
the accumulated credit on the actual surviving ideals. -/
theorem reserve (sub: «Y» ⊆ «X») (fit:Fits «X» cap) (old fee:Box) :
    dot fee (mass («X» \ «Y»)) + dot (carry old fee) (mass «Y») ≤
      dot old (mass «X») + dot (extra old fee) cap:=by
  unfold dot
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro k _
  have split:mass («X» \ «Y») k + mass «Y» k = mass «X» k:=
    sum_sdiff (f:=fun J => sectionDegree J k) sub
  have inc:carry old fee k = old k + extra old fee k:=by
    unfold carry extra
    rcases le_total (old k) (fee k) with h | h
    · rw [max_eq_right h,Nat.add_sub_of_le h]
    · rw [max_eq_left h,Nat.sub_eq_zero_of_le h,Nat.add_zero]
  calc
    _ ≤ carry old fee k * mass («X» \ «Y») k + carry old fee k * mass «Y» k:=
      Nat.add_le_add (Nat.mul_le_mul_right _ (le_max_right (old k) (fee k))) le_rfl
    _ = old k * mass «X» k + extra old fee k * mass «X» k:=by
      rw [← Nat.mul_add,split,inc,Nat.add_mul]
    _ ≤ _:=Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (fit k))

/-- A reusable stage for preliminary cutters as well as the terminal test. -/
theorem pay_step (cover:Covered F Δ paid «X») (sub: «Y» ⊆ «X») (fit:Fits «X» cap)
    (old:Box) (bill: ((«X» \ «Y»).biUnion (marks F Δ)).card ≤ dot fee (mass («X» \ «Y»))) :
    ∃ next:Finset K,Covered F Δ next «Y» ∧ next ⊆ Δ ∧
      next.card + dot (carry old fee) (mass «Y») ≤
        paid.card + dot old (mass «X») + dot (extra old fee) cap:=by
  let lost:= («X» \ «Y»).biUnion (marks F Δ)
  let next:=Δ ∩ (paid ∪ lost)
  refine ⟨next,?_,inter_subset_left,?_⟩
  · intro γ m
    rcases cover γ m with p|⟨J,hJ,onJ⟩
    · exact Or.inl (mem_inter.mpr ⟨m,mem_union_left _ p⟩)
    by_cases yes:J ∈ «Y»
    · exact Or.inr ⟨J,yes,onJ⟩
    have gone:γ ∈ lost:=
      mem_biUnion.mpr ⟨J,mem_sdiff.mpr ⟨hJ,yes⟩,mem_filter.mpr ⟨m,onJ⟩⟩
    exact Or.inl (mem_inter.mpr ⟨m,mem_union_right _ gone⟩)
  · have a:next.card ≤ paid.card + lost.card:=
      (card_le_card (inter_subset_right:next ⊆ paid ∪ lost)).trans (card_union_le _ _)
    have bound:next.card ≤ paid.card + dot fee (mass («X» \ «Y»)):=
      a.trans (Nat.add_le_add le_rfl bill)
    calc
      _ ≤ (paid.card + dot fee (mass («X» \ «Y»))) + dot (carry old fee) (mass «Y»):=
        Nat.add_le_add bound le_rfl
      _ = paid.card + (dot fee (mass («X» \ «Y»)) + dot (carry old fee) (mass «Y»)):=
        Nat.add_assoc _ _ _
      _ ≤ paid.card + (dot old (mass «X») + dot (extra old fee) cap):=
        Nat.add_le_add le_rfl (reserve sub fit old fee)
      _ = _:= (Nat.add_assoc _ _ _).symm

/-- Terminal construction from the active dual pool and its preceding
coverage. The equality of pools preserves every incoming membership
condition, including rescue or late-factor membership. -/
theorem terminal (w:Window) (crt:CRTLift D)
    (regular: ∀ j i,(D.block j).eval (nodeL i) ≠ 0)
    (residue: ∀ γ ∈ Γ,MarkResidues D (M.label γ) (F.scalar γ))
    (height:131071 + M.overhead.toNat ≤ w.deg)
    (sub:Δ ⊆ Γ) (live: ∀ J ∈ «X»,Active J ∧ dual J)
    (cover:Covered F Δ paid «X») (fit:Fits «X» cap) (old:Box)
    (cost:Priced w w.env «X» fee) :
    ∃ (next:Finset K) (S:Finset Surface),
      Paid F (evaluated crt (word M)) w Δ next S ∧
      origins S = keep (evaluated crt (word M)) w «X» ∧
      Fits (origins S) cap ∧ next ⊆ Δ ∧
      next.card + dot (carry old fee) (mass (origins S)) ≤
        paid.card + dot old (mass «X») + dot (extra old fee) cap:=by
  obtain ⟨S,ready,e⟩:=realize (evaluated crt (word M)) w «X» live
  have incl:origins S ⊆ «X» :=by rw [e]; exact filter_subset _ _
  have bill: ((«X» \ origins S).biUnion (marks F Δ)).card ≤ dot fee (mass («X» \ origins S)):=by
    refine cut_bill (F:=F) («X» := «X») («Y» :=origins S) (w:=w)
      height sub (fun J m => (live J m).1) w.slope cost ?_
    intro J m
    obtain ⟨hx,absent⟩:=mem_sdiff.mp m
    rw [e] at absent
    have fail: ¬ Test (evaluated crt (word M)) w (J.comap toJet):=
      fun ok => absent (mem_filter.mpr ⟨hx,ok⟩)
    obtain ⟨P,b,out,zero⟩:=failed_test F crt regular residue fail
    exact ⟨P,b,out,fun γ mg => zero γ (sub (mem_filter.mp mg).1)⟩
  obtain ⟨next,cov,small,bound⟩:=pay_step cover incl fit old bill
  refine ⟨next,S,⟨ready,?_⟩,e,K1_14_2_2.fits_mono incl fit,small,bound⟩
  intro γ m
  rcases cov γ m with p|⟨J,hJ,onJ⟩
  · exact Or.inl p
  obtain ⟨q,hq,rfl⟩:=mem_image.mp hJ
  exact Or.inr ⟨q,hq,(incidence_iff q _ _).mp onJ⟩


end
end Koala6980.Part32
