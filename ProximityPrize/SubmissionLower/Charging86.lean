import ProximityPrize.SubmissionLower.Arithmetic86
import ProximityPrize.SubmissionLower.Proof07Companion
import ProximityPrize.SubmissionLower.Proof05

/-! Each successful escape either extends to the next order or
produces a common equation. Price all factors in one disjoint
assignment, with the appropriate multiplier for that order. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace Koala6979.Proof07
noncomputable section
open Finset
open K1 (K)
open K1_13 (Shape InBox Geom embed)
open K1_13_6 (GenericField)
open Koala6978.Jet4.Subcase2b (GenJets)
open Koala6978.Jet4.Subcase2bCore
open Part41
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

open Pass86
namespace Retained
variable {w:Word} {Γ:Finset K} {s:Scalar} {hm:Messages6979 w Γ s}
variable {D:Retained hm} {J:Columns} {W H:GenJets} {n:ℕ} {a:ℕ → GenJets}

/-- At retained branches the smooth-pair alternative is supplied directly. -/
structure Source86 (D:Retained hm) (J:Columns):Prop where
  down:Part41.Down J
  box:Part41.BankColumns J
  count:J.card = Part41.supportSize
  cases:∀ (P:Surface) (hP:P ∈ D.T),@Koala6977.HigherDetect.PrimeCases GenericField _ P (D.prime P hP)
  supply:∃ t,Part41.sourceMass - 3*Part41.supportSize ≤ Part41.prefixMass (Part41.ranks D.data J) t

def Free86 (D:Retained hm) (J:Columns) (H:GenJets) (u:ℕ):Prop:=
  ∀ f:GenJets, Irreducible f → f∣H → ∃ W∈layer D.data J u, ¬f∣W

theorem raw86 (src:D.Source86 J) {u:ℕ} {r v:Shape}
    (hn:H≠0) (esc:Free86 D J H u) (chart:Chart85 D.data r)
    (hp:r.b < K1.p) (ht:r.t < K1.p) (pack:Packing r v) :
    1920*u*mass D.data D.T H ≤ dot v (ch (shape4 H)):=by
  by_cases hunit:IsUnit H
  · have e:mass D.data D.T H=0:=mass_unit D.data hunit
    rw [e,mul_zero]
    exact Nat.zero_le _
  obtain ⟨G,hg,hbox,hon⟩:=chart
  obtain ⟨A,part,fit,he,dis,cover⟩:=D.charts hg hbox hp ht hon
  obtain ⟨Q,hQ,hQ0,hcop⟩:=avoid_product hn hunit esc
  have hbig:=price_on_charts D.data D.mixed A part (fun f => coverChart r (shape4 f))
    he dis cover hn hQ0 hcop (mem_box4Submodule_iff.mp (layer_box D.data src.box u hQ))
    ((mem_layer D.data).mp hQ).2
  exact hbig.trans (packing_sum A shape4 fit pack (ch (shape4 H))
    ⟨le_max_right _ _,(index_range H).2⟩)


theorem raw89 (src:D.Source86 J) {u:ℕ} {r v:Shape}
    (hn:H≠0) (esc:Free86 D J H u) (chart:Chart85 D.data r)
    (hp:r.b < K1.p) (ht:r.t < K1.p) (pack:Packing r v) :
    1920*u*mass D.data D.T H ≤ dot v (shape4 H):=by
  by_cases hunit:IsUnit H
  · have e:mass D.data D.T H=0:=mass_unit D.data hunit
    rw [e,mul_zero]
    exact Nat.zero_le _
  obtain ⟨G,hg,hbox,hon⟩:=chart
  obtain ⟨A,part,fit,he,dis,cover⟩:=D.charts hg hbox hp ht hon
  obtain ⟨Q,hQ,hQ0,hcop⟩:=avoid_product hn hunit esc
  have hbig:=D.price_on_charts89 A part (fun f => coverChart r (shape4 f))
    he dis cover hn hQ0 hcop (mem_box4Submodule_iff.mp (layer_box D.data src.box u hQ))
    ((mem_layer D.data).mp hQ).2
  exact hbig.trans (packing89 A shape4 fit pack (shape4 H)
    (index_range H))


def Open86 (D:Retained hm) (J:Columns) (W:GenJets) (u:ℕ):Prop:=
  ∀ f:GenJets, Irreducible f → f∣W → 335 ≤ weight f →
    ∃ Q∈layer D.data J u, ¬f∣Q

def Modest86 (D:Retained hm) (W:GenJets):Prop:=
  ∀ f:GenJets, Irreducible f → f∣W → weight f<335 →
    1920*mass D.data D.T f ≤ min (dot floorV (shape4 f)) (floorX*(shape4 f).b + floorL*(shape4 f).j)

theorem dot_mono86 {v w s t:Shape} (hv:InBox v w) (hs:InBox s t) : dot v s ≤ dot w t:=
  Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul hv.1 hs.1)
    (Nat.mul_le_mul hv.2.1 hs.2.1)) (Nat.mul_le_mul hv.2.2 hs.2.2)

private theorem add_small86 {u:ℕ} (sp:Proof05.SplitAt 335 W H n a)
    (hn:W≠0) (sm:D.Modest86 W) (v:Shape)
    (small:∀ x, u*min (dot floorV x) (floorX*x.b + floorL*x.j) ≤ dot v x)
    (big:1920*u*mass D.data D.T H ≤ dot v (shape4 H)) :
    1920*u*mass D.data D.T W ≤ dot v (shape4 W):=by
  have ha (i:ℕ) (hi:i∈range n):1920*u*mass D.data D.data.T (a i) ≤ dot v (shape4 (a i)):=by
    obtain ⟨hir,hlt⟩:=sp.small i hi
    have hd:a i ∣ W:=by
      rw [sp.eq]
      exact (dvd_prod_of_mem a hi).trans (dvd_mul_left _ _)
    have hw:weight (a i)<335:=lt_of_not_ge (fun h => hlt (Or.inl h))
    rw [mul_comm 1920 u,mul_assoc]
    exact (Nat.mul_le_mul_left u (sm (a i) hir hd hw)).trans (small _)
  have nz:H*(∏ i ∈ range n, a i)≠0:=sp.eq ▸ hn
  obtain ⟨h₁,h₂⟩:=mul_ne_zero_iff.mp nz
  have hm:mass D.data D.data.T W = mass D.data D.T H + ∑ i∈range n,mass D.data D.T (a i):=by
    rw [sp.eq,mass_mul D.data D.additive h₁ h₂,mass_prod D.data D.additive _ _ h₂]
    rfl
  change 1920*u*mass D.data D.data.T W ≤ _
  rw [hm,mul_add,mul_sum]
  refine (Nat.add_le_add big (sum_le_sum ha)).trans ?_
  obtain ⟨hb,hj,ht⟩:=sp.debit hn
  simp only [dot,hb,hj,ht,sum_add_distrib,←mul_sum,mul_add]
  omega

theorem affine86 (src:D.Source86 J) {u:ℕ} {g:Tag}
    (hn:W≠0) (sm:D.Modest86 W) (esc:D.Open86 J W u)
    (hg:Chart85 D.data g.root) (hp:g.root.b<K1.p) (ht:g.root.t<K1.p)
    (pack:Packing g.root g.vector) :
    1920*u*mass D.data D.T W ≤ dot (v1 u g) (shape4 W) ∨
    1920*u*mass D.data D.T W ≤ dot (v2 u g) (shape4 W):=by
  obtain ⟨H,n,a,sp⟩:=Proof05.split_at 335 hn
  have dvd:H∣W:=by rw [sp.eq];exact dvd_mul_right _ _
  have openH:D.Free86 J H u:=by
    intro f hf hd
    refine esc f hf (hd.trans dvd) ?_
    exact (sp.large _ hf hd).resolve_right (by intro h;have:=h.1;omega)
  have nz:H≠0:=fun z => hn (by rw [sp.eq,z,zero_mul])
  have raw:=raw86 src nz openH hg hp ht pack
  have fit:InBox g.vector (v1 u g):=⟨le_max_left _ _,le_max_left _ _,le_rfl⟩
  have hv:=raw.trans (dot_mono86 fit ⟨le_rfl,le_rfl,le_rfl⟩)
  by_cases h:(shape4 H).j ≤ (shape4 H).b
  · left
    refine add_small86 sp hn sm _ ?_ ?_
    · intro x
      refine (Nat.mul_le_mul_left _ (min_le_left _ _)).trans ?_
      unfold dot
      rw [mul_add,mul_add,←mul_assoc,←mul_assoc,←mul_assoc]
      exact Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul_right _ (le_max_right _ _))
        (Nat.mul_le_mul_right _ (le_max_right _ _)))
        (by simp [floorV])
    simpa only [ch,max_eq_left h] using hv
  · right
    refine add_small86 sp hn sm _ ?_ (hv.trans ?_)
    · intro x
      refine (Nat.mul_le_mul_left _ (min_le_right _ _)).trans ?_
      rw [mul_add,←mul_assoc,←mul_assoc]
      exact (Nat.add_le_add (le_refl _) (Nat.mul_le_mul_right _ (le_max_left _ _))).trans
        (Nat.le_add_right _ _)
    simp only [dot,v2,ch,max_eq_right (le_of_not_ge h)]
    rw [←add_mul]
    exact Nat.add_le_add_right ((Nat.mul_le_mul_right _ (le_max_right _ _)).trans
      (Nat.le_add_left _ _)) _

theorem affine89 (src:D.Source86 J) {u:ℕ} {g:Tag}
    (hn:W≠0) (sm:D.Modest86 W) (esc:D.Open86 J W u)
    (hg:Chart85 D.data g.root) (hp:g.root.b<K1.p) (ht:g.root.t<K1.p)
    (pack:Packing g.root g.vector) :
    1920*u*mass D.data D.T W ≤ dot (v1 u g) (shape4 W):=by
  obtain ⟨H,n,a,sp⟩:=Proof05.split_at 335 hn
  have dvd:H∣W:=by rw [sp.eq];exact dvd_mul_right _ _
  have openH:D.Free86 J H u:=by
    intro f hf hd
    refine esc f hf (hd.trans dvd) ?_
    exact (sp.large _ hf hd).resolve_right (by intro h;have:=h.1;omega)
  have nz:H≠0:=fun z => hn (by rw [sp.eq,z,zero_mul])
  have raw:=raw89 src nz openH hg hp ht pack
  have fit:InBox g.vector (v1 u g):=⟨le_max_left _ _,le_max_left _ _,le_rfl⟩
  have hv:=raw.trans (dot_mono86 fit ⟨le_rfl,le_rfl,le_rfl⟩)
  refine add_small86 sp hn sm _ ?_ ?_
  · intro x
    refine (Nat.mul_le_mul_left _ (min_le_left _ _)).trans ?_
    unfold dot
    rw [mul_add,mul_add,←mul_assoc,←mul_assoc,←mul_assoc]
    exact Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_right _ (le_max_right _ _))
      (Nat.mul_le_mul_right _ (le_max_right _ _)))
      (by simp [floorV])
  exact hv

theorem direct86 (src:D.Source86 J) {u:ℕ} {f:GenJets} (hf:Irreducible f)
    (hp:(shape4 f).b<K1.p)
    (esc:∃ Q∈layer D.data J u, ¬f∣Q) {x:Shape}
    (hu:InBox (shape4 f) x) :
    1920*u*mass D.data D.T f ≤ Pass86.direct x (decide ((shape4 f).t=0)):=by
  obtain ⟨Q,hQ,hrel⟩:=esc
  have hn:Q≠0:=fun hz => hrel (by rw [hz]; exact dvd_zero _)
  have hsub:through D.data f ⊆ D.data.T:=fun _ hx => ((mem_through D.data).mp hx).1
  by_cases meet:∃ P∈D.T,f∈P
  case neg =>
    have h:through D.data f=∅:=by
      ext P
      rw [mem_through];simp only [notMem_empty,iff_false]
      exact fun hx => meet ⟨P,hx⟩
    change 1920*u*mass D.data D.data.T f ≤ _
    rw [← mass_through D.data,h,mass,sum_empty,mul_zero]
    exact Nat.zero_le _
  let g:=if decide ((shape4 f).t=0) then lowerBox x else x
  have hchart:CommonChart D.data (through D.data f) (chart g):=by
    by_cases hz:(shape4 f).t=0
    · obtain ⟨q,hq,hqt,hfit,hinc⟩:=D.lower_lift hf hz hp meet
      simp only [g,hz,decide_true,ite_true]
      have hbox:InBox (shape4 q) (lowerBox x):=
        ⟨hfit.1.trans (Nat.succ_le_succ hu.1),hfit.2.1.trans
          (Nat.succ_le_succ hu.2.1),hfit.2.2⟩
      refine ⟨le_max_right _ _,le_rfl,le_max_right _ _,q,hq,by omega,?_,
        ⟨hbox.1.trans (le_max_left _ _),hbox.2.1.trans (le_max_left _ _),hbox.2.2⟩,?_⟩
      · rw [hqt]
        decide
      intro P hP
      obtain ⟨hP,hfP⟩:=(mem_through D.data).mp hP
      exact (hinc P hP hfP).1
    have ht:=Nat.pos_of_ne_zero hz
    simp only [g,hz,decide_false,Bool.false_eq_true,ite_false]
    refine ⟨le_max_right _ _,ht.trans_le hu.2.2,le_max_right _ _,f,hf,ht,?_,
      ⟨hu.1.trans (le_max_left _ _),hu.2.1.trans (le_max_left _ _),hu.2.2⟩,?_⟩
    · exact (f.degreeOf_le_totalDegree 3).trans_lt hp
    intro P hP
    exact ((mem_through D.data).mp hP).2
  have charge:=exact89 D.data D.mixed hsub hchart hf.ne_zero hn (s:=bank)
    (hf.isRelPrime_iff_not_dvd.mpr hrel)
    (mem_box4Submodule_iff.mp (layer_box D.data src.box u hQ)) (r:=u)
    (fun P hP => ((mem_layer D.data).mp hQ).2 P (hsub hP))
  rw [mass_through D.data] at charge
  have hb:clip bank=bank:=by rfl
  rw [hb] at charge
  refine charge.trans ?_
  unfold Pass86.direct
  rw [←Proof08.naturalCost_eq]
  exact B_A_mono_left hchart.1 hchart.2.1 hchart.2.2.1
    ⟨by decide,by decide⟩ hu

end Retained
end
end Koala6979.Proof07
