import ProximityPrize.SubmissionLower.BranchCodec20
import ProximityPrize.SubmissionLower.BoxClips20
import ProximityPrize.SubmissionLower.BoxCutPack19
import ProximityPrize.SubmissionLower.BoxChestCash20
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 65000000
set_option maxRecDepth 60000
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module abk.Geometry abk.agR
open aeP Raw aae adI aab aaq
open ProximityPrize.Benchmark abk.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {fam:Family} {ρ:K →+* k} {z:K}
 {R H:ahI k} {D:Polynomial k} {S:ajz k} {δ γ:ℕ}
 {μ:I→ℕ} {J:Finset I} {P:Polynomial k}
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
 [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
 [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => ajD E ρ fam
open ai8
variable {I₀:Finset K} {row:ai8} {ajE:ℕ} {o:aiH}
namespace bQN
open bF8 Plane
open aaf
variable {δ₀:Derivation ℤ Φ Φ}
variable {yc:ℕ}
variable {G:MvPolynomial Coord E} {χ:I→ℕ} {N:ℕ}
local notation "activeSites" => aeZ (toE H) jets (akt fam jets H)
local notation "screen" => ajR (toE H) G jets (akt fam jets H)
theorem c7b
  (τ:bF6 ρ fam D S)
  (hh:Raw.Rich fam jets R H N) (g:bGa k fam jets)
  (hφ:principal φ (toE H)) (hf:Fractions φ.toRingHom)
  (hd:aeO φ (toE H) g.d δ₀)
  (hdg:(toE H).degreeOf 3=1)
  (hμ:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))
  (hχ:∀i,χ i≤r) (hmark:bF7 ρ fam χ n)
  (hp:jXH H.totalDegree (Raw.index H) (c6Y.agd H) N (altitude (131071+D.natDegree) H)
   D.natDegree n (∑i,μ i) (∑i,χ i) r)
  (hj:j≤1100000000)
  (hh₁:altitude (131071+D.natDegree) H≤j):False:=by
 obtain⟨p,row,d5i,hc₀,a,w,l,m,e,t,cut,o,fee,hcheck,hfund⟩:=hp
 obtain⟨hok,hc,hc',hz,hb,hu⟩:=hc₀
 have hv:=hc'.regular hh.full g.toMidSetup hh.aaS
 have hs:activeSites⊆akt fam jets H:=filter_subset ..
 obtain⟨T,hT,hcard,hmark'⟩:=hmark _ (hs.trans hh.full.inside) _ hv
 have hv':0+1000000*(p+4)<T.card:=
  (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (show p+4<p+1+4 by omega) (by decide:0<1000000)) 0).trans_le hcard
 have ht:=hc.aaS.trans_lt hv'
 have h':=hh.full.restrict (hT.trans hs) (card_pos.mp (lt_trans (by decide) ht))
 have hR:aeU k (toE H):=
  (aze (E:=E) (aFw.mp hh₁)).short hj ((ajn H).le.trans hh.full.small)
 have he:∀z∈T,eval (jets z) (pderiv 3 (toE H))≠0:=
  fun _ hz=>(mem_filter.mp (hT hz)).2
 have h₃:pderiv 3 (pderiv 3 (toE H))=0:=
  pderiv_eq_zero_of_degreeOf_eq_zero (by have:=degreeOf_pderiv_le_sub_one 3 (toE H);omega)
 have hw:abo Fin.val (Raw.index H) (toE H):=Finset.sup_le_iff.mp h'.index.le
 have hl:Law (toE H) 3 H.totalDegree (Raw.index H):=⟨h'.degree.le,hw,fun i _=>by omega⟩
 have hrun:bGe (toE H) g.d jets T row.s row.t:=
  bGe.linear (g.afc h'.inside) h'.afN he hl (hok.positive.trans hok.bn4) hb hu h₃
 rw[zero_add] at hv'
 exact jXB τ hh.toAtom h' g hR hφ hf (hT.trans hs) he ((by decide:1<10000000000000000).trans ht)
  (hc.smooth.trans_lt (by rwa[zero_add])) hd hrun hdg hz hok (by exact_mod_cast hv')
  hcheck hμ hχ hmark' hfund
theorem c7e {six:Bool}
  (τ:bF6 ρ fam D S)
  (hh:Raw.Rich fam jets R H N) (g:bGa k fam jets)
  (hφ:principal φ (toE H)) (hf:Fractions φ.toRingHom)
  (hd:aeO φ (toE H) g.d δ₀)
  (hdg:(toE H).degreeOf 3=2)
  (hbl:8≤H.totalDegree) (hbh:H.totalDegree≤39) (hu:0<Raw.index H)
  (hG:G∈flat.frame E (H.totalDegree-2) (Raw.index H-6)) (hno:¬ (toE H)∣G)
  (hrun:bGe (toE H) g.d jets screen (2*max H.totalDegree 8-4) (jXK six (Raw.index H)))
  (hμ:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))
  (hχ:∀i,χ i≤r) (hmark:bF7 ρ fam χ n)
  (hplans:jXI six H.totalDegree (Raw.index H) (c6Y.agd H) N (altitude (131071+D.natDegree) H)
   D.natDegree n (∑i,μ i) (∑i,χ i) r)
  (hj:j≤1100000000)
  (hh₁:altitude (131071+D.natDegree) H≤j):False:=by
 obtain⟨m₀,p,row,ad3,hok,hc,hc',⟨a,w,l,m,e,t,cut,o,fee,hcheck,hfund⟩,hz,hq,hs',ht'⟩:=hplans
 have hQ:width (toE H)≤row.q:=hq.symm ▸ (ahg _).trans hh.full.index.le
 rw[←hs',←ht'] at hrun
 have hv:=ai5.regular hc' hh.full g.toMidSetup hh.aaS ad3 hG hno
 have hs:screen⊆akt fam jets H:=(filter_subset _ _).trans (filter_subset _ _)
 obtain⟨T,hT,hcard,hmark'⟩:=hmark _ (hs.trans hh.full.inside) _ hv
 have hv':0+1000000*(p+4)<T.card:=
  (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (show p+4<p+1+4 by omega) (by decide:0<1000000)) 0).trans_le hcard
 have ht:=hc.aaS.trans_lt hv'
 have h':=hh.full.restrict (hT.trans hs) (card_pos.mp (lt_trans (by decide) ht))
 have hR:aeU k (toE H):=
  (aze (E:=E) (aFw.mp hh₁)).short hj ((ajn H).le.trans hh.full.small)
 have he:∀z∈T,eval (jets z) (pderiv 3 (toE H))≠0:=
  fun _ hz=>(mem_filter.mp (mem_filter.mp (hT hz)).1).2
 have hrun':bGe (toE H) g.d jets T row.s row.t:=by
  obtain⟨M,hreg,ht⟩:=hrun
  exact⟨M,fun z hz=>hreg z (hT hz),ht⟩
 rw[zero_add] at hv'
 exact jXE τ hh.toAtom h' g hR hφ hf (hT.trans hs) he ((by decide:1<10000000000000000).trans ht)
  (hc.smooth.trans_lt (by rwa[zero_add])) hd hrun' hdg hz hbl hbh hu hQ hok (by exact_mod_cast hv')
  hcheck hμ hχ hmark' hfund
end bQN
end aaa.aap
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 7500000
set_option maxRecDepth 34000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace aaa.aap.bF8
open Biv aab adI
def Bundle.boxBill20 (d b u r i j m n p : ℕ) (row : ai8) (z : Rule) (pack : Bundle) : Bool :=
  (if d=3 then ddL.test pack.o row b u pack.v.a pack.v.w pack.v.l pack.v.e p
    else pack.o.neU row b u pack.v.a pack.v.w pack.v.l pack.v.e p 0) &&
  pack.v.dFZ b u i j m n r pack.o.cap z

theorem boxBill20_eq : Bundle.boxBill20=Bundle.check := by
  funext d b u r i j m n p row z pack
  simp only [Bundle.boxBill20,Bundle.check,dF0]
end aaa.aap.bF8

namespace aaa.adI
open MvPolynomial Finset abk.Geometry abk.agR aae abk.Protocol
open abk.a5m abk.a5m.Orbit Raw aeP aaq
open ProximityPrize.Benchmark bF1 bF4 bFY abk.asb
open aap aap.bF8 aab Plane aaf
open scoped Classical Pointwise


namespace bGP
variable {a b d e h i j k l m n p q r s u v w x y N U L W : ℕ} {z : Rule} {row : ai8}

def c6W (d b u N L h n s U r : ℕ) : Prop :=
  if d=0 then ∃ (p : ℕ) (row : ai8), c6y.c6z b u N p row ∧ c6y.c6x b u L h n s U r p row
  else if d=3 then a5l b u N L h n s U r else aEk d b u N L h n s U r

def c6U (d b u N L h n s U r : ℕ) : Prop :=
  ∀ gc, gc≤u → c6W d b u N L h n s U r ∨
    bQN.c6X false d b u gc N L h n s U r

def aj0 (d b u N r i j m n : ℕ) (z : Rule) : Prop :=
  Range b i j m n z (fun L h x s U => c6U d b u N L h x s U r)

def check (d b u r i j m n p : ℕ) (row : ai8) (z : Rule) (pack : Bundle) : Bool :=
  if d=0 then
    c6y.test pack.o row b u pack.v.a pack.v.w pack.v.l pack.v.e p &&
      pack.v.dFZ b u i j m n r pack.o.cap z
  else pack.boxBill20 d b u r i j m n p row z

theorem buy {m₀ : ℕ} (h : Info d b u N m₀ p row) (pack : Bundle)
    (ht : check d b u r i j m n p row z pack=true) : aj0 d b u N r i j m n z := by
  intro L h₀ x s U hf hh hl hr hm hn hd hg gc hgc
  apply Or.inl
  by_cases hq : d=0
  · subst d
    rw [check,if_pos rfl,dF0,Bool.and_eq_true] at ht
    have hv := cff.cfu ht.2 hf hh hl hr hm hn hd hg
    obtain ⟨ok,h₁,h₂,he⟩ := h
    simp only [show ¬0=3 by decide,show ¬0=2 by decide,ite_false] at he
    obtain ⟨rfl,-,-,hz,hs,ht'⟩ := he
    rw [c6W,if_pos rfl]
    exact ⟨p,row,⟨ok,h₁,h₂,hz,hs,ht'⟩,⟨_,_,_,_,_,_,_,_,ht.1,hv⟩⟩
  rw [c6W,if_neg hq]
  rw [check,if_neg hq,boxBill20_eq] at ht
  exact h.aKV pack ht _ _ _ _ _ hf hh hl hr hm hn hd hg

theorem bRr
    (hf : ∀ gc, gc≤u → bQN.bQM false d b u gc N r i j m n z) :
    aj0 d b u N r i j m n z := by
  intro L h x s U hh hf' hl hr hm hn hd hg gc hgc
  exact Or.inr (hf gc hgc L h x s U hh hf' hl hr hm hn hd hg)

theorem aj0.bHP (h₁ : aj0 d b u N r i k m n z) (h₂ : aj0 d b u N r (k+1) j m n z) :
    aj0 d b u N r i j m n z := by
  intro L h x s U hf hh hl hr hm hn hd hg
  by_cases h₀ : L≤k
  · exact h₁ L h x s U hf hh hl h₀ hm hn hd hg
  exact h₂ L h x s U hf hh (by omega) hr hm hn hd hg

theorem aj0.b4F (h₁ : aj0 d b u N r i j m k z) (h₂ : aj0 d b u N r i j (k+1) n z) :
    aj0 d b u N r i j m n z := by
  intro L h x s U hf hh hl hr hm hn hd hg
  by_cases h₀ : x≤k
  · exact h₁ L h x s U hf hh hl hr hm h₀ hd hg
  exact h₂ L h x s U hf hh hl hr (by omega) hn hd hg

def cfs {k : Type} [Field k] (ρ : K →+* k) (fam : Family) (d b u W L h s : ℕ) : Prop :=
  ∃ (r n : ℕ) (χ : I → ℕ), (∀ i, χ i ≤ r) ∧ bF7 ρ fam χ n ∧
    c6U d b u W L h n s (∑ i, χ i) r

def Low (d b u W i j : ℕ) : Prop :=
  ∀ (k E : Type) [Field k] [Field E] [Algebra (Polynomial k) E]
    [IsFractionRing (Polynomial k) E] [Infinite E] [CharP k 2130706433] [CharP E 2130706433]
    (ρ : K →+* k) (fam : Family) (F H : ahI k) (h : ℕ) (μ : I → ℕ),
    Atom F H → ajh fam 132167 → H.totalDegree=b → Raw.index H=u →
    (∀ i, ajj (aSW ρ i) (word ρ fam i) H (μ i)) →
    891 ≤ h → h ≤ 1096 → i ≤ altitude (131071+h) H → altitude (131071+h) H ≤ j →
    cfs ρ fam d b u W (altitude (131071+h) H) h (∑ i, μ i)



theorem Low.glue (hl : Low d b u W i L) (hr : Low d b u W (L+1) j) : Low d b u W i j := by
  intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hu hm hs ht hi hj
  by_cases he : altitude (131071+h) H ≤ L
  · exact hl k E ρ fam F H h μ ha fit hb hu hm hs ht hi he
  exact hr k E ρ fam F H h μ ha fit hb hu hm hs ht (by omega) hj

theorem cfv (p : aj0 d b u W 0 i j 0 0 ⟨1,0,0,262144*(b+u),0,0⟩) :
    Low d b u W i j := by
  intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hu hm hs ht hi hj
  have hsum : ∑ r, μ r ≤ 262144*(b+u) := by
    calc
      _ ≤ ∑ _r : I, (b+u) := sum_le_sum fun r _ =>
        (aHV ha (hm r).divides).trans (by omega)
      _ = _ := by rw [sum_const,card_univ,IRSProfile.card_index,smul_eq_mul]
  refine ⟨0,0,fun _ => 0,fun _ => le_rfl,cfy ρ fam,?_⟩
  apply p _ _ _ _ _ hs ht hi hj le_rfl le_rfl
  · rw [←hb]
    exact aFu _ ha.prime.ne_zero
  simp [Rule.aMy,hsum]

structure c6T (b u W i j : ℕ) : Prop where
  linear : Low 0 b u W i j
  guard : 6≤u → Low 2 b u W i j
  c7a : 6≤u → Low 3 b u W i j

theorem bIM (hb : 8≤b) (hb' : b≤39) (hu : u≤8)
    (cost : cdn.c6V b u (1000000000000*q) j)
    (low : c6T b u (1000000000000*q) (131962*b) j) :
    bGc b u q := by
  intro k E _ _ _ _ _ _ _ _ ρ fam F H T ha ht g hH fit bGl he he'
  subst b u
  by_contra! hn
  obtain ⟨_,_,_,_,_,ch,h₁,h₂⟩ := bGl
  obtain ⟨D,S,τ⟩ := bGt ρ ch h₁ h₂
  have hsub : T ⊆ akt fam (ajD E ρ fam) H :=
    fun z hz => mem_filter.mpr ⟨ht.inside hz, ht.afN z hz⟩
  have hr : Raw.Rich fam (ajD E ρ fam) F H (1000000000000*q) :=
    ⟨ha,⟨⟨ht.toTypeCap,filter_subset ..,ht.nonempty.mono hsub,
      fun _ hz => (mem_filter.mp hz).2⟩,ht.active,ht.small⟩,hn.trans_le (card_le_card hsub)⟩
  obtain ⟨s,hs⟩ := cost.high
  have hj : altitude (131071+D.natDegree) H ≤ j :=
    (aFx (by have := τ.anE;omega : 131071+D.natDegree ≤ 132167) H).trans
    (Nat.le_of_lt_succ (bF4.upper ha ht g hH fit hn cost.aTs hs))
  have hi := (Nat.mul_le_mul_right H.totalDegree
    (show 131962≤131071+D.natDegree by have := τ.floor;omega)).trans
    (aFu _ ha.prime.ne_zero)
  choose μ hm using fun i => aIG ha (aSW ρ i) (word ρ fam i)
  have useLow {d : ℕ}
      (hh : Low d H.totalDegree (Raw.index H) (1000000000000*q) (131962*H.totalDegree) j) :=
    hh k E ρ fam F H D.natDegree μ ha fit rfl rfl hm τ.floor τ.anE hi hj
  obtain ⟨Φ,hΦ,hEΦ,φ,hφ,hf⟩ := aap.field (E:=E) hr.full.prime
  obtain ⟨δ₀,hd⟩ := afb hφ hf g.d
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  let P := MvPolynomial.map (algebraMap (Polynomial k) E) H
  have hw : width P ≤ Raw.index H := (ahg _).trans hr.full.index.le
  have hdeg : 3*P.degreeOf 3 ≤ Raw.index H := by
    rw [mul_comm]
    rw [← Nat.le_div_iff_mul_le (by decide : 0<3)]
    refine degreeOf_le_iff.mpr fun x hx => ?_
    have hc : abo Fin.val (Raw.index H) P := Finset.sup_le_iff.mp hr.full.index.le
    have h₀ : adI.ord x ≤ Raw.index H := hc x hx
    rw [adI.ad8] at h₀
    omega
  by_cases h₀ : P.degreeOf 3≤1

  · have h₃ : 3 ∈ P.vars := hr.full.active
    have hh : P.degreeOf 3 = 1 := le_antisymm h₀ (Nat.one_le_iff_ne_zero.mpr
      (mem_vars_iff_degreeOf_ne_zero.mp h₃))
    obtain ⟨r,n,χ,hχ,hmk,hs⟩ := useLow low.linear
    rcases hs _ (c6Y.c6Z H) with hs|hs
    · rw [c6W,if_pos rfl] at hs
      obtain ⟨p,row,hgrant,hburn⟩ := hs
      exact c6y.c6Q τ hr g hφ hf hd hh hm hχ hmk hgrant hburn cost.bound hj
    exact bQN.c7b τ hr g hφ hf hd hh hm hχ hmk
      (by simpa [bQN.c6X] using hs) cost.bound hj
  have h₂ : P.degreeOf 3=2 := by omega
  obtain ⟨hG,hno⟩ := aaa.aap.bnF.cfx hr.full h₂
  rcases cfq.c7d hr.full g hφ hf hd h₂ hb' with hrun|hguard
  · obtain ⟨r,n,χ,hχ,hmk,hs⟩ := useLow (low.c7a (by omega))
    rcases hs _ (c6Y.c6Z H) with hs|hs
    · exact c7g τ hr g hφ hf hd h₂ hb hb' (by omega) hG hno hrun
        hm hχ hmk hs cost.bound hj
    exact bQN.c7e (six:=false) τ hr g hφ hf hd h₂ hb hb' (by omega) hG hno hrun
      hm hχ hmk (by simpa [bQN.c6X] using hs) cost.bound hj
  obtain ⟨r,n,χ,hχ,hmk,hs⟩ := useLow (low.guard (by omega))
  rcases hs _ (c6Y.c6Z H) with hs|hs
  · exact c7c (d:=2) τ hr g hφ hf hd (by change P.degreeOf 3 ≤ 5;omega) hw
      (.inr ⟨by decide,hguard⟩) hm hχ hmk hs cost.bound hj
  exact bQN.c7f (d:=2) (mult:=2) τ hr g hφ hf hd (by change P.degreeOf 3 ≤ 5;omega) hw
    (.inr ⟨by decide,hguard⟩) hm hχ hmk (by simpa [bQN.c6X] using hs) cost.bound hj

end bGP
end aaa.adI
end
end
section
-- The quadratic speed lemma here uses the unconditional v=1 case of QuickBound18.quick.
/-! A bounded criterion for a fast quadratic motion or two independent vectors. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane
open aaf Gauge abm MvPolynomial abk.Geometry abk.agR
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ} {H G A B C₀ Δ P Q U V W:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E} {δ:Derivation ℤ Φ Φ}
 {a b c i j m n t u:ℕ} {x y z w:Φ}
local notation "pd" => MvPolynomial.pderiv
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
namespace bnF
variable {F J K L M N:MvPolynomial Coord E}
local notation "Script" => MvPolynomial Coord E
local notation "Z" => base φ 2
theorem ddR [CharP E 2130706433] [CharP Φ 2130706433]
  (hp:aab.principal φ H) (hφ:Fractions φ.toRingHom)
  (hH:φ (pd 3 H)≠0) (hd:H.degreeOf 3=2)
  (hb:H.totalDegree≤b) (hl:8≤b) (hh:b≤39)
  (hw:abo Fin.val u H) (hs:6≤u)
  (hf:Flow φ d₀ δ) (hz:δ z=0) (ht:Transcendental Z z)
  (hx:axis φ 2∈IntermediateField.adjoin Z {z})
  (hr:aOL φ (fun _=>1) z m t) (hm:0<m) (ht₀:12*b*t<2130706433):
  ∃R V,adJ d₀ H R V (2*b-4) (2*u-9):=by
 obtain⟨c,_,hc⟩:=aib.ddN hp (aib.ddO hf ht hz hx)
 rw[hd] at hc
 have ha:active (pd 3 (pd 3 H)) 1:=by
  have cap:abo (aib.scale (c+3)) ((c+3)*2) H:=agS.mp hc
  have cap₀:abo (aib.scale (c+3)) 0 (pd 3 (pd 3 H)):=
   ((cap.pd 3).pd 3).mono (by simp[aib.scale];omega)
  intro i hi
  obtain⟨ν,hν,hi⟩:=(mem_vars_iff_mem_support i).mp hi
  have hv:=cap₀ ν hν
  rw[aib.ddP] at hv
  have hi':=Finsupp.mem_support_iff.mp hi
  by_contra hg
  have:i=2∨i=3:=by omega
  rcases this with rfl|rfl
  · omega
  rw[add_mul] at hv
  omega
 have hv:=quick hp hφ hH hd (ddQ hd) ha hb hl hh hw (by omega) hf hz ht hx hr hm ht₀
  (v:=1) (.inl rfl)
 rwa[show 2*u-8-1=2*u-9 by omega] at hv
theorem ddS [CharP E 2130706433] [CharP Φ 2130706433]
  (hp:aab.principal φ H) (hφ:Fractions φ.toRingHom)
  (hn:φ (pd 3 H)≠0) (hd:aeO φ H d₀ δ) (hdeg:H.degreeOf 3=2)
  (hb:H.totalDegree≤b) (hl:8≤b) (hh:b≤39)
  (hw:abo Fin.val u H) (hs:6≤u):
  (∃R V,adJ d₀ H R V (2*b-4) (2*u-9))∨ddM φ δ b:=by
 by_cases hq:∃R V,adJ d₀ H R V (2*b-4) (2*u-9)
 · exact .inl hq
 right
 intro z m t hz ht hr hm ht₀
 obtain⟨D,hD,hf⟩:=ae9 hd hn
 refine⟨fun i=>if i=0 then axis φ 2 else 1,linearIndependent_fin2.mpr ?_⟩
 simp only[one_ne_zero,↓reduceIte]
 refine⟨one_ne_zero,fun a ha=>hq (ddR hp hφ hn hdeg hb hl hh hw hs hD (hf _ hz) ht ?_ hr hm ht₀)⟩
 rw[←ha,Algebra.smul_def,mul_one]
 exact a.property
end bnF
end aaa.Plane
end
/-! A weighted guard obtained from the two independent vectors alternative. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane
open aaf Gauge abm MvPolynomial abk.Geometry abk.agR
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ} {H G A B C₀ Δ P Q U V W:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E} {δ:Derivation ℤ Φ Φ}
 {a b c i j m n t u:ℕ} {x y z w:Φ}
local notation "pd" => MvPolynomial.pderiv
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
namespace bnF
variable {F J K L M N:MvPolynomial Coord E}
local notation "Script" => MvPolynomial Coord E
local notation "Z" => base φ 2
variable {r k l p:ℕ} {h:Polynomial Φ}
theorem ddT [CharP E 2130706433] [CharP Φ 2130706433]
  (hp:aab.principal φ H) (hφ:Fractions φ.toRingHom)
  (hn:φ (pd 3 H)≠0) (hd:aeO φ H d₀ δ) (hdeg:H.degreeOf 3=2)
  (hb:H.totalDegree≤b) (hl:8≤b) (hh:b≤39)
  (hw:abo Fin.val u H) (hs:6≤u):
  (∃R V,adJ d₀ H R V (2*b-4) (2*u-9))∨cfr φ δ (aab.width H):=
 (ddS hp hφ hn hd hdeg hb hl hh hw hs).imp_right
  (ddM.guard hp hφ hn hd hb hh)
end bnF
end aaa.Plane
end
/-! Pad only the speedSix19 upper bounds. The screening budget and all
coefficient counts use the actual b and u. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module abk.Geometry abk.agR
open aeP Raw aae adI aab aaq
open ProximityPrize.Benchmark abk.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {fam:Family} {ρ:K →+* k} {z:K}
 {R H:ahI k} {D:Polynomial k} {S:ajz k} {δ γ:ℕ}
 {μ:I→ℕ} {J:Finset I}
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
 [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
 [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => ajD E ρ fam
open ai8
variable {I₀:Finset K} {row:ai8} {ajE:ℕ} {o:aiH}
open aaf
namespace cfq
variable {δ₀:Derivation ℤ Φ Φ}
 {P:MvPolynomial Coord E} {J₀:K→ Coord→E}
local notation "G₂" => pderiv 3 (pderiv 3 P)
local notation "screen" => ajR P G₂ J₀ I₀
theorem dcI
  (hp:Full fam J₀ P b u I₀) (g:bGa k fam J₀)
  (hφ:principal φ P) (hf:Fractions φ.toRingHom)
  (hd:aeO φ P g.d δ₀) (hdg:P.degreeOf 3=2)
  (hh:b≤39):
  bGe P g.d J₀ screen (2*max b 8-4) (2*max u 6-9)∨Plane.bnF.cfr φ δ₀ (width P):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hn:φ (pderiv 3 P)≠0:=fun h=>
  afh hp.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h))
 have hw:abo Fin.val u P:=Finset.sup_le_iff.mp hp.index.le
 rcases Plane.bnF.ddT hφ hf hn hd hdg (b:=max b 8)
   (u:=max u 6) (hp.degree.le.trans (le_max_left ..)) (le_max_right ..) (by omega)
   (hw.mono (le_max_left ..)) (le_max_right ..) with ⟨R,V,hq⟩|h
 · have hs:screen⊆I₀:=(filter_subset _ _).trans (filter_subset _ _)
   exact .inl (bGe.c7a (g.afc (hs.trans hp.inside)) (fun z hz=>hp.afN z (hs hz))
    (fun _ hz=>(mem_filter.mp (mem_filter.mp hz).1).2) hq (fun _ hz=>(mem_filter.mp hz).2))
 exact .inr h
end cfq
end aaa.aap
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module abk.Geometry abk.agR
open aeP Raw aae adI aab aaq
open ProximityPrize.Benchmark abk.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {fam:Family} {ρ:K →+* k} {z:K}
 {R H:ahI k} {D:Polynomial k} {S:ajz k} {δ γ:ℕ}
 {μ:I→ℕ} {J:Finset I} {P:Polynomial k}
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
 [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
 [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => ajD E ρ fam
open ai8
variable {I₀:Finset K} {row:ai8} {ajE:ℕ} {o:aiH}
namespace bF8
open ddL
open aaf
variable {δ₀:Derivation ℤ Φ Φ}
def dcH (b u N L h n s U r:ℕ):Prop:=
 ∃(m₀ p:ℕ) (row:ai8),720*m₀+ai5.ajO b u≤720*N ∧
  ai8.anJ b u row∧ajA b u m₀ p 0∧ajA b u m₀ (p+1) 0 ∧
  c6x b u L h n s U r p row∧row.aaN=2∧row.q=u ∧
  row.s=2*max b 8-4∧row.t=2*max u 6-9
variable {G:MvPolynomial Coord E} {χ:I→ℕ} {N:ℕ}
local notation "screen" => ajR (toE H) G jets (akt fam jets H)
theorem dcJ
  (τ:bF6 ρ fam D S)
  (hh:Raw.Rich fam jets R H N) (g:bGa k fam jets)
  (hφ:principal φ (toE H)) (hf:Fractions φ.toRingHom)
  (hd:aeO φ (toE H) g.d δ₀)
  (hdg:(toE H).degreeOf 3=2)
  (hbl:8≤H.totalDegree) (hbh:H.totalDegree≤39) (hu:0<Raw.index H)
  (hG:G∈flat.frame E (H.totalDegree-2) (Raw.index H-6)) (hno:¬ (toE H)∣G)
  (hrun:bGe (toE H) g.d jets screen (2*max H.totalDegree 8-4) (2*max (Raw.index H) 6-9))
  (hμ:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))
  (hχ:∀i,χ i≤r) (hmark:bF7 ρ fam χ n)
  (hplans:dcH H.totalDegree (Raw.index H) N (altitude (131071+D.natDegree) H)
   D.natDegree n (∑i,μ i) (∑i,χ i) r)
  (hj:j≤1100000000)
  (hh₁:altitude (131071+D.natDegree) H≤j):False:=by
 obtain⟨m₀,p,row,ad3,hok,hc,hc',⟨a,w,l,m,e,t,o,fee,hcheck,hfund⟩,hz,hq,hs',ht'⟩:=hplans
 have hQ:width (toE H)≤row.q:=hq.symm ▸ (ahg _).trans hh.full.index.le
 rw[←hs',←ht'] at hrun
 have hv:=ai5.regular hc' hh.full g.toMidSetup hh.aaS ad3 hG hno
 have hs:screen⊆akt fam jets H:=(filter_subset _ _).trans (filter_subset _ _)
 obtain⟨T,hT,hcard,hmark'⟩:=hmark _ (hs.trans hh.full.inside) _ hv
 have hv':0+1000000*(p+4)<T.card:=
  (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (show p+4<p+1+4 by omega) (by decide:0<1000000)) 0).trans_le hcard
 have ht:=hc.aaS.trans_lt hv'
 have h':=hh.full.restrict (hT.trans hs) (card_pos.mp (lt_trans (by decide) ht))
 have hR:aeU k (toE H):=
  (aze (E:=E) (aFw.mp hh₁)).short hj ((ajn H).le.trans hh.full.small)
 have he:∀z∈T,eval (jets z) (pderiv 3 (toE H))≠0:=
  fun _ hz=>(mem_filter.mp (mem_filter.mp (hT hz)).1).2
 have hrun':bGe (toE H) g.d jets T row.s row.t:=by
  obtain⟨M,hreg,ht⟩:=hrun
  exact⟨M,fun z hz=>hreg z (hT hz),ht⟩
 rw[zero_add] at hv'
 exact c6I τ hh.toAtom h' g hR hφ hf (hT.trans hs) he ((by decide:1<10000000000000000).trans ht)
  (hc.smooth.trans_lt (by rwa[zero_add])) hd hrun' hdg hz hbl hbh hu hQ hok (by exact_mod_cast hv')
  hcheck hμ hχ hmark' hfund
end bF8
end aaa.aap
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 7500000
set_option maxRecDepth 34000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset abk.Geometry abk.agR aae abk.Protocol
open abk.a5m abk.a5m.Orbit Raw aeP aaq
open ProximityPrize.Benchmark bF1 bF4 bFY abk.asb
open aap aap.bF8 aab Plane aaf
open scoped Classical Pointwise


namespace cdq
open aap.bF8
variable {a b d e h i j k l m n p q r s u v w x y N U L W : ℕ} {z : Rule} {row : ai8}

def c6W (d b u N L h n s U r : ℕ) : Prop :=
  if d=0 then ∃ (p : ℕ) (row : ai8), c6y.c6z b u N p row ∧ c6y.c6x b u L h n s U r p row
  else if d=3 then dcH b u N L h n s U r else aEk d b u N L h n s U r

def c6U (d b u N L h n s U r : ℕ) : Prop :=
  ∀ gc, gc≤u → c6W d b u N L h n s U r ∨
    bQN.c6X true d b u gc N L h n s U r

def aj0 (d b u N r i j m n : ℕ) (z : Rule) : Prop :=
  Range b i j m n z (fun L h x s U => c6U d b u N L h x s U r)

def check (d b u r i j m n p : ℕ) (row : ai8) (z : Rule) (pack : Bundle) : Bool :=
  if d=0 then
    c6y.test pack.o row b u pack.v.a pack.v.w pack.v.l pack.v.e p &&
      pack.v.dFZ b u i j m n r pack.o.cap z
  else pack.boxBill20 d b u r i j m n p row z

structure cf3 (d b u N m₀ p : ℕ) (row : ai8) : Prop where
  ok : ai8.anJ b u row
  dcl : ajA b u m₀ p 0
  grant' : ajA b u m₀ (p+1) 0
  fields : if d=3 then
      720*m₀+ai5.ajO b u≤720*N ∧
      row.aaN=2 ∧ row.q=u ∧ row.s=2*max b 8-4 ∧ row.t=2*max u 6-9
    else m₀=N ∧ row.q=(if d=0 then min u 6 else u) ∧ row.mult=(if d=0 then 1 else 2) ∧
      row.aaN=(if d=2 then 2 else 1) ∧
      (if d=2 then 2*(b-1) else b-1)≤row.s ∧ (if d=2 then 2*(u-3)+1 else u-3+1)≤row.t

theorem buy {m₀ : ℕ} (h : cf3 d b u N m₀ p row) (pack : Bundle)
    (ht : check d b u r i j m n p row z pack=true) : aj0 d b u N r i j m n z := by
  intro L h₀ x s U hf hh hl hr hm hn hd hg gc hgc
  apply Or.inl
  by_cases hq : d=0
  · subst d
    rw [check,if_pos rfl,dF0,Bool.and_eq_true] at ht
    have hv := cff.cfu ht.2 hf hh hl hr hm hn hd hg
    obtain ⟨ok,h₁,h₂,he⟩ := h
    simp only [show ¬0=3 by decide,show ¬0=2 by decide,ite_false] at he
    obtain ⟨rfl,-,-,hz,hs,ht'⟩ := he
    rw [c6W,if_pos rfl]
    exact ⟨p,row,⟨ok,h₁,h₂,hz,hs,ht'⟩,⟨_,_,_,_,_,_,_,_,ht.1,hv⟩⟩
  rw [c6W,if_neg hq]
  rw [check,if_neg hq,boxBill20_eq] at ht
  obtain ⟨ok,h₁,h₂,he⟩ := h
  rw [Bundle.check,Bool.and_eq_true] at ht
  have hv := cff.cfu ht.2 hf hh hl hr hm hn hd hg
  by_cases hq : d=3
  · simp only [hq,ite_true] at he ht ⊢
    exact ⟨m₀,p,row,he.1,ok,h₁,h₂,⟨_,_,_,_,_,_,_,_,ht.1,hv⟩,he.2⟩
  simp only [hq,ite_false] at he ht ⊢
  obtain ⟨rfl,he⟩ := he
  exact ⟨p,row,ok,h₁,h₂,⟨_,_,_,_,_,_,_,_,ht.1,hv⟩,he⟩


theorem cf9 {m₀ : ℕ} (h : cf3 d b u N m₀ p row) :
    bQN.dcG true d b u N m₀ p row :=
  ⟨h.ok,h.dcl,h.grant',h.fields⟩

theorem bRr
    (hf : ∀ gc, gc≤u → bQN.bQM true d b u gc N r i j m n z) :
    aj0 d b u N r i j m n z := by
  intro L h x s U hh hf' hl hr hm hn hd hg gc hgc
  exact Or.inr (hf gc hgc L h x s U hh hf' hl hr hm hn hd hg)

theorem aj0.bHP (h₁ : aj0 d b u N r i k m n z) (h₂ : aj0 d b u N r (k+1) j m n z) :
    aj0 d b u N r i j m n z := by
  intro L h x s U hf hh hl hr hm hn hd hg
  by_cases h₀ : L≤k
  · exact h₁ L h x s U hf hh hl h₀ hm hn hd hg
  exact h₂ L h x s U hf hh (by omega) hr hm hn hd hg

theorem aj0.b4F (h₁ : aj0 d b u N r i j m k z) (h₂ : aj0 d b u N r i j (k+1) n z) :
    aj0 d b u N r i j m n z := by
  intro L h x s U hf hh hl hr hm hn hd hg
  by_cases h₀ : x≤k
  · exact h₁ L h x s U hf hh hl hr hm h₀ hd hg
  exact h₂ L h x s U hf hh hl hr (by omega) hn hd hg

def cfs {k : Type} [Field k] (ρ : K →+* k) (fam : Family) (d b u W L h s : ℕ) : Prop :=
  ∃ (r n : ℕ) (χ : I → ℕ), (∀ i, χ i ≤ r) ∧ bF7 ρ fam χ n ∧
    c6U d b u W L h n s (∑ i, χ i) r

def Low (d b u W i j : ℕ) : Prop :=
  ∀ (k E : Type) [Field k] [Field E] [Algebra (Polynomial k) E]
    [IsFractionRing (Polynomial k) E] [Infinite E] [CharP k 2130706433] [CharP E 2130706433]
    (ρ : K →+* k) (fam : Family) (F H : ahI k) (h : ℕ) (μ : I → ℕ),
    Atom F H → ajh fam 132167 → H.totalDegree=b → Raw.index H=u →
    (if d=0 then (MvPolynomial.map (σ:=Fin 4) (algebraMap (Polynomial k) E) H).degreeOf 3 ≤ 1 else (MvPolynomial.map (σ:=Fin 4) (algebraMap (Polynomial k) E) H).degreeOf 3 = 2) →
    (∀ i, ajj (aSW ρ i) (word ρ fam i) H (μ i)) →
    891 ≤ h → h ≤ 1096 → i ≤ altitude (131071+h) H → altitude (131071+h) H ≤ j →
    cfs ρ fam d b u W (altitude (131071+h) H) h (∑ i, μ i)



theorem Low.glue (hl : Low d b u W i L) (hr : Low d b u W (L+1) j) : Low d b u W i j := by
  intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hu hdeg hm hs ht hi hj
  by_cases he : altitude (131071+h) H ≤ L
  · exact hl k E ρ fam F H h μ ha fit hb hu hdeg hm hs ht hi he
  exact hr k E ρ fam F H h μ ha fit hb hu hdeg hm hs ht (by omega) hj

theorem cfv (p : aj0 d b u W 0 i j 0 0 ⟨1,0,0,262144*(b+u),0,0⟩) :
    Low d b u W i j := by
  intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hu hdeg hm hs ht hi hj
  have hsum : ∑ r, μ r ≤ 262144*(b+u) := by
    calc
      _ ≤ ∑ _r : I, (b+u) := sum_le_sum fun r _ =>
        (aHV ha (hm r).divides).trans (by omega)
      _ = _ := by rw [sum_const,card_univ,IRSProfile.card_index,smul_eq_mul]
  refine ⟨0,0,fun _ => 0,fun _ => le_rfl,cfy ρ fam,?_⟩
  apply p _ _ _ _ _ hs ht hi hj le_rfl le_rfl
  · rw [←hb]
    exact aFu _ ha.prime.ne_zero
  simp [Rule.aMy,hsum]

structure c6T (b u W i j : ℕ) : Prop where
  linear : Low 0 b u W i j
  guard : 6≤u → Low 2 b u W i j
  c7a : 6≤u → Low 3 b u W i j

theorem bIM (hb : 8≤b) (hb' : b≤39) (hu : u≤8)
    (cost : cdn.c6V b u (1000000000000*q) j)
    (low : c6T b u (1000000000000*q) (131962*b) j) :
    bGc b u q := by
  intro k E _ _ _ _ _ _ _ _ ρ fam F H T ha ht g hH fit bGl he he'
  subst b u
  by_contra! hn
  obtain ⟨_,_,_,_,_,ch,h₁,h₂⟩ := bGl
  obtain ⟨D,S,τ⟩ := bGt ρ ch h₁ h₂
  have hsub : T ⊆ akt fam (ajD E ρ fam) H :=
    fun z hz => mem_filter.mpr ⟨ht.inside hz, ht.afN z hz⟩
  have hr : Raw.Rich fam (ajD E ρ fam) F H (1000000000000*q) :=
    ⟨ha,⟨⟨ht.toTypeCap,filter_subset ..,ht.nonempty.mono hsub,
      fun _ hz => (mem_filter.mp hz).2⟩,ht.active,ht.small⟩,hn.trans_le (card_le_card hsub)⟩
  obtain ⟨s,hs⟩ := cost.high
  have hj : altitude (131071+D.natDegree) H ≤ j :=
    (aFx (by have := τ.anE;omega : 131071+D.natDegree ≤ 132167) H).trans
    (Nat.le_of_lt_succ (bF4.upper ha ht g hH fit hn cost.aTs hs))
  have hi := (Nat.mul_le_mul_right H.totalDegree
    (show 131962≤131071+D.natDegree by have := τ.floor;omega)).trans
    (aFu _ ha.prime.ne_zero)
  choose μ hm using fun i => aIG ha (aSW ρ i) (word ρ fam i)
  have useLow {d : ℕ}
      (hh : Low d H.totalDegree (Raw.index H) (1000000000000*q) (131962*H.totalDegree) j)
      (hdeg : (if d=0 then (MvPolynomial.map (σ:=Fin 4) (algebraMap (Polynomial k) E) H).degreeOf 3 ≤ 1 else (MvPolynomial.map (σ:=Fin 4) (algebraMap (Polynomial k) E) H).degreeOf 3 = 2)) :=
    hh k E ρ fam F H D.natDegree μ ha fit rfl rfl hdeg hm τ.floor τ.anE hi hj
  obtain ⟨Φ,hΦ,hEΦ,φ,hφ,hf⟩ := aap.field (E:=E) hr.full.prime
  obtain ⟨δ₀,hd⟩ := afb hφ hf g.d
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  let P := MvPolynomial.map (algebraMap (Polynomial k) E) H
  have hw : width P ≤ Raw.index H := (ahg _).trans hr.full.index.le
  have hdeg : 3*P.degreeOf 3 ≤ Raw.index H := by
    rw [mul_comm]
    rw [← Nat.le_div_iff_mul_le (by decide : 0<3)]
    refine degreeOf_le_iff.mpr fun x hx => ?_
    have hc : abo Fin.val (Raw.index H) P := Finset.sup_le_iff.mp hr.full.index.le
    have h₀ : adI.ord x ≤ Raw.index H := hc x hx
    rw [adI.ad8] at h₀
    omega
  by_cases h₀ : P.degreeOf 3≤1

  · have h₃ : 3 ∈ P.vars := hr.full.active
    have hh : P.degreeOf 3 = 1 := le_antisymm h₀ (Nat.one_le_iff_ne_zero.mpr
      (mem_vars_iff_degreeOf_ne_zero.mp h₃))
    obtain ⟨r,n,χ,hχ,hmk,hs⟩ := useLow low.linear h₀
    rcases hs _ (c6Y.c6Z H) with hs|hs
    · rw [c6W,if_pos rfl] at hs
      obtain ⟨p,row,hgrant,hburn⟩ := hs
      exact c6y.c6Q τ hr g hφ hf hd hh hm hχ hmk hgrant hburn cost.bound hj
    exact bQN.c7b τ hr g hφ hf hd hh hm hχ hmk
      (by simpa [bQN.c6X] using hs) cost.bound hj
  have h₂ : P.degreeOf 3=2 := by omega
  obtain ⟨hG,hno⟩ := aaa.aap.bnF.cfx hr.full h₂
  rcases cfq.dcI hr.full g hφ hf hd h₂ hb' with hrun|hguard
  · obtain ⟨r,n,χ,hχ,hmk,hs⟩ := useLow (low.c7a (by omega)) h₂
    rcases hs _ (c6Y.c6Z H) with hs|hs
    · exact dcJ τ hr g hφ hf hd h₂ hb hb' (by omega) hG hno hrun
        hm hχ hmk hs cost.bound hj
    exact bQN.c7e (six:=true) τ hr g hφ hf hd h₂ hb hb' (by omega) hG hno hrun
      hm hχ hmk (by simpa [bQN.c6X] using hs) cost.bound hj
  obtain ⟨r,n,χ,hχ,hmk,hs⟩ := useLow (low.guard (by omega)) h₂
  rcases hs _ (c6Y.c6Z H) with hs|hs
  · exact c7c (d:=2) τ hr g hφ hf hd (by change P.degreeOf 3 ≤ 5;omega) hw
      (.inr ⟨by decide,hguard⟩) hm hχ hmk hs cost.bound hj
  exact bQN.c7f (d:=2) (mult:=2) τ hr g hφ hf hd (by change P.degreeOf 3 ≤ 5;omega) hw
    (.inr ⟨by decide,hguard⟩) hm hχ hmk (by simpa [bQN.c6X] using hs) cost.bound hj

end cdq
end aaa.adI
end
end
section
/-! Common-label slant estimate with the three-axis degree cut.
The ledger proof follows EightWindow18, MoveInterpolate18, MoveApply18,
and MovePlan18. The slant bound is from SlideMotion19 / SlideSelect19. -/
noncomputable section
namespace aaa.aap.dcy
open adI aab
variable {b u g p i j:ℕ} {row:ai8}
def test (o:aiH) (row:ai8) (b u a w l e p:ℕ):Bool:=
 decide (0<e∧12*b*a<2130706433∧l<4000000) &&
 ai9.test o (cfA.cfE row b u a w l e p)
  (fun k=>(l-k)*bFZ.dcD b u a w (k+1))
  (ai6.initial a w b u l) l (ai5.last 6 row.q u w)
end aaa.aap.dcy
end
set_option backward.isDefEq.respectTransparency false
namespace aaa.aap.bF8
open Finset Module Biv adI aae Plane abm aaf Gauge MvPolynomial abk.Geometry abk.agR
open aab Raw ai7 dcy
open scoped Classical
local notation "Coord" => Fin 4
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ} {P₀:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E} {δ₀:Derivation ℤ Φ Φ}
 {a b u w n i p l j m e c d:ℕ} {f h:Polynomial Φ} {V:Submodule E (Polynomial Φ)}
 {o:aiH} {row:ai8}
variable {q trim:ℕ}
variable {k:Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
 [CharP k 2130706433] [Infinite E] [CharP Φ 2130706433]
 {R H:ahI k} {D:Polynomial k} {ι:Type} [Fintype ι] {pin msg:ι→k} {μ:ι→ℕ}
 {π:ahJ k →ₗ[k] ahJ k} {δ:ℕ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
variable {χ:ι→ℕ} {r t:ℕ} {fee:a4v}
theorem dcF {x:Fin 4→E} (hh:Raw.Atom R H) (hD:0<D.natDegree)
  (S:ajz k) (abw:w≤a) (hsmall:w-Raw.index H≤a-H.totalDegree)
  (hf:∀i,ajj (pin i) (msg i) H (μ i)) (hc:Fintype.card ι=262144)
  (hχ:∀i,χ i≤r) (hφ:principal φ (toE H)) (hr:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 (toE H))≠0) (hd:aeO φ (toE H) d₀ δ₀)
  (hv:(toE H).totalDegree<2130706433)
  (hg:(toE H).degreeOf 3=2) (hx:eval x (toE H)=0) (hse:eval x (pderiv 3 (toE H))≠0)
  (hb:8≤H.totalDegree) (hb':H.totalDegree≤39) (hu:0<Raw.index H)
  (hQ:width (toE H)≤row.q) (hcheck:test o row H.totalDegree (Raw.index H) a w l e p=true)
  (hM:aji H.totalDegree (Raw.index H) a w l m e r t (altitude (131071+D.natDegree) H)
   D.natDegree n o.cap (∑i,μ i) (∑i,χ i) fee):
  ∃i y,cfA.cfE row H.totalDegree (Raw.index H) a w l e p i y=true ∧
   ∃h∈ajy φ pin msg (fun i=>m-e*(μ i+t*χ i)) H D (S.swap l) l a w (131071+D.natDegree)
   (ajr (131071+D.natDegree) (altitude (131071+D.natDegree) H+t*n) m e+D.natDegree*a) y,
   h∈afq φ l a w (w+1)∧h≠0∧agQ E δ₀ h i:=by
 have h₁:=cfD hh hD S hf hc hχ hφ hM
 have hne:(toE H)≠0:=ajp hh.prime.ne_zero
 have h₂:(toE H).totalDegree≤a:=(ajn _).le.trans hM.aay.1
 have h₃:idx (toE H)≤w:=(ajo _).le.trans hM.aay.2.1
 have h₄:w-idx (toE H)≤a-(toE H).totalDegree:=by rw[ajn,ajo];exact hsmall
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at hcheck
 obtain⟨⟨he,hc',hl⟩,hcheck⟩:=hcheck
 have hsm:12*(toE H).totalDegree*a<2130706433:=by rwa[ajn]
 have htest:cfA.cfE row H.totalDegree (Raw.index H) a w l e p
   (ai5.last 6 row.q (Raw.index H) w) o.z=true:=by
  have htest:=hcheck
  simp only[ai9.test,Bool.and_eq_true] at htest
  exact htest.1.1
 have hpos:0<ai5.last 6 row.q (Raw.index H) w:=by
  exact cfA.aju htest
 refine bnF.trimmed (P:=fun i h=>agQ E δ₀ h i)
  ?_ hcheck ?_ ?_ h₁
 · rw[afq,ahO,agP.aiM hφ hne h₂ h₃ abw h₄,ajn,ajo]
   exact le_rfl
 · intro i y hnode S hs hbad
   have hi:0< i:=by
    exact cfA.aju hnode
   have hh':=bFZ.degreeBound hφ hr hn hd hg hx hse
    (by rwa[ajn]) (by rwa[ajn]) (by rwa[ajo])
    abw h₂ h₃ hi hl hsm hs hbad
   rwa[ajn,ajo] at hh'
 intro h h₀ hz
 by_contra hbad
 have hfit:=ai5.ajh.short (φ:=φ) (δ₀:=δ₀) hg hQ (le_rfl:agP.width (toE H)≤_)
 have hh:=ai5.ajq hφ hr hn hd hv hfit hpos hsm hl h₀ hz hbad
 rw[ajo] at hh
 exact ai5.ajb hφ hr hn hQ h₀ hz hh
end aaa.aap.bF8
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module abk.Geometry abk.agR
open aeP Raw aae adI aab aaq
open ProximityPrize.Benchmark abk.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {fam:Family} {ρ:K →+* k} {z:K}
 {R H:ahI k} {D:Polynomial k} {S:ajz k} {δ γ:ℕ}
 {μ:I→ℕ} {J:Finset I} {P:Polynomial k}
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
 [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
 [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => ajD E ρ fam
open ai8
variable {I₀:Finset K} {row:ai8} {ajE:ℕ} {o:aiH}
namespace bF8
open dcy
open aaf
variable {δ₀:Derivation ℤ Φ Φ}
theorem dcE {χ:I→ℕ} {fee:a4v}
  (τ:bF6 ρ fam D S)
  (hA:Atom R H) (h:Full fam jets (toE H) H.totalDegree (Raw.index H) I₀)
  (g:bGa k fam jets) (hR:aeU k (toE H))
  (hφ:principal φ (toE H)) (hf:Fractions φ.toRingHom)
  (hs:I₀⊆akt fam jets H)
  (he:∀z∈I₀,eval (jets z) (pderiv 3 (toE H))≠0)
  (ht₀:1<I₀.card)
  (ht:2379734000000*(2*(Raw.index H-3)+1)^2*H.totalDegree<I₀.card)
  (hd:aeO φ (toE H) g.d δ₀)
  (hrun:bGe (toE H) g.d jets I₀ row.s row.t)
  (hdg:(toE H).degreeOf 3=2) (hhz:row.aaN=2)
  (hbl:8≤H.totalDegree) (hbh:H.totalDegree≤39) (hu:0<Raw.index H)
  (hQ:width (toE H)≤row.q)
  (ok:ai8.anJ H.totalDegree (Raw.index H) row)
  (ad3:1000000*((p:ℚ)+4)<I₀.card)
  (hp:test o row H.totalDegree (Raw.index H) a w l e p=true)
  (hμ:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i)) (hχ:∀i,χ i≤r)
  (hη:bF2.bF5 ρ fam I₀ χ n)
  (hf₀:aji H.totalDegree (Raw.index H) a w l m e r t (altitude (131071+D.natDegree) H)
   D.natDegree n o.cap (∑i,μ i) (∑i,χ i) fee):False:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 obtain⟨_,_,abw,hsmall,_⟩:=hf₀.aay
 have hsep:φ (pderiv 3 (toE H))≠0:=fun h₀=>
  afh h.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h₀))
 have hb:(toE H).totalDegree<2130706433:=
  h.degree.le.trans_lt (h.small.trans_lt (by decide))
 obtain⟨z,hz⟩:=h.nonempty
 obtain⟨j,y,hnode,P,hP,hr,hne,hg⟩:=dcF hA τ.positive S abw hsmall
  hμ IRSProfile.card_index hχ hφ hf hsep hd hb hdg (h.afN _ hz) (he _ hz) hbl hbh hu hQ hp hf₀
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at hp
 refine ai6.cfF (ρ:=ρ) h g hrun ok hφ hf he ht₀ ht hR hd ad3 hr hne hg hp.1.1 hp.1.2.2 hnode τ.anE ?_
 intro z hz
 have heq:(toE H).degreeOf 3=H.degreeOf 3:=by
  rw[degreeOf,degreeOf,degrees_map_of_injective _ (IsFractionRing.injective ..)]
 rw[heq] at hdg
 exact bGx τ (.inr ⟨hhz,by omega⟩) hμ hη hφ hf₀.allowed rfl le_rfl hP hz (hs hz) (he _ hz)
end bF8
end aaa.aap
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module abk.Geometry abk.agR
open aeP Raw aae adI aab aaq
open ProximityPrize.Benchmark abk.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {fam:Family} {ρ:K →+* k} {z:K}
 {R H:ahI k} {D:Polynomial k} {S:ajz k} {δ γ:ℕ}
 {μ:I→ℕ} {J:Finset I} {P:Polynomial k}
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
 [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
 [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => ajD E ρ fam
open ai8
variable {I₀:Finset K} {row:ai8} {ajE:ℕ} {o:aiH}
namespace bF8
open dcy
open aaf
variable {δ₀:Derivation ℤ Φ Φ}
def dcC (b u L h n s U r p:ℕ) (row:ai8):Prop:=
 ∃(a w l m e t:ℕ) (o:aiH) (fee:a4v),
  dcy.test o row b u a w l e p=true ∧
  aji b u a w l m e r t L h n o.cap s U fee
def dcz (b u N L h n s U r:ℕ):Prop:=
 ∃(m₀ p:ℕ) (row:ai8),720*m₀+ai5.ajO b u≤720*N ∧
  ai8.anJ b u row∧ajA b u m₀ p 0∧ajA b u m₀ (p+1) 0 ∧
  dcC b u L h n s U r p row∧row.aaN=2∧row.q=u ∧
  row.s=2*max b 8-4∧row.t=2*max u 7-10
variable {G:MvPolynomial Coord E} {χ:I→ℕ} {N:ℕ}
local notation "screen" => ajR (toE H) G jets (akt fam jets H)
theorem dcA
  (τ:bF6 ρ fam D S)
  (hh:Raw.Rich fam jets R H N) (g:bGa k fam jets)
  (hφ:principal φ (toE H)) (hf:Fractions φ.toRingHom)
  (hd:aeO φ (toE H) g.d δ₀)
  (hdg:(toE H).degreeOf 3=2)
  (hbl:8≤H.totalDegree) (hbh:H.totalDegree≤39) (hu:0<Raw.index H)
  (hG:G∈flat.frame E (H.totalDegree-2) (Raw.index H-6)) (hno:¬ (toE H)∣G)
  (hrun:bGe (toE H) g.d jets screen (2*max H.totalDegree 8-4) (2*max (Raw.index H) 7-10))
  (hμ:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))
  (hχ:∀i,χ i≤r) (hmark:bF7 ρ fam χ n)
  (hplans:dcz H.totalDegree (Raw.index H) N (altitude (131071+D.natDegree) H)
   D.natDegree n (∑i,μ i) (∑i,χ i) r)
  (hj:j≤1100000000)
  (hh₁:altitude (131071+D.natDegree) H≤j):False:=by
 obtain⟨m₀,p,row,ad3,hok,hc,hc',⟨a,w,l,m,e,t,o,fee,hcheck,hfund⟩,hz,hq,hs',ht'⟩:=hplans
 have hQ:width (toE H)≤row.q:=hq.symm ▸ (ahg _).trans hh.full.index.le
 rw[←hs',←ht'] at hrun
 have hv:=ai5.regular hc' hh.full g.toMidSetup hh.aaS ad3 hG hno
 have hs:screen⊆akt fam jets H:=(filter_subset _ _).trans (filter_subset _ _)
 obtain⟨T,hT,hcard,hmark'⟩:=hmark _ (hs.trans hh.full.inside) _ hv
 have hv':0+1000000*(p+4)<T.card:=
  (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (show p+4<p+1+4 by omega) (by decide:0<1000000)) 0).trans_le hcard
 have ht:=hc.aaS.trans_lt hv'
 have h':=hh.full.restrict (hT.trans hs) (card_pos.mp (lt_trans (by decide) ht))
 have hR:aeU k (toE H):=
  (aze (E:=E) (aFw.mp hh₁)).short hj ((ajn H).le.trans hh.full.small)
 have he:∀z∈T,eval (jets z) (pderiv 3 (toE H))≠0:=
  fun _ hz=>(mem_filter.mp (mem_filter.mp (hT hz)).1).2
 have hrun':bGe (toE H) g.d jets T row.s row.t:=by
  obtain⟨M,hreg,ht⟩:=hrun
  exact⟨M,fun z hz=>hreg z (hT hz),ht⟩
 rw[zero_add] at hv'
 exact dcE τ hh.toAtom h' g hR hφ hf (hT.trans hs) he ((by decide:1<10000000000000000).trans ht)
  (hc.smooth.trans_lt (by rwa[zero_add])) hd hrun' hdg hz hbl hbh hu hQ hok (by exact_mod_cast hv')
  hcheck hμ hχ hmark' hfund
end bF8
end aaa.aap
end
end
section
/-! Common slant estimates in the quadratic cases. The linear branch is
BoxFlex19, and the final reduction follows BoxFlight19. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 7500000
set_option maxRecDepth 34000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset abk.Geometry abk.agR aae abk.Protocol
open abk.a5m abk.a5m.Orbit Raw aeP aaq
open ProximityPrize.Benchmark bF1 bF4 bFY abk.asb
open aap aap.bF8 aab Plane aaf
open scoped Classical Pointwise


namespace cdp
variable {a b d e h i j k l m n p q r s u v w x y N U L W : ℕ} {z : Rule} {row : ai8}

def c6W (d b u N L h n s U r : ℕ) : Prop :=
  if d=0 then ∃ (p : ℕ) (row : ai8), c6y.c6z b u N p row ∧ c6y.c6x b u L h n s U r p row
  else if d=3 then dcz b u N L h n s U r else
    aap.cfA.a5l d (if d=0 then 1 else 2) (if d=0 then min u 6 else u) b u N L h n s U r

def c6U (d b u N L h n s U r : ℕ) : Prop :=
  ∀ gc, gc≤u → c6W d b u N L h n s U r ∨
    bQN.c6X false d b u gc N L h n s U r

def aj0 (d b u N r i j m n : ℕ) (z : Rule) : Prop :=
  Range b i j m n z (fun L h x s U => c6U d b u N L h x s U r)

def check (d b u r i j m n p : ℕ) (row : ai8) (z : Rule) (pack : Bundle) : Bool :=
  if d=0 then
    c6y.test pack.o row b u pack.v.a pack.v.w pack.v.l pack.v.e p &&
      pack.v.dFZ b u i j m n r pack.o.cap z
  else
    (if d=3 then dcy.test pack.o row b u pack.v.a pack.v.w pack.v.l pack.v.e p
      else pack.o.dcB row b u pack.v.a pack.v.w pack.v.l pack.v.e p 0) &&
    pack.v.dFZ b u i j m n r pack.o.cap z

theorem buy {m₀ : ℕ} (h : Info d b u N m₀ p row) (pack : Bundle)
    (ht : check d b u r i j m n p row z pack=true) : aj0 d b u N r i j m n z := by
  intro L h₀ x s U hf hh hl hr hm hn hd hg gc hgc
  apply Or.inl
  by_cases hq : d=0
  · subst d
    rw [check,if_pos rfl,dF0,Bool.and_eq_true] at ht
    have hv := cff.cfu ht.2 hf hh hl hr hm hn hd hg
    obtain ⟨ok,h₁,h₂,he⟩ := h
    simp only [show ¬0=3 by decide,show ¬0=2 by decide,ite_false] at he
    obtain ⟨rfl,-,-,hz,hs,ht'⟩ := he
    rw [c6W,if_pos rfl]
    exact ⟨p,row,⟨ok,h₁,h₂,hz,hs,ht'⟩,⟨_,_,_,_,_,_,_,_,ht.1,hv⟩⟩
  rw [c6W,if_neg hq]
  rw [check,if_neg hq,dF0] at ht
  obtain ⟨ok,h₁,h₂,he⟩ := h
  rw [Bool.and_eq_true] at ht
  have hv := cff.cfu ht.2 hf hh hl hr hm hn hd hg
  by_cases heq : d=3
  · simp only [heq,ite_true] at he ht ⊢
    exact ⟨m₀,p,row,he.1,ok,h₁,h₂,⟨_,_,_,_,_,_,_,_,ht.1,hv⟩,he.2⟩
  simp only [heq,ite_false] at he ht ⊢
  obtain ⟨rfl,he⟩ := he
  exact ⟨p,row,ok,h₁,h₂,⟨_,_,_,_,_,_,_,_,ht.1,Or.inl hv⟩,he⟩

theorem bRr
    (hf : ∀ gc, gc≤u → bQN.bQM false d b u gc N r i j m n z) :
    aj0 d b u N r i j m n z := by
  intro L h x s U hh hf' hl hr hm hn hd hg gc hgc
  exact Or.inr (hf gc hgc L h x s U hh hf' hl hr hm hn hd hg)

theorem aj0.bHP (h₁ : aj0 d b u N r i k m n z) (h₂ : aj0 d b u N r (k+1) j m n z) :
    aj0 d b u N r i j m n z := by
  intro L h x s U hf hh hl hr hm hn hd hg
  by_cases h₀ : L≤k
  · exact h₁ L h x s U hf hh hl h₀ hm hn hd hg
  exact h₂ L h x s U hf hh (by omega) hr hm hn hd hg

theorem aj0.b4F (h₁ : aj0 d b u N r i j m k z) (h₂ : aj0 d b u N r i j (k+1) n z) :
    aj0 d b u N r i j m n z := by
  intro L h x s U hf hh hl hr hm hn hd hg
  by_cases h₀ : x≤k
  · exact h₁ L h x s U hf hh hl hr hm h₀ hd hg
  exact h₂ L h x s U hf hh hl hr (by omega) hn hd hg

def cfs {k : Type} [Field k] (ρ : K →+* k) (fam : Family) (d b u W L h s : ℕ) : Prop :=
  ∃ (r n : ℕ) (χ : I → ℕ), (∀ i, χ i ≤ r) ∧ bF7 ρ fam χ n ∧
    c6U d b u W L h n s (∑ i, χ i) r

def Low (d b u W i j : ℕ) : Prop :=
  ∀ (k E : Type) [Field k] [Field E] [Algebra (Polynomial k) E]
    [IsFractionRing (Polynomial k) E] [Infinite E] [CharP k 2130706433] [CharP E 2130706433]
    (ρ : K →+* k) (fam : Family) (F H : ahI k) (h : ℕ) (μ : I → ℕ),
    Atom F H → ajh fam 132167 → H.totalDegree=b → Raw.index H=u →
    (∀ i, ajj (aSW ρ i) (word ρ fam i) H (μ i)) →
    891 ≤ h → h ≤ 1096 → i ≤ altitude (131071+h) H → altitude (131071+h) H ≤ j →
    cfs ρ fam d b u W (altitude (131071+h) H) h (∑ i, μ i)



theorem Low.glue (hl : Low d b u W i L) (hr : Low d b u W (L+1) j) : Low d b u W i j := by
  intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hu hm hs ht hi hj
  by_cases he : altitude (131071+h) H ≤ L
  · exact hl k E ρ fam F H h μ ha fit hb hu hm hs ht hi he
  exact hr k E ρ fam F H h μ ha fit hb hu hm hs ht (by omega) hj

theorem cfv (p : aj0 d b u W 0 i j 0 0 ⟨1,0,0,262144*(b+u),0,0⟩) :
    Low d b u W i j := by
  intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hu hm hs ht hi hj
  have hsum : ∑ r, μ r ≤ 262144*(b+u) := by
    calc
      _ ≤ ∑ _r : I, (b+u) := sum_le_sum fun r _ =>
        (aHV ha (hm r).divides).trans (by omega)
      _ = _ := by rw [sum_const,card_univ,IRSProfile.card_index,smul_eq_mul]
  refine ⟨0,0,fun _ => 0,fun _ => le_rfl,cfy ρ fam,?_⟩
  apply p _ _ _ _ _ hs ht hi hj le_rfl le_rfl
  · rw [←hb]
    exact aFu _ ha.prime.ne_zero
  simp [Rule.aMy,hsum]

structure c6T (b u W i j : ℕ) : Prop where
  linear : Low 0 b u W i j
  guard : 6≤u → Low 2 b u W i j
  c7a : 6≤u → Low 3 b u W i j

theorem bIM (hb : 8≤b) (hb' : b≤39) (hu : u≤8)
    (cost : cdn.c6V b u (1000000000000*q) j)
    (low : c6T b u (1000000000000*q) (131962*b) j) :
    bGc b u q := by
  intro k E _ _ _ _ _ _ _ _ ρ fam F H T ha ht g hH fit bGl he he'
  subst b u
  by_contra! hn
  obtain ⟨_,_,_,_,_,ch,h₁,h₂⟩ := bGl
  obtain ⟨D,S,τ⟩ := bGt ρ ch h₁ h₂
  have hsub : T ⊆ akt fam (ajD E ρ fam) H :=
    fun z hz => mem_filter.mpr ⟨ht.inside hz, ht.afN z hz⟩
  have hr : Raw.Rich fam (ajD E ρ fam) F H (1000000000000*q) :=
    ⟨ha,⟨⟨ht.toTypeCap,filter_subset ..,ht.nonempty.mono hsub,
      fun _ hz => (mem_filter.mp hz).2⟩,ht.active,ht.small⟩,hn.trans_le (card_le_card hsub)⟩
  obtain ⟨s,hs⟩ := cost.high
  have hj : altitude (131071+D.natDegree) H ≤ j :=
    (aFx (by have := τ.anE;omega : 131071+D.natDegree ≤ 132167) H).trans
    (Nat.le_of_lt_succ (bF4.upper ha ht g hH fit hn cost.aTs hs))
  have hi := (Nat.mul_le_mul_right H.totalDegree
    (show 131962≤131071+D.natDegree by have := τ.floor;omega)).trans
    (aFu _ ha.prime.ne_zero)
  choose μ hm using fun i => aIG ha (aSW ρ i) (word ρ fam i)
  have useLow {d : ℕ}
      (hh : Low d H.totalDegree (Raw.index H) (1000000000000*q) (131962*H.totalDegree) j) :=
    hh k E ρ fam F H D.natDegree μ ha fit rfl rfl hm τ.floor τ.anE hi hj
  obtain ⟨Φ,hΦ,hEΦ,φ,hφ,hf⟩ := aap.field (E:=E) hr.full.prime
  obtain ⟨δ₀,hd⟩ := afb hφ hf g.d
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  let P := MvPolynomial.map (algebraMap (Polynomial k) E) H
  have hw : width P ≤ Raw.index H := (ahg _).trans hr.full.index.le
  have hdeg : 3*P.degreeOf 3 ≤ Raw.index H := by
    rw [mul_comm]
    rw [← Nat.le_div_iff_mul_le (by decide : 0<3)]
    refine degreeOf_le_iff.mpr fun x hx => ?_
    have hc : abo Fin.val (Raw.index H) P := Finset.sup_le_iff.mp hr.full.index.le
    have h₀ : adI.ord x ≤ Raw.index H := hc x hx
    rw [adI.ad8] at h₀
    omega
  by_cases h₀ : P.degreeOf 3≤1

  · have h₃ : 3 ∈ P.vars := hr.full.active
    have hh : P.degreeOf 3 = 1 := le_antisymm h₀ (Nat.one_le_iff_ne_zero.mpr
      (mem_vars_iff_degreeOf_ne_zero.mp h₃))
    obtain ⟨r,n,χ,hχ,hmk,hs⟩ := useLow low.linear
    rcases hs _ (c6Y.c6Z H) with hs|hs
    · rw [c6W,if_pos rfl] at hs
      obtain ⟨p,row,hgrant,hburn⟩ := hs
      exact c6y.c6Q τ hr g hφ hf hd hh hm hχ hmk hgrant hburn cost.bound hj
    exact bQN.c7b τ hr g hφ hf hd hh hm hχ hmk
      (by simpa [bQN.c6X] using hs) cost.bound hj
  have h₂ : P.degreeOf 3=2 := by omega
  obtain ⟨hG,hno⟩ := aaa.aap.bnF.cfx hr.full h₂
  rcases cfq.c7d hr.full g hφ hf hd h₂ hb' with hrun|hguard
  · obtain ⟨r,n,χ,hχ,hmk,hs⟩ := useLow (low.c7a (by omega))
    rcases hs _ (c6Y.c6Z H) with hs|hs
    · exact dcA τ hr g hφ hf hd h₂ hb hb' (by omega) hG hno hrun
        hm hχ hmk hs cost.bound hj
    exact bQN.c7e (six:=false) τ hr g hφ hf hd h₂ hb hb' (by omega) hG hno hrun
      hm hχ hmk (by simpa [bQN.c6X] using hs) cost.bound hj
  obtain ⟨r,n,χ,hχ,hmk,hs⟩ := useLow (low.guard (by omega))
  rcases hs _ (c6Y.c6Z H) with hs|hs
  · exact aap.cfA.c6Q (d:=2) (mult:=2) τ hr g hφ hf hd (by change P.degreeOf 3 ≤ 5;omega) hw
      (.inr ⟨by decide,hguard⟩) hm hχ hmk hs cost.bound hj
  exact bQN.c7f (d:=2) (mult:=2) τ hr g hφ hf hd (by change P.degreeOf 3 ≤ 5;omega) hw
    (.inr ⟨by decide,hguard⟩) hm hχ hmk (by simpa [bQN.c6X] using hs) cost.bound hj

end cdp
end aaa.adI
end
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset abk.Geometry abk.agR aae abk.Protocol
open abk.a5m abk.a5m.Orbit Raw aeP aaq
open ProximityPrize.Benchmark bF1 bF4 bFY abk.asb
open aap aap.bF8 aab Plane aaf
open scoped Classical Pointwise
namespace bGP
open ce2.ce0 bF2 cdo
variable{k:Type} [Field k][CharP k 2130706433]{ρ:K →+* k}{fam:Family}{H:ahI k}
 {b u W d i j n a r p o f g w c L h t m s:ℕ}
theorem cfY{P:ce2.ce0.Biv k}
  {a b w c d:ℕ}{ι:Type} [Fintype ι]{pin msg:ι→k}
  (h:¬cfL pin msg d a b w c P):
  ∃Q:ce2.ce0.Biv k,Irreducible Q∧Q.natDegree=1 ∧
   w*height d Q+c<(a+b)*(∑i,agree pin msg Q i)+w*d:=by
 unfold cfL at h
 push Not at h
 obtain⟨Q,_,hp,hd,ht⟩:=h
 refine⟨Q,hp,hd,ht.trans_le (Nat.add_le_add_right ?_ _)⟩
 rw[mul_sum]
 apply sum_le_sum
 intro i _
 rw[add_mul]
 exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (dbR hp.ne_zero _ _).1) _
theorem cfP{ι:Type} [Fintype ι]{P:ce2.ce0.Biv k}
  (hc:Fintype.card ι=262144)(hp:Irreducible P)(hd:P.natDegree=1)
  (pin msg:ι→k):(∑i,agree pin msg P i)≤262144:=by
 refine(sum_le_sum (s:=univ) (fun i _=>cfO hp hd pin msg i)).trans ?_
 rw[sum_const,card_univ,hc,smul_eq_mul,mul_one]
theorem cfZ(H:ahI k)(hh:h≤1096):
  altitude 132178 H+h*H.totalDegree≤altitude (131071+h) H+1107*H.totalDegree:=by
 have hd:altitude 132178 H≤altitude (131071+h) H+(1107-h)*H.totalDegree:=by
  refine aFw.mpr fun x hx=> ?_
  have h₀:=Nat.add_le_add (Raw.af6 (131071+h) H x hx)
   (Nat.mul_le_mul_left (1107-h) (show x.degree≤H.totalDegree from MvPolynomial.le_totalDegree hx))
  rw[add_assoc,←add_mul,show 131071+h+(1107-h)=132178 by omega] at h₀
  exact h₀
 have hc:=Nat.add_le_add_right hd (h*H.totalDegree)
 rw[add_assoc,←add_mul,Nat.sub_add_cancel (show h≤1107 by omega)] at hc
 exact hc
structure af2 where
 dim:ℕ
 a:ℕ
 r:ℕ
 p:ℕ
 o:ℕ
 f:ℕ
 g:ℕ
 w:ℕ
 c:ℕ
namespace af2
variable{v:af2}
structure Valid(b n:ℕ) (v:af2):Prop where
 net:bGQ.Net 132178 v.dim v.a v.r v.p v.o v.f v.g v.w v.c
 fits:b≤v.dim+n
 scale:cdo.norm v.a v.r v.p v.o v.f v.g=10000
 height:v.w*132178≤v.c
def Cap(ρ:K →+* k)(fam:Family)(P:ce2.ce0.Biv k)(v:af2):Prop:=
 cfL (aSW ρ) (word ρ fam) 132178 0 10000 v.w v.c P
def base(b u n:ℕ)(v:af2):=bar b u n v.a v.r v.p v.o v.f v.g v.w v.c
def rule(b u n c w:ℕ)(v:af2):Rule:=
 ⟨10000,(v.base b u n).h,(v.base b u n).f,(v.base b u n).g,c,w⟩
def bGG(b u n L h s:ℕ)(v:af2):Prop:=
 10000*s+((v.base b u n).h+(v.base b u n).f*(h*b)) ≤
  (v.base b u n).g+(v.base b u n).f*(L+1107*b)
theorem c6l(hv:v.Valid b n):(v.base b u n).c=10000:=by
 unfold base bar
 split
 · exact hv.scale
 split
 · exact hv.scale
 split<;>exact hv.scale
theorem cfQ{ν:Shape}{μ:I→ℕ}(ad3:cfK ρ fam H μ u ν)
  (hh:h≤1096)(hv:v.Valid H.totalDegree ν.degree)
  (hc:v.Cap ρ fam (fiber H ν)):
  v.bGG H.totalDegree u ν.degree (altitude (131071+h) H) h (∑i,μ i):=by
 have hline:bGQ.Line (aSW ρ) (word ρ fam) 132178 v.a v.r v.p v.o v.f v.g v.w v.c
   (fiber H ν):=by
  unfold bGQ.Line
  change cfL _ _ _ 0 (cdo.norm _ _ _ _ _ _) _ _ _
  rw[hv.scale]
  exact hc
 have hu:(v.base H.totalDegree u ν.degree).cfM (altitude 132178 H) (∑i,μ i):=
  ad3 hv.net hv.fits hline hv.height
 unfold cfI.cfM at hu
 rw[c6l hv] at hu
 have hd:=Nat.mul_le_mul_left (v.base H.totalDegree u ν.degree).f (cfZ H hh)
 rw[Nat.mul_add,Nat.mul_add] at hd
 unfold bGG
 rw[Nat.mul_add _ (altitude _ _)]
 omega
end af2
variable{v v':af2}
def cfJ(ρ:K →+* k)(fam:Family)(P:ce2.ce0.Biv k)
  (b u n L h s:ℕ):Prop:=
 ∀v:af2,v.Valid b n→v.Cap ρ fam P→v.bGG b u n L h s
def bGY(d b u W i j n:ℕ)(v:af2):Prop:=
 ∀(k:Type) [Field k] [CharP k 2130706433] (ρ:K →+* k) (fam:Family)
  (P:ce2.ce0.Biv k)(L h s:ℕ),ajh fam 132167 →
  891≤h→h≤1096→i≤L→ L≤j→(131071+h)*b≤L →
  cfJ ρ fam P b u n L h s→v.Cap ρ fam P→cfs ρ fam d b u W L h s
theorem bGZ(hv:v.Valid b n)
  (hw:aj0 d b u W 0 i j 0 0 (v.rule b u n 0 0)):
  bGY d b u W i j n v:=by
 intro k _ _ ρ fam P L h s fit hf hh hi hj hd hq hc
 exact⟨0,0,fun _=>0,fun _=>le_rfl,cfy ρ fam,
  hw _ _ _ _ _ hf hh hi hj le_rfl le_rfl hd ⟨hq v hv hc,by simp[af2.rule]⟩⟩
theorem bGY.step(hprev:bGY d b u W i j n v)
  (hb:10000*262144+v.w*132178≤v.c+v.w*(m+1))
  (hv:v'.Valid b n)
  (hw:aj0 d b u W 1 i j 132178 m (v'.rule b u n v.c v.w)):
  bGY d b u W i j n v':=by
 intro k _ _ ρ fam P L h s fit hf hh hi hj hd hq hc
 by_cases hcap:v.Cap ρ fam P
 · exact hprev k ρ fam P L h s fit hf hh hi hj hd hq hcap
 obtain⟨Q,hQ,hg,hr⟩:=cfY hcap
 rw[Nat.zero_add] at hr
 have ho:132178≤height 132178 Q:=by
  simpa only[hg,mul_one] using cfV hQ.ne_zero 132178
 have hu:=cfP IRSProfile.card_index hQ hg (aSW ρ) (word ρ fam)
 have hn:height 132178 Q≤m:=by
  by_contra! h
  have hy:=Nat.mul_le_mul_left v.w (show m+1≤height 132178 Q from h)
  omega
 exact⟨1,_,_,cfO hQ hg _ _,cfX hQ hg (fun z hz=>(fit z hz).trans (by decide:132167≤132178)) ρ,
  hw _ _ _ _ _ hf hh hi hj ho hn hd ⟨hq v' hv hc,(Nat.add_comm ..).le.trans hr.le⟩⟩
def bGX(d b u W i j n:ℕ):Prop:=
 ∀(k:Type) [Field k] [CharP k 2130706433] (ρ:K →+* k) (fam:Family)
  (P:ce2.ce0.Biv k)(L h s:ℕ),ajh fam 132167 →
  891≤h→h≤1096→i≤L→ L≤j→(131071+h)*b≤L →
  cfJ ρ fam P b u n L h s→cfs ρ fam d b u W L h s
theorem bGY.done(hprev:bGY d b u W i j n v)
  (hw:10000≤v.w)(hc:10000*(262144-178276+132178)≤v.c):
  bGX d b u W i j n:=by
 intro k _ _ ρ fam P L h s fit hf hh hi hj hd hq
 exact hprev k ρ fam P L h s fit hf hh hi hj hd hq
  ((bFY.ce4 ρ fit).ce5 (aTl ρ) IRSProfile.card_index (by rwa[zero_add]) (by rwa[zero_add]) P)
theorem bGX.join(h₁:bGX d b u W i t n)(h₂:bGX d b u W (t+1) j n):bGX d b u W i j n:=by
 intro k _ _ ρ fam P L h s fit hf hh hi hj hd hq
 by_cases h:L≤t
 · exact h₁ k ρ fam P L _ s fit hf hh hi h hd hq
 exact h₂ k ρ fam P L _ s fit hf hh (by omega) hj hd hq
theorem pack(hlo:5≤u)(hhi:u≤7)
  (hp:∀n,(u+2)/3≤n→n≤u→ bGX d b u W i j n):Low d b u W i j:=by
 intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hu hm hs ht hi hj
 obtain⟨ν,_,_,_,hn,hn',_,hh⟩:=basis (E:=E) ha.prime.ne_zero hu hlo hhi hm
 subst b
 exact hp ν.degree hn hn' k ρ fam (fiber H ν) _ _ _ fit hs ht hi hj
  (aFu _ ha.prime.ne_zero) (fun _ hv hc=>af2.cfQ hh ht hv hc)
end bGP
end aaa.adI
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset abk.Geometry abk.agR aae abk.Protocol
open abk.a5m abk.a5m.Orbit Raw aeP aaq
open ProximityPrize.Benchmark bF1 bF4 bFY abk.asb
open aap aap.bF8 aab Plane aaf
open scoped Classical Pointwise
namespace cdq
open ce2.ce0 bF2 cdo
variable{k:Type} [Field k][CharP k 2130706433]{ρ:K →+* k}{fam:Family}{H:ahI k}
 {b u W d i j n a r p o f g w c L h t m s:ℕ}
theorem cfY{P:ce2.ce0.Biv k}
  {a b w c d:ℕ}{ι:Type} [Fintype ι]{pin msg:ι→k}
  (h:¬cfL pin msg d a b w c P):
  ∃Q:ce2.ce0.Biv k,Irreducible Q∧Q.natDegree=1 ∧
   w*height d Q+c<(a+b)*(∑i,agree pin msg Q i)+w*d:=by
 unfold cfL at h
 push Not at h
 obtain⟨Q,_,hp,hd,ht⟩:=h
 refine⟨Q,hp,hd,ht.trans_le (Nat.add_le_add_right ?_ _)⟩
 rw[mul_sum]
 apply sum_le_sum
 intro i _
 rw[add_mul]
 exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (dbR hp.ne_zero _ _).1) _
theorem cfP{ι:Type} [Fintype ι]{P:ce2.ce0.Biv k}
  (hc:Fintype.card ι=262144)(hp:Irreducible P)(hd:P.natDegree=1)
  (pin msg:ι→k):(∑i,agree pin msg P i)≤262144:=by
 refine(sum_le_sum (s:=univ) (fun i _=>cfO hp hd pin msg i)).trans ?_
 rw[sum_const,card_univ,hc,smul_eq_mul,mul_one]
theorem cfZ(H:ahI k)(hh:h≤1096):
  altitude 132178 H+h*H.totalDegree≤altitude (131071+h) H+1107*H.totalDegree:=by
 have hd:altitude 132178 H≤altitude (131071+h) H+(1107-h)*H.totalDegree:=by
  refine aFw.mpr fun x hx=> ?_
  have h₀:=Nat.add_le_add (Raw.af6 (131071+h) H x hx)
   (Nat.mul_le_mul_left (1107-h) (show x.degree≤H.totalDegree from MvPolynomial.le_totalDegree hx))
  rw[add_assoc,←add_mul,show 131071+h+(1107-h)=132178 by omega] at h₀
  exact h₀
 have hc:=Nat.add_le_add_right hd (h*H.totalDegree)
 rw[add_assoc,←add_mul,Nat.sub_add_cancel (show h≤1107 by omega)] at hc
 exact hc
structure af2 where
 dim:ℕ
 a:ℕ
 r:ℕ
 p:ℕ
 o:ℕ
 f:ℕ
 g:ℕ
 w:ℕ
 c:ℕ
namespace af2
variable{v:af2}
structure Valid(b n:ℕ) (v:af2):Prop where
 net:bGQ.Net 132178 v.dim v.a v.r v.p v.o v.f v.g v.w v.c
 fits:b≤v.dim+n
 scale:cdo.norm v.a v.r v.p v.o v.f v.g=10000
 height:v.w*132178≤v.c
def Cap(ρ:K →+* k)(fam:Family)(P:ce2.ce0.Biv k)(v:af2):Prop:=
 cfL (aSW ρ) (word ρ fam) 132178 0 10000 v.w v.c P
def base(b u n:ℕ)(v:af2):=bar b u n v.a v.r v.p v.o v.f v.g v.w v.c
def rule(b u n c w:ℕ)(v:af2):Rule:=
 ⟨10000,(v.base b u n).h,(v.base b u n).f,(v.base b u n).g,c,w⟩
def bGG(b u n L h s:ℕ)(v:af2):Prop:=
 10000*s+((v.base b u n).h+(v.base b u n).f*(h*b)) ≤
  (v.base b u n).g+(v.base b u n).f*(L+1107*b)
theorem c6l(hv:v.Valid b n):(v.base b u n).c=10000:=by
 unfold base bar
 split
 · exact hv.scale
 split
 · exact hv.scale
 split<;>exact hv.scale
theorem cfQ{ν:Shape}{μ:I→ℕ}(ad3:cfK ρ fam H μ u ν)
  (hh:h≤1096)(hv:v.Valid H.totalDegree ν.degree)
  (hc:v.Cap ρ fam (fiber H ν)):
  v.bGG H.totalDegree u ν.degree (altitude (131071+h) H) h (∑i,μ i):=by
 have hline:bGQ.Line (aSW ρ) (word ρ fam) 132178 v.a v.r v.p v.o v.f v.g v.w v.c
   (fiber H ν):=by
  unfold bGQ.Line
  change cfL _ _ _ 0 (cdo.norm _ _ _ _ _ _) _ _ _
  rw[hv.scale]
  exact hc
 have hu:(v.base H.totalDegree u ν.degree).cfM (altitude 132178 H) (∑i,μ i):=
  ad3 hv.net hv.fits hline hv.height
 unfold cfI.cfM at hu
 rw[c6l hv] at hu
 have hd:=Nat.mul_le_mul_left (v.base H.totalDegree u ν.degree).f (cfZ H hh)
 rw[Nat.mul_add,Nat.mul_add] at hd
 unfold bGG
 rw[Nat.mul_add _ (altitude _ _)]
 omega
end af2
variable{v v':af2}
def cfJ(ρ:K →+* k)(fam:Family)(P:ce2.ce0.Biv k)
  (b u n L h s:ℕ):Prop:=
 ∀v:af2,v.Valid b n→v.Cap ρ fam P→v.bGG b u n L h s
def bGY(d b u W i j n:ℕ)(v:af2):Prop:=
 ∀(k:Type) [Field k] [CharP k 2130706433] (ρ:K →+* k) (fam:Family)
  (P:ce2.ce0.Biv k)(L h s:ℕ),ajh fam 132167 →
  891≤h→h≤1096→i≤L→ L≤j→(131071+h)*b≤L →
  cfJ ρ fam P b u n L h s→v.Cap ρ fam P→cfs ρ fam d b u W L h s
theorem bGZ(hv:v.Valid b n)
  (hw:aj0 d b u W 0 i j 0 0 (v.rule b u n 0 0)):
  bGY d b u W i j n v:=by
 intro k _ _ ρ fam P L h s fit hf hh hi hj hd hq hc
 exact⟨0,0,fun _=>0,fun _=>le_rfl,cfy ρ fam,
  hw _ _ _ _ _ hf hh hi hj le_rfl le_rfl hd ⟨hq v hv hc,by simp[af2.rule]⟩⟩
theorem bGY.step(hprev:bGY d b u W i j n v)
  (hb:10000*262144+v.w*132178≤v.c+v.w*(m+1))
  (hv:v'.Valid b n)
  (hw:aj0 d b u W 1 i j 132178 m (v'.rule b u n v.c v.w)):
  bGY d b u W i j n v':=by
 intro k _ _ ρ fam P L h s fit hf hh hi hj hd hq hc
 by_cases hcap:v.Cap ρ fam P
 · exact hprev k ρ fam P L h s fit hf hh hi hj hd hq hcap
 obtain⟨Q,hQ,hg,hr⟩:=cfY hcap
 rw[Nat.zero_add] at hr
 have ho:132178≤height 132178 Q:=by
  simpa only[hg,mul_one] using cfV hQ.ne_zero 132178
 have hu:=cfP IRSProfile.card_index hQ hg (aSW ρ) (word ρ fam)
 have hn:height 132178 Q≤m:=by
  by_contra! h
  have hy:=Nat.mul_le_mul_left v.w (show m+1≤height 132178 Q from h)
  omega
 exact⟨1,_,_,cfO hQ hg _ _,cfX hQ hg (fun z hz=>(fit z hz).trans (by decide:132167≤132178)) ρ,
  hw _ _ _ _ _ hf hh hi hj ho hn hd ⟨hq v' hv hc,(Nat.add_comm ..).le.trans hr.le⟩⟩
def bGX(d b u W i j n:ℕ):Prop:=
 ∀(k:Type) [Field k] [CharP k 2130706433] (ρ:K →+* k) (fam:Family)
  (P:ce2.ce0.Biv k)(L h s:ℕ),ajh fam 132167 →
  891≤h→h≤1096→i≤L→ L≤j→(131071+h)*b≤L →
  cfJ ρ fam P b u n L h s→cfs ρ fam d b u W L h s
theorem bGY.done(hprev:bGY d b u W i j n v)
  (hw:10000≤v.w)(hc:10000*(262144-178276+132178)≤v.c):
  bGX d b u W i j n:=by
 intro k _ _ ρ fam P L h s fit hf hh hi hj hd hq
 exact hprev k ρ fam P L h s fit hf hh hi hj hd hq
  ((bFY.ce4 ρ fit).ce5 (aTl ρ) IRSProfile.card_index (by rwa[zero_add]) (by rwa[zero_add]) P)
theorem bGX.join(h₁:bGX d b u W i t n)(h₂:bGX d b u W (t+1) j n):bGX d b u W i j n:=by
 intro k _ _ ρ fam P L h s fit hf hh hi hj hd hq
 by_cases h:L≤t
 · exact h₁ k ρ fam P L _ s fit hf hh hi h hd hq
 exact h₂ k ρ fam P L _ s fit hf hh (by omega) hj hd hq
section
open c7F
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]{ν:Shape}
local notation "toE" => MvPolynomial.map (σ:=Fin 4) (algebraMap (Polynomial k) E)
theorem cf1(hu:Raw.index H=6)
  (hν:ν 0=0)(hw:ord ν=6)(hf:fiber H ν≠0)(hmin:minOrder H ν.degree):
  (ν.degree=2→(toE H).degreeOf 3=2)∧(3≤ν.degree→(toE H).degreeOf 3≤1):=by
 have heq:(toE H).degreeOf 3=H.degreeOf 3:=by
  rw[degreeOf,degreeOf,degrees_map_of_injective _ (IsFractionRing.injective ..)]
 rw[heq]
 have hv (x:Shape) (hx:x∈H.support):ord x≤6:=(Finset.le_sup (f:=ord) hx).trans hu.le
 constructor
 · intro ht
   have h₀:ν 3=2:=by rw[adW] at ht;rw[ad8] at hw;omega
   have hn:=Polynomial.leadingCoeff_ne_zero.mpr hf
   rw[←Polynomial.coeff_natDegree,c2W] at hn
   apply le_antisymm
   · exact degreeOf_le_iff.mpr fun x hx=>by have ho:=hv x hx;rw[ad8] at ho;omega
   by_contra! he
   have hl:=degreeOf_le_iff.mp (show H.degreeOf 3≤1 by omega) _ (mem_support_iff.mpr hn)
   simp[Finsupp.single_apply,h₀] at hl
 intro hn
 refine degreeOf_le_iff.mpr fun x hx=> ?_
 have ho:=hv x hx
 by_contra! he
 have htop:ord x=6:=by rw[ad8] at ho ⊢;omega
 have hs:=hmin x hx htop
 simp only[c2Q.size,c2Q.pos] at hs
 rw[ad8] at ho
 omega
end
theorem pack(hu:u=6)
  (hp:∀n,(if d=0 then 3≤n∧n≤6 else n=2)→ bGX d b u W i j n):
  Low d b u W i j:=by
 intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hy hd hm hs ht hi hj
 subst u
 obtain⟨ν,hν,hord,hF,hn,hn',hmin,hh⟩:=
  basis (E:=E) ha.prime.ne_zero hy (by decide) (by decide) hm
 subst b
 obtain⟨hc,hc'⟩:=cf1 (E:=E) hy hν hord hF hmin
 have hk:if d=0 then 3≤ν.degree∧ν.degree≤6 else ν.degree=2:=by
  by_cases h0:d=0
  · rw[if_pos h0] at hd ⊢
    omega
  rw[if_neg h0] at hd ⊢
  omega
 exact hp ν.degree hk k ρ fam (fiber H ν) _ _ _ fit hs ht hi hj
  (aFu _ ha.prime.ne_zero) (fun _ hv hc=>af2.cfQ hh ht hv hc)
end cdq
end aaa.adI
end
end
section
section
/-!
The lower bound simultaneously records the contact cost and the agreement
on a failed line. Interpolating these two prices together keeps their
dependence on that line. The endpoint tests use MoveCheck18.
-/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.cdq
open MvPolynomial Finset abk.Geometry abk.agR aae abk.Protocol
open abk.a5m abk.a5m.Orbit Raw aeP aaq
open ProximityPrize.Benchmark bF1 bF4 bFY abk.asb
open aap aap.bF8 aab Plane aaf
open scoped Classical Pointwise
open ce2.ce0 bF2 cdo
namespace cfe
variable{b u W d i j n a r p o f g w c L h t m s x y:ℕ}
 {v v':cdq.af2}
def add(x y:ℕ)(v v':cdq.af2):cdq.af2:=
 ⟨v.dim,x*v.a+y*v'.a,x*v.r+y*v'.r,x*v.p+y*v'.p,x*v.o+y*v'.o,
  x*v.f+y*v'.f,x*v.g+y*v'.g,x*v.w+y*v'.w,x*v.c+y*v'.c⟩
theorem cfh(x y:ℕ)(hv:v.Valid b n)(hv':v'.Valid b n)(he:v.dim=v'.dim):
  let G:=add x y v v'
  bGQ.Net 132178 G.dim G.a G.r G.p G.o G.f G.g G.w G.c:=by
 dsimp only[add]
 refine⟨hv.net.char,?_,?_⟩
 · have h₀:=Nat.add_le_add (Nat.mul_le_mul_left x hv.net.constant)
    (Nat.mul_le_mul_left y hv'.net.constant)
   convert h₀ using 1
   ring
 intro d hd hd'
 obtain⟨u₁,t₁,w₁,z₁,hz₁,h₁,g₁,a₁⟩:=hv.net.rate d hd hd'
 obtain⟨u₂,t₂,w₂,z₂,hz₂,h₂,g₂,a₂⟩:=hv'.net.rate d hd (by rwa[←he])
 let P:=x*z₂
 let Q:=y*z₁
 refine⟨P*u₁+Q*u₂,P*t₁+Q*t₂,P*w₁+Q*w₂,z₁*z₂,mul_pos hz₁ hz₂,?_,?_,?_⟩
 · have h₀:=Nat.add_le_add (Nat.mul_le_mul_left P h₁) (Nat.mul_le_mul_left Q h₂)
   convert h₀ using 1<;>dsimp[P,Q]<;>ring
 · have h₀:=Nat.add_le_add (Nat.mul_le_mul_left P g₁) (Nat.mul_le_mul_left Q g₂)
   convert h₀ using 1<;>dsimp[P,Q]<;>ring
 intro e he j hj h₄ h₅ k hk l hl s hs t ht
 have h₀:=Nat.add_le_add
  (Nat.mul_le_mul_left P (a₁ e he j hj h₄ h₅ k hk l hl s hs t ht))
  (Nat.mul_le_mul_left Q (a₂ e he j hj h₄ h₅ k hk l hl s hs t ht))
 convert h₀ using 1<;>dsimp[P,Q]<;>ring
structure Between(x y:ℕ) (z z₀ z₁:Rule):Prop where
 den:(x+y)*z.den=x*z₀.den+y*z₁.den
 fix:(x+y)*z.fix=x*z₀.fix+y*z₁.fix
 slope:(x+y)*z.slope=x*z₀.slope+y*z₁.slope
 a4T:(x+y)*z.a4T=x*z₀.a4T+y*z₁.a4T
 left:(x+y)*z.base=x*z₀.base+y*z₁.base
 right:(x+y)*z.arh=x*z₀.arh+y*z₁.arh
variable{z z₀ z₁:Rule}{E:cff}
private theorem cfl{a a' b b':ℕ}(h:0<x+y)(ha:a<b)(hb:a'<b'):
  x*a+y*a'<x*b+y*b':=by
 by_cases hx:x=0
 · simp only[hx,zero_mul,zero_add] at *
   exact Nat.mul_lt_mul_of_pos_left hb h
 exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left ha (by omega))
  (Nat.mul_le_mul_left _ hb.le)
theorem cfk(hxy:0<x+y)(hz:Between x y z z₀ z₁)
  (h₀:E.cfi b u L h n c z₀=true)(h₁:E.cfi b u L h n c z₁=true):
  E.cfi b u L h n c z=true:=by
 simp only[cff.cfi,decide_eq_true_eq] at h₀ h₁ ⊢
 rw[←Nat.mul_lt_mul_left hxy]
 have h₂:=cfl hxy h₀ h₁
 have hh₀ (A B C D:ℕ):
   (x+y)*(z.den*A+B*(z.a4T+z.slope*C)+D*(z.arh*132178)) =
    x*(z₀.den*A+B*(z₀.a4T+z₀.slope*C)+D*(z₀.arh*132178))+
    y*(z₁.den*A+B*(z₁.a4T+z₁.slope*C)+D*(z₁.arh*132178)):=by
  calc
   _=(x+y)*z.den*A+B*((x+y)*z.a4T+(x+y)*z.slope*C)+D*((x+y)*z.arh*132178):=by ring
   _=_:=by rw[hz.den,hz.a4T,hz.slope,hz.right];ring
 have hh₁ (A B C D:ℕ):
   (x+y)*(z.den*A+B*(z.fix+z.slope*C)+D*(z.base+z.arh*n)) =
    x*(z₀.den*A+B*(z₀.fix+z₀.slope*C)+D*(z₀.base+z₀.arh*n))+
    y*(z₁.den*A+B*(z₁.fix+z₁.slope*C)+D*(z₁.base+z₁.arh*n)):=by
  calc
   _=(x+y)*z.den*A+B*((x+y)*z.fix+(x+y)*z.slope*C)+D*((x+y)*z.base+(x+y)*z.arh*n):=by ring
   _=_:=by rw[hz.den,hz.fix,hz.slope,hz.left,hz.right];ring
 rw[hh₀,hh₁]
 exact h₂
theorem cfj{l k:ℕ}(hxy:0<x+y)(hz:Between x y z z₀ z₁)
  (h₀:E.check b u i j l k r c z₀=true)(h₁:E.check b u i j l k r c z₁=true):
  E.check b u i j l k r c z=true:=by
 simp only[cff.check,Bool.and_eq_true,decide_eq_true_eq] at h₀ h₁ ⊢
 obtain⟨⟨⟨⟨⟨⟨⟨⟨⟨ht,hz₀,hi,hj,hk⟩,ha⟩,hb⟩,hc⟩,he⟩,hg₀⟩,hg₁⟩,hg₂⟩,hg₃⟩:=h₀
 obtain⟨⟨⟨⟨⟨⟨⟨⟨⟨_,hz₁,_⟩,ha'⟩,hb'⟩,hc'⟩,he'⟩,hg₀'⟩,hg₁'⟩,hg₂'⟩,hg₃'⟩:=h₁
 have hpos:0<z.den:=by
  have ha:=cfl hxy hz₀ hz₁
  rw[←hz.den,mul_zero,mul_zero,zero_add] at ha
  exact Nat.pos_of_mul_pos_left ha
 refine⟨⟨⟨⟨⟨⟨⟨⟨⟨ht,hpos,hi,hj,hk⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
 · exact cfk hxy hz ha ha'
 · exact cfk hxy hz hb hb'
 · exact cfk hxy hz hc hc'
 · exact cfk hxy hz he he'
 · exact cfk hxy hz hg₀ hg₀'
 · exact cfk hxy hz hg₁ hg₁'
 · exact cfk hxy hz hg₂ hg₂'
 exact cfk hxy hz hg₃ hg₃'
end cfe
end aaa.adI.cdq
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 50000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.cdq
open MvPolynomial Finset abk.Geometry abk.agR aae abk.Protocol
open abk.a5m abk.a5m.Orbit Raw aeP aaq
open ProximityPrize.Benchmark bF1 bF4 bFY abk.asb
open aap aap.bF8 aab Plane aaf
open scoped Classical Pointwise
open ce2.ce0 bF2 cdo
namespace cfe

variable {b u W d i j n a r p o f g w c L h t m s x y : ℕ}
  {v v' : cdq.af2} {z z₀ z₁ : Rule} {row : ai8}

def cfN (d b u N r i j m n : ℕ) (z₀ z₁ : Rule) : Prop :=
  ∀ (x y : ℕ) (z : Rule), 0<x+y → Between x y z z₀ z₁ → aj0 d b u N r i j m n z

theorem cht {N m₀ : ℕ} (h : cf3 d b u N m₀ p row) (pack : Bundle)
    (h₀ : check d b u r i j m n p row z₀ pack=true)
    (h₁ : pack.v.check b u i j m n r pack.o.cap z₁=true) :
    cfN d b u N r i j m n z₀ z₁ := by
  intro l k z hxy hz
  apply buy h pack
  unfold check at h₀ ⊢
  split <;> simp only [*,if_pos,if_neg,if_false,if_true,boxBill20_eq,Bundle.check,dF0,Bool.and_eq_true] at h₀ ⊢
  · exact ⟨h₀.1,cfj hxy hz h₀.2 h₁⟩
  exact ⟨h₀.1,cfj hxy hz h₀.2 h₁⟩

theorem cfN.bHP (h₀ : cfN d b u W r i t m n z₀ z₁)
    (h₁ : cfN d b u W r (t+1) j m n z₀ z₁) :
    cfN d b u W r i j m n z₀ z₁ := fun x y z hp hh =>
  aj0.bHP (h₀ x y z hp hh) (h₁ x y z hp hh)

theorem cfN.b4F (h₀ : cfN d b u W r i j m t z₀ z₁)
    (h₁ : cfN d b u W r i j (t+1) n z₀ z₁) :
    cfN d b u W r i j m n z₀ z₁ := fun x y z hp hh =>
  aj0.b4F (h₀ x y z hp hh) (h₁ x y z hp hh)

def agx (b : ℕ) (P Q : cdq.af2) : Rule :=
  ⟨40960000,(P.base b 6 2).h,(P.base b 6 2).f,(P.base b 6 2).g,Q.c,Q.w⟩

def step (b x y : ℕ) (v v' : cdq.af2) : Rule :=
  agx b (add x (y+1) v v') (add (x+1) y v v')

theorem cf0 (he : x+y=4095) :
    Between x y (step b x y v v') (step b 4095 0 v v') (step b 0 4095 v v') := by
  rw [←he]
  constructor <;>
    simp only [step,agx,add,cdq.af2.base,bar,db5,cdo.norm,
      show ¬(6:ℕ)=5 by decide,show ¬(6:ℕ)=7 by decide,if_false,if_true] <;>
    ring

structure Full (b : ℕ) (v : cdq.af2) : Prop where
  net : bGQ.Net 132178 v.dim v.a v.r v.p v.o v.f v.g v.w v.c
  fits : b≤v.dim+2
  size : norm v.a v.r v.p v.o v.f v.g=40960000
  height : v.w*132178≤v.c

theorem cfU (hv : v.Valid b 2) (hv' : v'.Valid b 2)
    (he : v.dim=v'.dim) (hxy : x+y=4096) : Full b (add x y v v') := by
  refine ⟨cfh x y hv hv' he,hv.fits,?_,?_⟩
  · calc
      _ = x*norm v.a v.r v.p v.o v.f v.g + y*norm v'.a v'.r v'.p v'.o v'.f v'.g := by
        dsimp only [add,cdo.norm]
        ring
      _ = 40960000 := by rw [hv.scale,hv'.scale,←add_mul,hxy]
  dsimp only [add]
  rw [add_mul,mul_assoc,mul_assoc y]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hv.height) (Nat.mul_le_mul_left _ hv'.height)

variable {k : Type} [Field k] [CharP k 2130706433] {ρ : K →+* k} {fam : Family}
  {H : ahI k} {P : ce2.ce0.Biv k}
def Cap (ρ : K →+* k) (fam : Family) (P : ce2.ce0.Biv k) (v : cdq.af2) : Prop :=
  cfL (aSW ρ) (word ρ fam) 132178 0 40960000 v.w v.c P

theorem cfS :
    Cap ρ fam P (add 4096 0 v v') ↔ v.Cap ρ fam P := by
  simp only [Cap,cdq.af2.Cap,cfL,add,zero_mul,add_zero]
  have hQ (T : ce2.ce0.Biv k) :
      bF1.dct (aSW ρ) (word ρ fam) 0 40960000 T =
        4096*bF1.dct (aSW ρ) (word ρ fam) 0 10000 T := by
    simp only [bF1.dct,zero_mul,zero_add,mul_sum,←mul_assoc,show (4096:ℕ)*10000=40960000 by decide]
  simp only [hQ,mul_assoc 4096,←mul_add,Nat.mul_le_mul_left_iff (by decide : 0<4096)]

theorem cfT :
    Cap ρ fam P (add 0 4096 v v') ↔ v'.Cap ρ fam P := by
  have h := cfS (ρ:=ρ) (fam:=fam) (P:=P) (v:=v') (v':=v)
  simpa only [Cap,add,zero_mul,zero_add,add_zero] using h

end cfe
end aaa.adI.cdq
end
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.cdq
open MvPolynomial Finset abk.Geometry abk.agR aae abk.Protocol
open abk.a5m abk.a5m.Orbit Raw aeP aaq
open ProximityPrize.Benchmark bF1 bF4 bFY abk.asb
open aap aap.bF8 aab Plane aaf
open scoped Classical Pointwise
open ce2.ce0 bF2 cdo
namespace cfe
variable{b u W d i j n a r p o f g w c L h t m s x y:ℕ}
 {v v':cdq.af2}{z z₀ z₁:Rule}{row:ai8}
variable{k:Type} [Field k][CharP k 2130706433]{ρ:K →+* k}{fam:Family}
 {H:ahI k}{P:ce2.ce0.Biv k}
def bGG(b L h s:ℕ)(v:cdq.af2):Prop:=
 40960000*s+((v.base b 6 2).h+(v.base b 6 2).f*(h*b)) ≤
  (v.base b 6 2).g+(v.base b 6 2).f*(L+1107*b)
theorem cfR{ν:Shape}{μ:I→ℕ}(ad3:cfK ρ fam H μ 6 ν)
  (hh:h≤1096)(he:ν.degree=2)(hv:Full H.totalDegree v)
  (hc:Cap ρ fam (fiber H ν) v):
  bGG H.totalDegree (altitude (131071+h) H) h (∑i,μ i) v:=by
 have hline:bGQ.Line (aSW ρ) (word ρ fam) 132178 v.a v.r v.p v.o v.f v.g v.w v.c
   (fiber H ν):=by
  unfold bGQ.Line
  change cfL _ _ _ 0 (cdo.norm _ _ _ _ _ _) _ _ _
  rw[hv.size]
  exact hc
 have hu:(v.base H.totalDegree 6 ν.degree).cfM (altitude 132178 H) (∑i,μ i):=
  ad3 hv.net (by rw[he];exact hv.fits) hline hv.height
 unfold cfI.cfM at hu
 rw[he,show(v.base H.totalDegree 6 2).c=40960000 from hv.size] at hu
 have hd:=Nat.mul_le_mul_left (v.base H.totalDegree 6 2).f (cfZ H hh)
 rw[Nat.mul_add,Nat.mul_add] at hd
 unfold bGG
 rw[Nat.mul_add _ (altitude _ _)]
 omega
def Run(d b W i j:ℕ)(v:cdq.af2):Prop:=
 ∀(k:Type) [Field k] [CharP k 2130706433] (ρ:K →+* k) (fam:Family)
  (P:ce2.ce0.Biv k)(L h s:ℕ),ajh fam 132167 →
  891≤h→h≤1096→i≤L→ L≤j→(131071+h)*b≤L →
  cfJ ρ fam P b 6 2 L h s →
  (∀G:cdq.af2,Full b G→ Cap ρ fam P G→ bGG b L h s G) →
  v.Cap ρ fam P→cfs ρ fam d b 6 W L h s
theorem cfW(h:bGY d b 6 W i j 2 v):Run d b W i j v:=
 fun k _ _ ρ fam P L h₀ s fit hf hh hi hj hd hq _ hc=>
  h k ρ fam P L h₀ s fit hf hh hi hj hd hq hc
private theorem cross(C:ℕ→ Prop)(h₀:¬C 0)(hk:C t):
  ∃y,y<t∧ ¬ C y∧C (y+1):=by
 induction t with
 | zero=>contradiction
 | succ t ih=>
  by_cases h:C t
  · obtain⟨y,h₁,h₂,h₃⟩:=ih h
    exact⟨y,by omega,h₂,h₃⟩
  exact⟨t,by omega,h,hk⟩
private theorem limit(hxy:x+y=4096)
  (h₀:10000*262144+v.w*132178≤v.c+v.w*(m+1))
  (h₁:10000*262144+v'.w*132178≤v'.c+v'.w*(m+1)):
  40960000*262144+(add x y v v').w*132178≤
   (add x y v v').c+(add x y v v').w*(m+1):=by
 dsimp only[add]
 have hh:=Nat.add_le_add (Nat.mul_le_mul_left x h₀) (Nat.mul_le_mul_left y h₁)
 have hr:=congrArg (· * (10000*262144)) hxy
 ring_nf at hh hr ⊢
 omega
theorem Run.extend(hprev:Run d b W i j v)
  (hv:v.Valid b 2)(hv':v'.Valid b 2)(he:v.dim=v'.dim)
  (h₀:10000*262144+v.w*132178≤v.c+v.w*(m+1))
  (h₁:10000*262144+v'.w*132178≤v'.c+v'.w*(m+1))
  (hw:cfN d b 6 W 1 i j 132178 m (step b 4095 0 v v') (step b 0 4095 v v')):
  Run d b W i j v':=by
 intro k _ _ ρ fam P L h s fit hf hh hi hj hd hq hfull hc
 by_cases hcap:v.Cap ρ fam P
 · exact hprev k ρ fam P L h s fit hf hh hi hj hd hq hfull hcap
 let C:=fun r=>Cap ρ fam P (add (4096-r) r v v')
 have hC₀:¬C 0:=fun hx=>hcap (cfS.mp hx)
 have hC₁:C 4096:=cfT.mpr hc
 obtain⟨y,hy,hnot,hok⟩:=cross C hC₀ hC₁
 let x:=4095-y
 have heq:x+y=4095:=by dsimp[x];omega
 have hnot':¬Cap ρ fam P (add (x+1) y v v'):=by
  rwa[show x+1=4096-y by omega]
 have hok':Cap ρ fam P (add x (y+1) v v'):=by
  rwa[show x=4096-(y+1) by omega]
 have hs:=hfull _ (cfU hv hv' he (show x+(y+1)=4096 by omega)) hok'
 obtain⟨Q,hQ,hg,hr⟩:=cfY hnot'
 rw[Nat.zero_add] at hr
 have ho:132178≤height 132178 Q:=by
  simpa only[hg,mul_one] using cfV hQ.ne_zero 132178
 have hu:=cfP IRSProfile.card_index hQ hg (aSW ρ) (word ρ fam)
 have hn:height 132178 Q≤m:=by
  by_contra! h
  have hb:=limit (show x+1+y=4096 by omega) h₀ h₁
  have ht:=Nat.mul_le_mul_left (add (x+1) y v v').w (show m+1≤height 132178 Q from h)
  omega
 have hz:=hw x y _ (by omega) (cf0 heq)
 exact⟨1,_,_,cfO hQ hg _ _,cfX hQ hg (fun z hz=>(fit z hz).trans (by decide:132167≤132178)) ρ,
  hz _ _ _ _ _ hf hh hi hj ho hn hd ⟨hs,(Nat.add_comm ..).le.trans hr.le⟩⟩
theorem Run.finish(hprev:Run d b W i j v)(hd₀:d≠0)
  (hw:10000≤v.w)(hc:10000*(262144-178276+132178)≤v.c):
  Low d b 6 W i j:=by
 intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hy hd hm hs ht hi hj
 obtain⟨ν,hν,hord,hF,hn,hn',hmin,hh⟩:=
  basis (E:=E) ha.prime.ne_zero hy (by decide) (by decide) hm
 subst b
 obtain⟨hc',hc''⟩:=cf1 (E:=E) hy hν hord hF hmin
 rw[if_neg hd₀] at hd
 have hk:ν.degree=2:=by omega
 have hm₀:cfJ ρ fam (fiber H ν) H.totalDegree 6 2
   (altitude (131071+h) H) h (∑i,μ i):=by
  rw (occs:= .pos [1]) [←hk]
  exact fun _ hv hcap=>cdq.af2.cfQ hh ht hv hcap
 exact hprev k ρ fam (fiber H ν) _ _ _ fit hs ht hi hj
  (aFu _ ha.prime.ne_zero) hm₀ (fun _ hv hcap=>cfR hh ht hk hv hcap)
  ((bFY.ce4 ρ fit).ce5 (aTl ρ) IRSProfile.card_index
   (by rwa[zero_add]) (by rwa[zero_add]) _)
end cfe
end aaa.adI.cdq
end
end
section
section
set_option backward.isDefEq.respectTransparency false
namespace aaa.adI.c2Q
open Finset
-- This specializes the moment argument from the Harvest18 contributors to weight eight.
def c6t(m:ℕ)(g:ℕ→ℤ)(x:Tri):ℤ:=
 if wt x≤ m then g (x.1+9*x.2.1+45*x.2.2) else 0
def c6w:List Tri:=[(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,1,1),(0,1,2),(0,2,0),(0,2,1),(0,3,0),(0,4,0),(1,0,0),(1,0,1),(1,0,2),(1,1,0),(1,1,1),(1,2,0),(1,2,1),(1,3,0),(2,0,0),(2,0,1),(2,0,2),(2,1,0),(2,1,1),(2,2,0),(2,3,0),(3,0,0),(3,0,1),(3,1,0),(3,1,1),(3,2,0),(4,0,0),(4,0,1),(4,1,0),(4,2,0),(5,0,0),(5,0,1),(5,1,0),(6,0,0),(6,1,0),(7,0,0),(8,0,0)]
theorem c6n{x:Tri}(hx:wt x≤8):x∈c6w:=by
 rcases x with ⟨a,b,c⟩
 change a+2*b+3*c≤8 at hx
 have ha:a≤8:=by omega
 have hb:b≤4:=by omega
 have hc:c≤2:=by omega
 interval_cases a<;>interval_cases b<;>interval_cases c<;>first | decide | omega
def c6v:ℕ→ℕ→ℕ→Tri→ℕ→ℤ
 | 8,0,3,(0,1,2),t=>if t=0 then 32 else if t=1 then 32 else if t=9 then 20 else if t=2 then 32 else if t=10 then 20 else if t=3 then 12 else if t=18 then 8 else if t=11 then 8 else if t=19 then 4 else 0
 | 8,0,3,(0,4,0),t=>if t=0 then 8 else if t=1 then 8 else if t=2 then 8 else if t=3 then 8 else if t=4 then 4 else 0
 | 8,0,3,(1,2,1),t=>if t=0 then 96 else if t=1 then 68 else if t=9 then 20 else if t=2 then 40 else if t=10 then 12 else if t=3 then 12 else if t=11 then 4 else 0
 | 8,0,3,(2,0,2),t=>if t=0 then 48 else if t=1 then 20 else if t=9 then 20 else if t=2 then 4 else if t=10 then 4 else if t=18 then 4 else 0
 | 8,0,3,(2,3,0),t=>if t=0 then 64 else if t=1 then 36 else if t=2 then 16 else if t=3 then 4 else 0
 | 8,0,3,(3,1,1),t=>if t=0 then 128 else if t=1 then 44 else if t=9 then 20 else if t=2 then 8 else if t=10 then 4 else 0
 | 8,0,3,(4,2,0),t=>if t=0 then 80 else if t=1 then 24 else if t=2 then 4 else 0
 | 8,0,3,(5,0,1),t=>if t=0 then 32 else if t=1 then 4 else if t=9 then 4 else 0
 | 8,0,3,(6,1,0),t=>if t=0 then 32 else if t=1 then 4 else 0
 | 8,0,3,(8,0,0),t=>if t=0 then 4 else 0
 | 8,1,3,(0,1,2),t=>if t=0 then -224 else if t=1 then -168 else if t=9 then -108 else if t=2 then -72 else if t=45 then -68 else if t=10 then -52 else if t=3 then -16 else if t=18 then -32 else if t=46 then -36 else if t=11 then -12 else if t=54 then -16 else if t=19 then -8 else if t=47 then -8 else if t=27 then -4 else if t=55 then -4 else 0
 | 8,1,3,(0,4,0),t=>if t=0 then -56 else if t=1 then -56 else if t=9 then -16 else if t=2 then -32 else if t=45 then -16 else if t=10 then -12 else if t=3 then -8 else if t=46 then -12 else if t=11 then -4 else if t=4 then 4 else if t=47 then -4 else if t=5 then 4 else 0
 | 8,1,3,(1,2,1),t=>if t=0 then -672 else if t=1 then -504 else if t=9 then -264 else if t=2 then -240 else if t=45 then -184 else if t=10 then -140 else if t=3 then -76 else if t=18 then -56 else if t=46 then -100 else if t=11 then -40 else if t=4 then -16 else if t=54 then -28 else if t=19 then -16 else if t=47 then -24 else if t=12 then -4 else if t=5 then -4 else if t=55 then -8 else 0
 | 8,1,3,(2,0,2),t=>if t=0 then -336 else if t=1 then -112 else if t=9 then -112 else if t=2 then -28 else if t=45 then -72 else if t=10 then -28 else if t=3 then -4 else if t=18 then -28 else if t=46 then -12 else if t=11 then -4 else if t=54 then -12 else if t=19 then -4 else if t=27 then -4 else 0
 | 8,1,3,(2,3,0),t=>if t=0 then -448 else if t=1 then -280 else if t=9 then -100 else if t=2 then -128 else if t=45 then -100 else if t=10 then -48 else if t=3 then -36 else if t=46 then -48 else if t=11 then -12 else if t=47 then -12 else if t=5 then 4 else 0
 | 8,1,3,(3,1,1),t=>if t=0 then -896 else if t=1 then -392 else if t=9 then -272 else if t=2 then -128 else if t=45 then -192 else if t=10 then -88 else if t=3 then -24 else if t=18 then -48 else if t=46 then -56 else if t=11 then -16 else if t=54 then -24 else if t=19 then -8 else if t=47 then -8 else if t=55 then -4 else 0
 | 8,1,3,(4,2,0),t=>if t=0 then -560 else if t=1 then -224 else if t=9 then -104 else if t=2 then -68 else if t=45 then -104 else if t=10 then -28 else if t=3 then -12 else if t=46 then -28 else if t=11 then -4 else if t=47 then -4 else 0
 | 8,1,3,(5,0,1),t=>if t=0 then -224 else if t=1 then -56 else if t=9 then -56 else if t=2 then -8 else if t=45 then -40 else if t=10 then -8 else if t=18 then -8 else if t=46 then -4 else if t=54 then -4 else 0
 | 8,1,3,(6,1,0),t=>if t=0 then -224 else if t=1 then -56 else if t=9 then -36 else if t=2 then -8 else if t=45 then -36 else if t=10 then -4 else if t=46 then -4 else 0
 | 8,1,3,(8,0,0),t=>if t=0 then -28 else if t=1 then -4 else if t=9 then -4 else if t=45 then -4 else 0
 | 8,2,3,(0,1,2),t=>if t=0 then 224 else if t=1 then 84 else if t=9 then 84 else if t=2 then 24 else if t=45 then 84 else if t=10 then 24 else if t=3 then 4 else if t=18 then 24 else if t=46 then 24 else if t=11 then 4 else if t=54 then 24 else if t=19 then 4 else if t=47 then 4 else if t=90 then 24 else if t=27 then 4 else if t=55 then 4 else if t=63 then 4 else if t=91 then 4 else 0
 | 8,2,3,(0,4,0),t=>if t=0 then 56 else if t=9 then 16 else if t=2 then -24 else if t=45 then 16 else if t=10 then -4 else if t=3 then -24 else if t=18 then 4 else if t=46 then -4 else if t=11 then -8 else if t=4 then -12 else if t=54 then 4 else if t=47 then -8 else if t=12 then -4 else if t=90 then 4 else if t=48 then -4 else if t=6 then 4 else 0
 | 8,2,3,(1,2,1),t=>if t=0 then 1120 else if t=1 then 504 else if t=9 then 432 else if t=2 then 192 else if t=45 then 412 else if t=10 then 152 else if t=3 then 52 else if t=18 then 120 else if t=46 then 144 else if t=11 then 36 else if t=54 then 108 else if t=19 then 24 else if t=47 then 36 else if t=5 then -12 else if t=90 then 96 else if t=27 then 16 else if t=55 then 20 else if t=48 then 4 else if t=13 then -4 else if t=6 then -8 else if t=63 then 8 else if t=91 then 16 else 0
 | 8,2,3,(2,0,2),t=>if t=0 then 336 else if t=1 then 168 else if t=9 then 144 else if t=2 then 84 else if t=45 then 124 else if t=10 then 64 else if t=3 then 44 else if t=18 then 48 else if t=46 then 48 else if t=11 then 28 else if t=4 then 24 else if t=54 then 36 else if t=19 then 16 else if t=47 then 16 else if t=12 then 12 else if t=5 then 12 else if t=90 then 24 else if t=27 then 8 else if t=55 then 8 else if t=20 then 4 else if t=48 then 4 else if t=13 then 4 else if t=6 then 4 else if t=63 then 4 else 0
 | 8,2,3,(2,3,0),t=>if t=0 then 1120 else if t=1 then 504 else if t=9 then 396 else if t=2 then 176 else if t=45 then 396 else if t=10 then 136 else if t=3 then 36 else if t=18 then 88 else if t=46 then 136 else if t=11 then 28 else if t=54 then 88 else if t=19 then 16 else if t=47 then 28 else if t=5 then 4 else if t=90 then 88 else if t=55 then 16 else if t=6 then 8 else if t=91 then 16 else 0
 | 8,2,3,(3,1,1),t=>if t=0 then 1568 else if t=1 then 672 else if t=9 then 600 else if t=2 then 240 else if t=45 then 540 else if t=10 then 200 else if t=3 then 60 else if t=18 then 168 else if t=46 then 168 else if t=11 then 44 else if t=54 then 136 else if t=19 then 32 else if t=47 then 32 else if t=5 then -12 else if t=90 then 104 else if t=27 then 24 else if t=55 then 20 else if t=13 then -4 else if t=6 then -8 else if t=63 then 12 else if t=91 then 8 else 0
 | 8,2,3,(4,2,0),t=>if t=0 then 1568 else if t=1 then 672 else if t=9 then 528 else if t=2 then 228 else if t=45 then 528 else if t=10 then 168 else if t=3 then 48 else if t=18 then 108 else if t=46 then 168 else if t=11 then 32 else if t=54 then 108 else if t=19 then 16 else if t=47 then 32 else if t=90 then 108 else if t=55 then 16 else if t=6 then 4 else if t=91 then 16 else 0
 | 8,2,3,(5,0,1),t=>if t=0 then 448 else if t=1 then 168 else if t=9 then 168 else if t=2 then 48 else if t=45 then 144 else if t=10 then 48 else if t=3 then 8 else if t=18 then 48 else if t=46 then 36 else if t=11 then 8 else if t=54 then 36 else if t=19 then 8 else if t=47 then 4 else if t=90 then 24 else if t=27 then 8 else if t=55 then 4 else if t=63 then 4 else 0
 | 8,2,3,(6,1,0),t=>if t=0 then 672 else if t=1 then 252 else if t=9 then 212 else if t=2 then 72 else if t=45 then 212 else if t=10 then 56 else if t=3 then 12 else if t=18 then 40 else if t=46 then 56 else if t=11 then 8 else if t=54 then 40 else if t=19 then 4 else if t=47 then 8 else if t=90 then 40 else if t=55 then 4 else if t=91 then 4 else 0
 | 8,2,3,(8,0,0),t=>if t=0 then 84 else if t=1 then 24 else if t=9 then 24 else if t=2 then 4 else if t=45 then 24 else if t=10 then 4 else if t=18 then 4 else if t=46 then 4 else if t=54 then 4 else if t=90 then 4 else 0
 | 8,8,3,(0,1,2),t=>if t=99 then -4 else 0
 | 8,8,3,(0,4,0),t=>if t=36 then 4 else 0
 | 8,8,3,(1,2,1),t=>if t=64 then 4 else 0
 | 8,8,3,(2,0,2),t=>if t=92 then 4 else 0
 | 8,8,3,(2,3,0),t=>if t=29 then -4 else 0
 | 8,8,3,(3,1,1),t=>if t=57 then -4 else 0
 | 8,8,3,(4,2,0),t=>if t=22 then 4 else 0
 | 8,8,3,(5,0,1),t=>if t=50 then 4 else 0
 | 8,8,3,(6,1,0),t=>if t=15 then -4 else 0
 | 8,8,3,(8,0,0),t=>if t=8 then 4 else 0
 | 8,0,4,(0,4,0),t=>if t=0 then 8 else if t=1 then 8 else if t=2 then 8 else if t=3 then 8 else if t=4 then 4 else 0
 | 8,0,4,(1,2,1),t=>if t=0 then 96 else if t=1 then 68 else if t=9 then 20 else if t=2 then 40 else if t=10 then 12 else if t=3 then 12 else if t=11 then 4 else 0
 | 8,0,4,(2,0,2),t=>if t=0 then 48 else if t=1 then 20 else if t=9 then 20 else if t=2 then 4 else if t=10 then 4 else if t=18 then 4 else 0
 | 8,0,4,(2,3,0),t=>if t=0 then 64 else if t=1 then 36 else if t=2 then 16 else if t=3 then 4 else 0
 | 8,0,4,(3,1,1),t=>if t=0 then 128 else if t=1 then 44 else if t=9 then 20 else if t=2 then 8 else if t=10 then 4 else 0
 | 8,0,4,(4,2,0),t=>if t=0 then 80 else if t=1 then 24 else if t=2 then 4 else 0
 | 8,0,4,(5,0,1),t=>if t=0 then 32 else if t=1 then 4 else if t=9 then 4 else 0
 | 8,0,4,(6,1,0),t=>if t=0 then 32 else if t=1 then 4 else 0
 | 8,0,4,(8,0,0),t=>if t=0 then 4 else 0
 | 8,3,4,(0,4,0),t=>if t=0 then 280 else if t=1 then 196 else if t=9 then 160 else if t=2 then 120 else if t=45 then 140 else if t=10 then 100 else if t=3 then 60 else if t=18 then 76 else if t=46 then 84 else if t=11 then 52 else if t=4 then 20 else if t=54 then 60 else if t=19 then 40 else if t=47 then 40 else if t=12 then 20 else if t=90 then 44 else if t=27 then 24 else if t=55 then 28 else if t=20 then 16 else if t=48 then 12 else if t=13 then 4 else if t=6 then -4 else if t=63 then 12 else if t=91 then 16 else if t=28 then 8 else if t=56 then 8 else if t=21 then 4 else 0
 | 8,3,4,(1,2,1),t=>if t=0 then -448 else if t=1 then -252 else if t=9 then -240 else if t=2 then -120 else if t=45 then -220 else if t=10 then -120 else if t=3 then -40 else if t=18 then -112 else if t=46 then -104 else if t=11 then -48 else if t=54 then -96 else if t=19 then -48 else if t=47 then -36 else if t=12 then -12 else if t=5 then 12 else if t=90 then -80 else if t=27 then -40 else if t=55 then -36 else if t=20 then -16 else if t=48 then -4 else if t=6 then 8 else if t=63 then -28 else if t=91 then -24 else if t=28 then -12 else if t=56 then -8 else if t=21 then -4 else if t=49 then 4 else 0
 | 8,3,4,(2,0,2),t=>if t=0 then -112 else if t=1 then -84 else if t=9 then -60 else if t=2 then -60 else if t=45 then -60 else if t=10 then -40 else if t=3 then -40 else if t=18 then -24 else if t=46 then -40 else if t=11 then -24 else if t=4 then -24 else if t=54 then -24 else if t=19 then -12 else if t=47 then -24 else if t=12 then -12 else if t=5 then -12 else if t=90 then -24 else if t=27 then -4 else if t=55 then -12 else if t=20 then -4 else if t=48 then -12 else if t=13 then -4 else if t=6 then -4 else if t=63 then -4 else if t=91 then -12 else if t=56 then -4 else if t=49 then -4 else 0
 | 8,3,4,(2,3,0),t=>if t=0 then 448 else if t=1 then 420 else if t=9 then 300 else if t=2 then 320 else if t=45 then 240 else if t=10 then 240 else if t=3 then 200 else if t=18 then 160 else if t=46 then 192 else if t=11 then 152 else if t=4 then 96 else if t=54 then 112 else if t=19 then 104 else if t=47 then 116 else if t=12 then 72 else if t=5 then 28 else if t=90 then 64 else if t=27 then 56 else if t=55 then 68 else if t=20 then 48 else if t=48 then 48 else if t=13 then 20 else if t=63 then 20 else if t=91 then 32 else if t=28 then 24 else if t=56 then 24 else if t=21 then 12 else if t=49 then 8 else 0
 | 8,3,4,(3,1,1),t=>if t=0 then -1344 else if t=1 then -840 else if t=9 then -720 else if t=2 then -480 else if t=45 then -660 else if t=10 then -400 else if t=3 then -240 else if t=18 then -320 else if t=46 then -352 else if t=11 then -192 else if t=4 then -96 else if t=54 then -272 else if t=19 then -144 else if t=47 then -156 else if t=12 then -72 else if t=5 then -24 else if t=90 then -224 else if t=27 then -96 else if t=55 then -108 else if t=20 then -48 else if t=48 then -48 else if t=13 then -16 else if t=63 then -60 else if t=91 then -72 else if t=28 then -24 else if t=56 then -24 else if t=21 then -8 else if t=49 then -4 else 0
 | 8,3,4,(4,2,0),t=>if t=0 then -224 else if t=1 then 84 else if t=2 then 180 else if t=45 then -60 else if t=10 then 120 else if t=3 then 160 else if t=18 then 60 else if t=46 then 72 else if t=11 then 120 else if t=4 then 96 else if t=54 then 12 else if t=19 then 80 else if t=47 then 84 else if t=12 then 72 else if t=5 then 36 else if t=90 then -36 else if t=27 then 40 else if t=55 then 44 else if t=20 then 48 else if t=48 then 48 else if t=13 then 24 else if t=6 then 4 else if t=63 then 4 else if t=91 then 8 else if t=28 then 24 else if t=56 then 24 else if t=21 then 12 else if t=49 then 12 else 0
 | 8,3,4,(5,0,1),t=>if t=0 then -672 else if t=1 then -420 else if t=9 then -360 else if t=2 then -240 else if t=45 then -324 else if t=10 then -200 else if t=3 then -120 else if t=18 then -160 else if t=46 then -172 else if t=11 then -96 else if t=4 then -48 else if t=54 then -132 else if t=19 then -72 else if t=47 then -76 else if t=12 then -36 else if t=5 then -12 else if t=90 then -104 else if t=27 then -48 else if t=55 then -52 else if t=20 then -24 else if t=48 then -24 else if t=13 then -8 else if t=63 then -28 else if t=91 then -32 else if t=28 then -12 else if t=56 then -12 else if t=21 then -4 else if t=49 then -4 else 0
 | 8,3,4,(6,1,0),t=>if t=0 then -448 else if t=1 then -140 else if t=9 then -160 else if t=45 then -180 else if t=10 then -16 else if t=3 then 40 else if t=18 then -32 else if t=46 then -32 else if t=11 then 28 else if t=4 then 32 else if t=54 then -48 else if t=19 then 16 else if t=47 then 16 else if t=12 then 24 else if t=5 then 12 else if t=90 then -64 else if t=27 then 4 else if t=55 then 4 else if t=20 then 16 else if t=48 then 16 else if t=13 then 8 else if t=63 then -8 else if t=91 then -8 else if t=28 then 8 else if t=56 then 8 else if t=21 then 4 else if t=49 then 4 else 0
 | 8,3,4,(8,0,0),t=>if t=0 then -140 else if t=1 then -60 else if t=9 then -60 else if t=2 then -20 else if t=45 then -60 else if t=10 then -20 else if t=3 then -4 else if t=18 then -20 else if t=46 then -20 else if t=11 then -4 else if t=54 then -20 else if t=19 then -4 else if t=47 then -4 else if t=90 then -20 else if t=27 then -4 else if t=55 then -4 else if t=63 then -4 else if t=91 then -4 else 0
 | 8,0,5,(2,3,0),t=>if t=0 then 64 else if t=1 then 36 else if t=2 then 16 else if t=3 then 4 else 0
 | 8,0,5,(3,1,1),t=>if t=0 then 128 else if t=1 then 44 else if t=9 then 20 else if t=2 then 8 else if t=10 then 4 else 0
 | 8,0,5,(4,2,0),t=>if t=0 then 80 else if t=1 then 24 else if t=2 then 4 else 0
 | 8,0,5,(5,0,1),t=>if t=0 then 32 else if t=1 then 4 else if t=9 then 4 else 0
 | 8,0,5,(6,1,0),t=>if t=0 then 32 else if t=1 then 4 else 0
 | 8,0,5,(8,0,0),t=>if t=0 then 4 else 0
 | 8,1,5,(2,3,0),t=>if t=0 then -392 else if t=1 then -224 else if t=9 then -84 else if t=2 then -96 else if t=45 then -84 else if t=10 then -36 else if t=3 then -28 else if t=46 then -36 else if t=11 then -8 else if t=4 then -4 else if t=47 then -8 else 0
 | 8,1,5,(3,1,1),t=>if t=0 then -1008 else if t=1 then -336 else if t=9 then -276 else if t=2 then -84 else if t=45 then -196 else if t=10 then -64 else if t=3 then -12 else if t=18 then -44 else if t=46 then -32 else if t=11 then -8 else if t=54 then -20 else if t=19 then -4 else 0
 | 8,1,5,(4,2,0),t=>if t=0 then -560 else if t=1 then -224 else if t=9 then -104 else if t=2 then -68 else if t=45 then -104 else if t=10 then -28 else if t=3 then -12 else if t=46 then -28 else if t=11 then -4 else if t=47 then -4 else 0
 | 8,1,5,(5,0,1),t=>if t=0 then -224 else if t=1 then -56 else if t=9 then -56 else if t=2 then -8 else if t=45 then -40 else if t=10 then -8 else if t=18 then -8 else if t=46 then -4 else if t=54 then -4 else 0
 | 8,1,5,(6,1,0),t=>if t=0 then -224 else if t=1 then -56 else if t=9 then -36 else if t=2 then -8 else if t=45 then -36 else if t=10 then -4 else if t=46 then -4 else 0
 | 8,1,5,(8,0,0),t=>if t=0 then -28 else if t=1 then -4 else if t=9 then -4 else if t=45 then -4 else 0
 | 8,2,5,(2,3,0),t=>if t=0 then -2352 else if t=1 then -1176 else if t=9 then -996 else if t=2 then -496 else if t=45 then -836 else if t=10 then -416 else if t=3 then -156 else if t=18 then -320 else if t=46 then -320 else if t=11 then -132 else if t=4 then -24 else if t=54 then -224 else if t=19 then -96 else if t=47 then -84 else if t=12 then -24 else if t=5 then 4 else if t=90 then -128 else if t=27 then -48 else if t=55 then -48 else if t=20 then -16 else if t=48 then -8 else 0
 | 8,2,5,(3,1,1),t=>if t=0 then 2744 else if t=1 then 1344 else if t=9 then 1104 else if t=2 then 564 else if t=45 then 944 else if t=10 then 444 else if t=3 then 184 else if t=18 then 324 else if t=46 then 348 else if t=11 then 136 else if t=4 then 36 else if t=54 then 232 else if t=19 then 88 else if t=47 then 88 else if t=12 then 24 else if t=90 then 140 else if t=27 then 40 else if t=55 then 44 else if t=20 then 12 else if t=48 then 8 else 0
 | 8,2,5,(4,2,0),t=>if t=0 then -1848 else if t=1 then -1008 else if t=9 then -848 else if t=2 then -468 else if t=45 then -688 else if t=10 then -388 else if t=3 then -168 else if t=18 then -296 else if t=46 then -292 else if t=11 then -136 else if t=4 then -36 else if t=54 then -200 else if t=19 then -96 else if t=47 then -88 else if t=12 then -28 else if t=90 then -104 else if t=27 then -48 else if t=55 then -48 else if t=20 then -16 else if t=48 then -12 else 0
 | 8,2,5,(5,0,1),t=>if t=0 then 1064 else if t=1 then 504 else if t=9 then 424 else if t=2 then 204 else if t=45 then 360 else if t=10 then 164 else if t=3 then 64 else if t=18 then 124 else if t=46 then 128 else if t=11 then 48 else if t=4 then 12 else if t=54 then 88 else if t=19 then 32 else if t=47 then 32 else if t=12 then 8 else if t=90 then 52 else if t=27 then 16 else if t=55 then 16 else if t=20 then 4 else if t=48 then 4 else 0
 | 8,2,5,(6,1,0),t=>if t=0 then -168 else if t=1 then -168 else if t=9 then -128 else if t=2 then -108 else if t=45 then -88 else if t=10 then -84 else if t=3 then -48 else if t=18 then -60 else if t=46 then -60 else if t=11 then -36 else if t=4 then -12 else if t=54 then -36 else if t=19 then -24 else if t=47 then -24 else if t=12 then -8 else if t=90 then -12 else if t=27 then -12 else if t=55 then -12 else if t=20 then -4 else if t=48 then -4 else 0
 | 8,2,5,(8,0,0),t=>if t=0 then 84 else if t=1 then 24 else if t=9 then 24 else if t=2 then 4 else if t=45 then 24 else if t=10 then 4 else if t=18 then 4 else if t=46 then 4 else if t=54 then 4 else if t=90 then 4 else 0
 | 8,4,5,(2,3,0),t=>if t=1 then -28 else if t=9 then -4 else if t=2 then -40 else if t=10 then -20 else if t=3 then -40 else if t=46 then -16 else if t=11 then -24 else if t=4 then -32 else if t=54 then 4 else if t=19 then -8 else if t=47 then -20 else if t=12 then -20 else if t=5 then -20 else if t=90 then 8 else if t=27 then 8 else if t=55 then -4 else if t=20 then -8 else if t=48 then -16 else if t=13 then -12 else if t=6 then -8 else if t=63 then 12 else if t=28 then 4 else if t=56 then -4 else if t=21 then -4 else if t=49 then -8 else if t=14 then -4 else 0
 | 8,4,5,(3,1,1),t=>if t=0 then 224 else if t=1 then 168 else if t=9 then 144 else if t=2 then 120 else if t=45 then 140 else if t=10 then 100 else if t=3 then 80 else if t=18 then 80 else if t=46 then 96 else if t=11 then 64 else if t=4 then 48 else if t=54 then 76 else if t=19 then 48 else if t=47 then 60 else if t=12 then 36 else if t=5 then 24 else if t=90 then 72 else if t=27 then 32 else if t=55 then 44 else if t=20 then 24 else if t=48 then 32 else if t=13 then 16 else if t=6 then 8 else if t=63 then 28 else if t=91 then 40 else if t=28 then 12 else if t=56 then 20 else if t=21 then 8 else if t=49 then 12 else if t=14 then 4 else 0
 | 8,4,5,(4,2,0),t=>if t=0 then 336 else if t=1 then 168 else if t=9 then 192 else if t=2 then 60 else if t=45 then 200 else if t=10 then 80 else if t=18 then 100 else if t=46 then 88 else if t=11 then 16 else if t=4 then -24 else if t=54 then 108 else if t=19 then 32 else if t=47 then 24 else if t=12 then -12 else if t=5 then -24 else if t=90 then 116 else if t=27 then 48 else if t=55 then 40 else if t=48 then -4 else if t=13 then -16 else if t=6 then -12 else if t=63 then 56 else if t=91 then 48 else if t=28 then 12 else if t=56 then 8 else if t=21 then -8 else if t=49 then -8 else if t=14 then -8 else 0
 | 8,4,5,(5,0,1),t=>if t=0 then 224 else if t=1 then 168 else if t=9 then 144 else if t=2 then 120 else if t=45 then 136 else if t=10 then 100 else if t=3 then 80 else if t=18 then 80 else if t=46 then 92 else if t=11 then 64 else if t=4 then 48 else if t=54 then 72 else if t=19 then 48 else if t=47 then 56 else if t=12 then 36 else if t=5 then 24 else if t=90 then 64 else if t=27 then 32 else if t=55 then 40 else if t=20 then 24 else if t=48 then 28 else if t=13 then 16 else if t=6 then 8 else if t=63 then 24 else if t=91 then 32 else if t=28 then 12 else if t=56 then 16 else if t=21 then 8 else if t=49 then 8 else if t=14 then 4 else 0
 | 8,4,5,(6,1,0),t=>if t=0 then 448 else if t=1 then 252 else if t=9 then 256 else if t=2 then 120 else if t=45 then 260 else if t=10 then 124 else if t=3 then 40 else if t=18 then 128 else if t=46 then 128 else if t=11 then 44 else if t=54 then 132 else if t=19 then 48 else if t=47 then 48 else if t=12 then 4 else if t=5 then -12 else if t=90 then 136 else if t=27 then 52 else if t=55 then 52 else if t=20 then 8 else if t=48 then 8 else if t=13 then -8 else if t=6 then -8 else if t=63 then 56 else if t=91 then 56 else if t=28 then 12 else if t=56 then 12 else if t=21 then -4 else if t=49 then -4 else if t=14 then -4 else 0
 | 8,4,5,(8,0,0),t=>if t=0 then 140 else if t=1 then 80 else if t=9 then 80 else if t=2 then 40 else if t=45 then 80 else if t=10 then 40 else if t=3 then 16 else if t=18 then 40 else if t=46 then 40 else if t=11 then 16 else if t=4 then 4 else if t=54 then 40 else if t=19 then 16 else if t=47 then 16 else if t=12 then 4 else if t=90 then 40 else if t=27 then 16 else if t=55 then 16 else if t=20 then 4 else if t=48 then 4 else if t=63 then 16 else if t=91 then 16 else if t=28 then 4 else if t=56 then 4 else 0
 | 8,0,6,(4,2,0),t=>if t=0 then 80 else if t=1 then 24 else if t=2 then 4 else 0
 | 8,0,6,(5,0,1),t=>if t=0 then 32 else if t=1 then 4 else if t=9 then 4 else 0
 | 8,0,6,(6,1,0),t=>if t=0 then 32 else if t=1 then 4 else 0
 | 8,0,6,(8,0,0),t=>if t=0 then 4 else 0
 | 8,5,6,(4,2,0),t=>if t=0 then -80 else if t=1 then -56 else if t=9 then -60 else if t=2 then -36 else if t=45 then -60 else if t=10 then -40 else if t=3 then -20 else if t=18 then -44 else if t=46 then -40 else if t=11 then -24 else if t=4 then -8 else if t=54 then -44 else if t=19 then -28 else if t=47 then -24 else if t=12 then -12 else if t=90 then -44 else if t=27 then -32 else if t=55 then -28 else if t=20 then -16 else if t=48 then -12 else if t=13 then -4 else if t=6 then 4 else if t=63 then -32 else if t=91 then -28 else if t=28 then -20 else if t=56 then -16 else if t=21 then -8 else if t=49 then -4 else if t=7 then 4 else 0
 | 8,5,6,(5,0,1),t=>if t=0 then -32 else if t=1 then -28 else if t=9 then -24 else if t=2 then -24 else if t=45 then -24 else if t=10 then -20 else if t=3 then -20 else if t=18 then -16 else if t=46 then -20 else if t=11 then -16 else if t=4 then -16 else if t=54 then -16 else if t=19 then -12 else if t=47 then -16 else if t=12 then -12 else if t=5 then -12 else if t=90 then -16 else if t=27 then -8 else if t=55 then -12 else if t=20 then -8 else if t=48 then -12 else if t=13 then -8 else if t=6 then -8 else if t=63 then -8 else if t=91 then -12 else if t=28 then -4 else if t=56 then -8 else if t=21 then -4 else if t=49 then -8 else if t=14 then -4 else if t=7 then -4 else 0
 | 8,5,6,(6,1,0),t=>if t=0 then -192 else if t=1 then -140 else if t=9 then -140 else if t=2 then -96 else if t=45 then -140 else if t=10 then -96 else if t=3 then -60 else if t=18 then -96 else if t=46 then -96 else if t=11 then -60 else if t=4 then -32 else if t=54 then -96 else if t=19 then -60 else if t=47 then -60 else if t=12 then -32 else if t=5 then -12 else if t=90 then -96 else if t=27 then -60 else if t=55 then -60 else if t=20 then -32 else if t=48 then -32 else if t=13 then -12 else if t=63 then -60 else if t=91 then -60 else if t=28 then -32 else if t=56 then -32 else if t=21 then -12 else if t=49 then -12 else if t=7 then 4 else 0
 | 8,5,6,(8,0,0),t=>if t=0 then -84 else if t=1 then -60 else if t=9 then -60 else if t=2 then -40 else if t=45 then -60 else if t=10 then -40 else if t=3 then -24 else if t=18 then -40 else if t=46 then -40 else if t=11 then -24 else if t=4 then -12 else if t=54 then -40 else if t=19 then -24 else if t=47 then -24 else if t=12 then -12 else if t=5 then -4 else if t=90 then -40 else if t=27 then -24 else if t=55 then -24 else if t=20 then -12 else if t=48 then -12 else if t=13 then -4 else if t=63 then -24 else if t=91 then -24 else if t=28 then -12 else if t=56 then -12 else if t=21 then -4 else if t=49 then -4 else 0
 | 8,0,7,(6,1,0),t=>if t=0 then 32 else if t=1 then 4 else 0
 | 8,0,7,(8,0,0),t=>if t=0 then 4 else 0
 | 8,1,7,(6,1,0),t=>if t=0 then -224 else if t=1 then -56 else if t=9 then -36 else if t=2 then -8 else if t=45 then -36 else if t=10 then -4 else if t=46 then -4 else 0
 | 8,1,7,(8,0,0),t=>if t=0 then -28 else if t=1 then -4 else if t=9 then -4 else if t=45 then -4 else 0
 | 8,3,7,(6,1,0),t=>if t=0 then 1232 else if t=1 then 840 else if t=9 then 700 else if t=2 then 520 else if t=45 then 568 else if t=10 then 424 else if t=3 then 280 else if t=18 then 320 else if t=46 then 320 else if t=11 then 220 else if t=4 then 120 else if t=54 then 216 else if t=19 then 152 else if t=47 then 144 else if t=12 then 88 else if t=5 then 32 else if t=90 then 112 else if t=27 then 76 else if t=55 then 76 else if t=20 then 48 else if t=48 then 40 else if t=13 then 20 else 0
 | 8,3,7,(8,0,0),t=>if t=0 then 532 else if t=1 then 360 else if t=9 then 300 else if t=2 then 220 else if t=45 then 244 else if t=10 then 180 else if t=3 then 116 else if t=18 then 136 else if t=46 then 136 else if t=11 then 92 else if t=4 then 48 else if t=54 then 92 else if t=19 then 64 else if t=47 then 60 else if t=12 then 36 else if t=5 then 12 else if t=90 then 48 else if t=27 then 32 else if t=55 then 32 else if t=20 then 20 else if t=48 then 16 else if t=13 then 8 else 0
 | 8,6,7,(6,1,0),t=>if t=0 then 32 else if t=1 then 28 else if t=9 then 28 else if t=2 then 24 else if t=45 then 28 else if t=10 then 24 else if t=3 then 20 else if t=18 then 24 else if t=46 then 24 else if t=11 then 20 else if t=4 then 16 else if t=54 then 24 else if t=19 then 20 else if t=47 then 20 else if t=12 then 16 else if t=5 then 12 else if t=90 then 24 else if t=27 then 20 else if t=55 then 20 else if t=20 then 16 else if t=48 then 16 else if t=13 then 12 else if t=6 then 8 else if t=63 then 20 else if t=91 then 20 else if t=28 then 16 else if t=56 then 16 else if t=21 then 12 else if t=49 then 12 else if t=14 then 8 else if t=7 then 4 else 0
 | 8,6,7,(8,0,0),t=>if t=0 then 28 else if t=1 then 24 else if t=9 then 24 else if t=2 then 20 else if t=45 then 24 else if t=10 then 20 else if t=3 then 16 else if t=18 then 20 else if t=46 then 20 else if t=11 then 16 else if t=4 then 12 else if t=54 then 20 else if t=19 then 16 else if t=47 then 16 else if t=12 then 12 else if t=5 then 8 else if t=90 then 20 else if t=27 then 16 else if t=55 then 16 else if t=20 then 12 else if t=48 then 12 else if t=13 then 8 else if t=6 then 4 else if t=63 then 16 else if t=91 then 16 else if t=28 then 12 else if t=56 then 12 else if t=21 then 8 else if t=49 then 8 else if t=14 then 4 else 0
 | 8,0,8,(8,0,0),t=>if t=0 then 4 else 0
 | 8,1,8,(8,0,0),t=>if t=0 then -28 else if t=1 then -4 else if t=9 then -4 else if t=45 then -4 else 0
 | 8,4,8,(8,0,0),t=>if t=0 then 28 else if t=1 then 24 else if t=9 then 20 else if t=2 then 20 else if t=45 then 16 else if t=10 then 16 else if t=3 then 16 else if t=18 then 12 else if t=46 then 12 else if t=11 then 12 else if t=4 then 12 else if t=54 then 8 else if t=19 then 8 else if t=47 then 8 else if t=12 then 8 else if t=5 then 8 else if t=90 then 4 else if t=27 then 4 else if t=55 then 4 else if t=20 then 4 else if t=48 then 4 else if t=13 then 4 else if t=6 then 4 else 0
 | 8,7,8,(8,0,0),t=>if t=0 then -4 else if t=1 then -4 else if t=9 then -4 else if t=2 then -4 else if t=45 then -4 else if t=10 then -4 else if t=3 then -4 else if t=18 then -4 else if t=46 then -4 else if t=11 then -4 else if t=4 then -4 else if t=54 then -4 else if t=19 then -4 else if t=47 then -4 else if t=12 then -4 else if t=5 then -4 else if t=90 then -4 else if t=27 then -4 else if t=55 then -4 else if t=20 then -4 else if t=48 then -4 else if t=13 then -4 else if t=6 then -4 else if t=63 then -4 else if t=91 then -4 else if t=28 then -4 else if t=56 then -4 else if t=21 then -4 else if t=49 then -4 else if t=14 then -4 else if t=7 then -4 else 0
 | _,_,_,_,_=>0
def c5M(u k n ajE:ℕ):Bool:=
 c6w.all fun v=>if wt v=u∧n≤size v then
  c6w.all fun x=>if wt x≤u∧u≤wt x+k∧(wt x=u→n≤size x) then
   decide (moment x (c6t (u-ajE) (c6v u k n v))=(if x=v then 4 else 0))
   else true
  else true
theorem c5Q:c5M 8 0 3 3=true :=Kq
theorem c5W:c5M 8 1 3 2=true :=Kq
theorem c6a:c5M 8 2 3 1=true :=Kq
theorem c6j:c5M 8 8 3 0=true :=Kq
theorem c5R:c5M 8 0 4 4=true :=Kq
theorem c6c:c5M 8 3 4 1=true :=Kq
theorem c5S:c5M 8 0 5 5=true :=Kq
theorem c5X:c5M 8 1 5 3=true :=Kq
theorem c6b:c5M 8 2 5 2=true :=Kq
theorem c6e:c5M 8 4 5 1=true :=Kq
theorem c5T:c5M 8 0 6 6=true :=Kq
theorem c6g:c5M 8 5 6 1=true :=Kq
theorem c5U:c5M 8 0 7 7=true :=Kq
theorem c5Y:c5M 8 1 7 4=true :=Kq
theorem c6d:c5M 8 3 7 2=true :=Kq
theorem c6h:c5M 8 6 7 1=true :=Kq
theorem c5V:c5M 8 0 8 8=true :=Kq
theorem c5Z:c5M 8 1 8 5=true :=Kq
theorem c6f:c5M 8 4 8 2=true :=Kq
theorem c6i:c5M 8 7 8 1=true :=Kq
theorem c6s{u k n r:ℕ}(hu:u=8)
  {v:Tri}(hv:wt v=u)(hn:n≤size v)(hr:c5M u k n r=true):
  ∃f:Tri→ℤ,(∀x,u-r<wt x→f x=0) ∧
   (∀x,wt x≤u→u≤wt x+k→(wt x=u→n≤size x) →
    moment x f=if x=v then 4 else 0):=by
 refine⟨c6t (u-r) (c6v u k n v),fun _ he=>if_neg (not_le.mpr he),?_⟩
 intro x hx hk hm
 have h₀:=List.all_eq_true.mp hr v (c6n (by omega))
 simp only[if_pos (And.intro hv hn)] at h₀
 have h₁:=List.all_eq_true.mp h₀ x (c6n (by omega))
 simpa only[if_pos (And.intro hx (And.intro hk hm)),decide_eq_true_eq] using h₁
end aaa.adI.c2Q
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.c2Q
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{u m t j i b:ℕ}{x y ν:Shape}{α β:k}{G H:ahI k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "Poly" => ce2.ce0.Biv k
variable{n r:ℕ}
theorem c6k[CharP k 2130706433]{h:Poly}
  {l:ℕ}(hu:u=8)(hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hm:ajj α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0)
  (hmin:∀x∈H.support,ord x=u→n≤size (pos x))
  (hr:c5M u l n r=true)(hr':r≤u)
  (hz:Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)≤l∨u≤l):
  m+r≤ν.degree+Polynomial.rootMultiplicity α
   ((Polynomial.taylor (Polynomial.C β) h).coeff j)+j:=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have h₀:wt (pos ν)=u:=(c6p ν).trans hw
 obtain⟨G,hg,hG⟩:=aHN α (aF7.mpr ⟨le_rfl,hH.le⟩)
 have hh:aGg α^(m+u)∣aHn α β (aH2 α 0 G):=by
  rw[hG,map_mul,map_pow,aGg,aHo,add_comm,pow_add]
  exact mul_dvd_mul dvd_rfl hm.divides
 have he' (r:ℕ):h.coeff r=G.coeff (ν+Finsupp.single 0 r):=by
  rw[asp hg hG _ (by rw[c6m,h₀]),c6m,h₀,Nat.sub_self,pow_zero,one_mul,he]
 have hne:h≠0:=fun ha=>hj (by rw[ha,map_zero,Polynomial.coeff_zero])
 have hn:n≤size (pos ν):=by
  have hq:=Polynomial.leadingCoeff_ne_zero.mpr hne
  rw[←Polynomial.coeff_natDegree,he] at hq
  have hw':ord (ν+Finsupp.single 0 h.natDegree)=u:=by
   rw[←c6p,c6m,h₀]
  simpa only[c6m] using hmin _ (MvPolynomial.mem_support_iff.mpr hq) hw'
 obtain⟨f,hf,hf'⟩:=c6s hu h₀ hn hr
 have h₁:=c6r (b:=z) hν h₀ he' hg hG (fun x he hk=>hf' x he (by unfold z at hk;omega)) hmin β j
 have h₂:m+u<(size (pos ν)+j)+(u-r)+(z+1):=by
  by_contra! hneg
  have hh':=c6q hf (aIZ hh) hneg
  have hp:=dvd_sub hh' h₁
  rw[sub_sub_cancel] at hp
  obtain⟨x,hx⟩:=isUnit_iff_exists_inv.mp (c6u (k:=k) (pos ν))
  have hp':=dvd_mul_of_dvd_left hp x
  rw[mul_assoc,hx,mul_one] at hp'
  exact Polynomial.pow_rootMultiplicity_not_dvd hj α hp'
 have h₃:=c6o ν
 change m+r≤ν.degree+z+j
 omega
end aaa.adI.c2Q
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.c2Q
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{u m t j i b:ℕ}{x y ν:Shape}{α β:k}{G H:ahI k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "Poly" => ce2.ce0.Biv k
variable{n r:ℕ}
open ce2.ce0 bF1.c5K
open bF1.bGQ
def c2T(n:ℕ):ℕ:=if n≤4 then 3 else 4
def c2S(n:ℕ):ℕ:=if n≤5 then n else if n=6 then 5 else 6
theorem c5N[CharP k 2130706433]{h:Poly}
  (hν:ν 0=0)(hw:ord ν=8)(hH:Raw.index H=8)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hm:ajj α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0)
  (hn:3≤n)(hn':n≤8)
  (hmin:∀x∈H.support,ord x=8→n≤size (pos x)):
  let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
  m≤ν.degree+z+j∧m+c2T n≤ν.degree+2*z+j∧2*m+c2S n≤2*(ν.degree+j)+3*z∧m+c2S n≤ν.degree+3*z+j∧3*m+n≤3*(ν.degree+j)+4*z∧m+n≤ν.degree+4*z+j:=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have liftRow {p l r:ℕ} (ht:c5M 8 l p r=true) (hp:p≤n) (hr:r≤8)
   (hx:z≤l∨8≤l):m+r≤ν.degree+z+j:=
  c6k rfl hν hw hH he hm hj (fun x h h'=>hp.trans (hmin x h h')) ht hr hx
 change m≤ν.degree+z+j∧m+c2T n≤ν.degree+2*z+j∧2*m+c2S n≤2*(ν.degree+j)+3*z∧m+c2S n≤ν.degree+3*z+j∧3*m+n≤3*(ν.degree+j)+4*z∧m+n≤ν.degree+4*z+j
 have h₀:=liftRow c6j hn Dp (by omega)
 interval_cases n
 · simp only[c2T,c2S] ;norm_num
   by_cases h0:z=0
   · have hx:=liftRow c5Q Dp Dp (by omega)
     omega
   by_cases h1:z=1
   · have hx:=liftRow c5W Dp Dp (by omega)
     omega
   by_cases h2:z=2
   · have hx:=liftRow c6a Dp Dp (by omega)
     omega
   omega
 · simp only[c2T,c2S] ;norm_num
   by_cases h0:z=0
   · have hx:=liftRow c5R Dp Dp (by omega)
     omega
   by_cases h1:z=1
   · have hx:=liftRow c5W Dp Dp (by omega)
     omega
   by_cases h2:z=2
   · have hx:=liftRow c6c Dp Dp (by omega)
     omega
   by_cases h3:z=3
   · have hx:=liftRow c6c Dp Dp (by omega)
     omega
   omega
 · simp only[c2T,c2S] ;norm_num
   by_cases h0:z=0
   · have hx:=liftRow c5S Dp Dp (by omega)
     omega
   by_cases h1:z=1
   · have hx:=liftRow c5X Dp Dp (by omega)
     omega
   by_cases h2:z=2
   · have hx:=liftRow c6b Dp Dp (by omega)
     omega
   by_cases h3:z=3
   · have hx:=liftRow c6e Dp Dp (by omega)
     omega
   by_cases h4:z=4
   · have hx:=liftRow c6e Dp Dp (by omega)
     omega
   omega
 · simp only[c2T,c2S] ;norm_num
   by_cases h0:z=0
   · have hx:=liftRow c5T Dp Dp (by omega)
     omega
   by_cases h1:z=1
   · have hx:=liftRow c5X Dp Dp (by omega)
     omega
   by_cases h2:z=2
   · have hx:=liftRow c6b Dp Dp (by omega)
     omega
   by_cases h3:z=3
   · have hx:=liftRow c6g Dp Dp (by omega)
     omega
   by_cases h4:z=4
   · have hx:=liftRow c6g Dp Dp (by omega)
     omega
   by_cases h5:z=5
   · have hx:=liftRow c6g Dp Dp (by omega)
     omega
   omega
 · simp only[c2T,c2S] ;norm_num
   by_cases h0:z=0
   · have hx:=liftRow c5U Dp Dp (by omega)
     omega
   by_cases h1:z=1
   · have hx:=liftRow c5Y Dp Dp (by omega)
     omega
   by_cases h2:z=2
   · have hx:=liftRow c6d Dp Dp (by omega)
     omega
   by_cases h3:z=3
   · have hx:=liftRow c6d Dp Dp (by omega)
     omega
   by_cases h4:z=4
   · have hx:=liftRow c6h Dp Dp (by omega)
     omega
   by_cases h5:z=5
   · have hx:=liftRow c6h Dp Dp (by omega)
     omega
   by_cases h6:z=6
   · have hx:=liftRow c6h Dp Dp (by omega)
     omega
   omega
 · simp only[c2T,c2S] ;norm_num
   by_cases h0:z=0
   · have hx:=liftRow c5V Dp Dp (by omega)
     omega
   by_cases h1:z=1
   · have hx:=liftRow c5Z Dp Dp (by omega)
     omega
   by_cases h2:z=2
   · have hx:=liftRow c6f Dp Dp (by omega)
     omega
   by_cases h3:z=3
   · have hx:=liftRow c6f Dp Dp (by omega)
     omega
   by_cases h4:z=4
   · have hx:=liftRow c6f Dp Dp (by omega)
     omega
   by_cases h5:z=5
   · have hx:=liftRow c6i Dp Dp (by omega)
     omega
   by_cases h6:z=6
   · have hx:=liftRow c6i Dp Dp (by omega)
     omega
   by_cases h7:z=7
   · have hx:=liftRow c6i Dp Dp (by omega)
     omega
   omega
theorem c2V[CharP k 2130706433]{h:Poly}
  (hν:ν 0=0)(hw:ord ν=8)(hH:Raw.index H=8)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))(hne:h≠0)
  (hm:ajj α β H m)
  (hn:3≤n)(hn':n≤8)
  (hmin:∀x∈H.support,ord x=8→n≤size (pos x)):
  m≤ν.degree+level α β 1 h∧m+c2T n≤ν.degree+level α β 2 h ∧
  2*m+c2S n≤2*ν.degree+mid α β h ∧
  m+c2S n≤ν.degree+level α β 3 h∧3*m+n≤3*ν.degree+narrow α β h ∧
  m+n≤ν.degree+level α β 4 h:=by
 refine⟨?_,?_,?_,?_,?_,?_⟩
 · obtain⟨j,hj,hh⟩:=c5L hne α β 1
   rw[hh]
   have ht:=(c5N hν hw hH he hm hj hn hn' hmin).1
   omega
 · obtain⟨j,hj,hh⟩:=c5L hne α β 2
   rw[hh]
   have ht:=(c5N hν hw hH he hm hj hn hn' hmin).2.1
   omega
 · obtain⟨j,hj,hh⟩:=c5O hne α β
   rw[hh]
   have ht:=(c5N hν hw hH he hm hj hn hn' hmin).2.2.1
   omega
 · obtain⟨j,hj,hh⟩:=c5L hne α β 3
   rw[hh]
   have ht:=(c5N hν hw hH he hm hj hn hn' hmin).2.2.2.1
   omega
 · obtain⟨j,hj,hh⟩:=c5P hne α β
   rw[hh]
   have ht:=(c5N hν hw hH he hm hj hn hn' hmin).2.2.2.2.1
   omega
 · obtain⟨j,hj,hh⟩:=c5L hne α β 4
   rw[hh]
   have ht:=(c5N hν hw hH he hm hj hn hn' hmin).2.2.2.2.2
   omega
end aaa.adI.c2Q
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.cdl
open MvPolynomial Finset abk.Geometry abk.agR aae abk.Protocol
open abk.a5m abk.a5m.Orbit Raw aeP aaq
open ProximityPrize.Benchmark bF1 bF4 abk.asb
open scoped Classical Pointwise
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{H:ahI k}{ν:Shape}{μ:I→ℕ}
 {b j q n d a r p w c:ℕ}
def minOrder(H:ahI k)(n:ℕ):=
 ∀x∈H.support,ord x=8→n≤c2Q.size (c2Q.pos x)
theorem exists_minimal(hH:H≠0)(hu:Raw.index H=8):
  ∃ν:Shape,ν 0=0∧ord ν=8∧fiber H ν≠0 ∧
   3≤ν.degree∧ν.degree≤8∧ν.degree≤H.totalDegree∧minOrder H ν.degree:=by
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (MvPolynomial.support_nonempty.mpr hH) ord
 have hw:ord x=8:=he.symm.trans hu
 let T:=H.support.filter (fun y=>ord y=8)
 obtain⟨y,hy,hmin⟩:=exists_min_image T (fun y=>c2Q.size (c2Q.pos y))
  ⟨x,mem_filter.mpr ⟨hx,hw⟩⟩
 obtain⟨hy,hv⟩:=mem_filter.mp hy
 have ht:(y.erase 0).degree=c2Q.size (c2Q.pos y):=by
  simp[adW,c2Q.size,c2Q.pos]
 refine⟨y.erase 0,Finsupp.erase_same ..,by simpa[ad8] using hv,erase_ne hy,?_⟩
 rw[ht]
 have hr:minOrder H (c2Q.size (c2Q.pos y)):=
  fun z hz ht=>hmin z (mem_filter.mpr ⟨hz,ht⟩)
 rw[ad8] at hv
 have hm:y.degree≤H.totalDegree:=MvPolynomial.le_totalDegree hy
 rw[adW] at hm
 refine⟨?_,?_,?_,hr⟩<;>simp only[c2Q.size,c2Q.pos]<;>omega
open c2Q (c2T c2S)
open cdo (norm)
def bar(b u n a r p o f g w c:ℕ):cfI:=
 ⟨norm a r p o f g,(r*c2T n+p*c2S n+o*c2S n+f*n+g*n)*262144+w*(132178*b),w,
  norm a r p o f g*n*262144+c*(b-n)⟩
def cfK(ρ:K →+* k)(fam:Family)(H:ahI k)(μ:I→ℕ)(u:ℕ)(ν:Shape):Prop:=
 ∀{d a r p o f g w c:ℕ},bGQ.Net 132178 d a r p o f g w c →
  H.totalDegree≤d+ν.degree →
  bGQ.Line (aSW ρ) (word ρ fam) 132178 a r p o f g w c (fiber H ν) →
  w*132178≤c→(bar H.totalDegree u ν.degree a r p o f g w c).cfM (altitude 132178 H) (∑i,μ i)
include E in
theorem basis(hh:H≠0)(hy:Raw.index H=8)
  (hm:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i)):
  ∃ν:Shape,3≤ν.degree∧ν.degree≤8∧ν.degree≤H.totalDegree∧cfK ρ fam H μ 8 ν:=by
 obtain⟨ν,hν,hw,hf,hn,hn',hb,hmin⟩:=exists_minimal hh hy
 refine⟨ν,hn,hn',hb,?_⟩
 intro d a r p o f g w c h hd hl hc
 have hx (i:I):=c2Q.c2V hν hw hy (c2W H ν) hf (hm i) hn hn' hmin
 have htwo:(3*c2T ν.degree+2)/3=c2T ν.degree:=by omega
 have hh:c2R (aSW ρ) (word ρ fam) μ H ν (3*c2T ν.degree):=by
  intro i
  rw[htwo]
  exact⟨(hx i).1,(hx i).2.1⟩
 have ht:=bGQ.c2U E (aTl ρ) IRSProfile.card_index h hf hd hl hc hh
  (fun i=>(hx i).2.2.1) (fun i=>(hx i).2.2.2.1)
  (fun i=>(hx i).2.2.2.2.1) (fun i=>(hx i).2.2.2.2.2)
 simpa only[bar,cfI.cfM,cdo.norm,htwo,add_assoc] using ht
end aaa.adI.cdl
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.cdl
open MvPolynomial Finset abk.Geometry abk.agR aae abk.Protocol
open abk.a5m abk.a5m.Orbit Raw aeP aaq
open ProximityPrize.Benchmark bF1 bF4 abk.asb
open scoped Classical Pointwise
open ce2.ce0
open cdo (norm)
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{H:ahI k}{ν:Shape}{μ:I→ℕ}
 {b j q n d a r p o f g w c u:ℕ}
variable{i t:ℕ}
def ceY(b u q n i j:ℕ):Prop:=
 ∀L,i≤L→ L≤j →
  ∃(d a r p o f g w c i₀ i₁:ℕ) (x:ce1),bGQ.Net 132178 d a r p o f g w c ∧
  b≤d+n∧w*132178≤c∧(0+norm a r p o f g)*(262144-178276+132178)≤c ∧
  x.check b u (1000000000000*q+1) i₀ i₁ (bar b u n a r p o f g w c)=true ∧
  i₀≤L∧L≤ i₁
theorem leaf(h:bGQ.Net 132178 d a r p o f g w c)
  (hd:b≤d+n)(hw:w*132178≤c)
  (hc:(0+norm a r p o f g)*(262144-178276+132178)≤c)
  (x:ce1)(hx:x.check b u (1000000000000*q+1) i j (bar b u n a r p o f g w c)=true):
  ceY b u q n i j:=
 fun _ hi hj=>⟨d,a,r,p,o,f,g,w,c,i,j,x,h,hd,hw,hc,hx,hi,hj⟩
theorem connect(h:ceY b u q n i t)(h':ceY b u q n (t+1) j):
  ceY b u q n i j:=by
 intro L h₀ h₁
 by_cases ht:L≤t
 · exact h L h₀ ht
 exact h' L (by omega) h₁
theorem ce3(hu:u=8)
  (hp:Quote (118040^2) b u 335 145 (1000000000000*q+1))
  (h:∀n,3≤n→n≤u→n≤b→ceY b u q n (132178*b) ((b+u)*178276+11*b)):
  ceZ b u q:=by
 subst u
 intro k E _ _ _ _ _ _ _ ρ fam F H T ha hf geo hH fit h₁ h₂
 subst b
 rw[←h₂] at hp h
 by_contra! he
 apply(not_lt_of_ge (Nat.cast_le.mpr he:((1000000000000*q+1:ℕ):ℚ)≤T.card))
 by_cases ht:(H.totalDegree+Raw.index H)*178276≤altitude 132167 H
 · exact(bF4.aTt ha hf geo fit ht).trans_lt hp.basic
 have hl:=(lt_of_not_ge ht).le
 have hwide:=(bF4.ce7 H).trans (Nat.add_le_add_right hl _)
 choose μ hm using fun i=>aIG ha (aSW ρ i) (word ρ fam i)
 obtain⟨ν,hn,hn',hb,hfull⟩:=basis (E:=E) ha.prime.ne_zero h₂ hm
 obtain⟨d,a,r,p,o,f,g,w,c,i₀,i₁,x,hn₀,hd,hw,hc,hx,hi,hj⟩:=
  h _ hn (hn'.trans_eq h₂.symm) hb _ (aFu _ ha.prime.ne_zero) hwide
 have hl₁:=(bFY.ce4 ρ fit).ce5 (aTl ρ) IRSProfile.card_index
   (by have:=hn₀.constant;unfold cdo.norm;omega:0+norm a r p o f g≤w) hc (fiber H ν)
 exact ce6 ha hf geo hH fit hl hm hx hi hj (hfull hn₀ hd hl₁ hw)
end aaa.adI.cdl
end
end
section
namespace aaa.adI.cdl
open bF1 bF4
theorem c3s:bGQ.Net 132178 2 0 2689 3656 0 0 0 16346 2160676046:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨3656,0,12690,1,by decide+kernel⟩
theorem c3t:bGQ.Net 132178 2 10000 0 0 0 0 0 10000 2160460000:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨5000,0,10000,1,by decide+kernel⟩
theorem c3x:bGQ.Net 132178 2 0 0 5000 0 0 0 15000 2160460000:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨5000,0,10000,1,by decide+kernel⟩
theorem c3y:bGQ.Net 132178 3 3869 6131 0 0 0 0 16131 2160460000:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨3869,0,12262,1,by decide+kernel⟩
 · exact⟨1607,14524,96786,5,by decide+kernel⟩
theorem c3z:bGQ.Net 132178 3 10000 0 0 0 0 0 10000 2160460000:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨5000,0,10000,1,by decide+kernel⟩
 · exact⟨2500,0,15000,1,by decide+kernel⟩
theorem c3A:bGQ.Net 132178 4 2849 4302 1424 0 0 0 15725 2160243954:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨4273,0,11452,1,by decide+kernel⟩
 · exact⟨1424,2151,17150,1,by decide+kernel⟩
 · exact⟨12819,12905,193059,9,by decide+kernel⟩
theorem c3B:bGQ.Net 132178 4 10000 0 0 0 0 0 10000 2160460000:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨5000,0,10000,1,by decide+kernel⟩
 · exact⟨2500,0,15000,1,by decide+kernel⟩
 · exact⟨5000,0,60000,3,by decide+kernel⟩
theorem c3C:bGQ.Net 132178 3 1847 0 4077 0 0 0 14078 2160676046:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨10001,0,20002,2,by decide+kernel⟩
 · exact⟨7039,0,28156,2,by decide+kernel⟩
theorem c3D:bGQ.Net 132178 2 0 0 0 0 3333 0 13332 2160243954:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨9999,0,19998,2,by decide+kernel⟩
theorem c3E:bGQ.Net 132178 5 4273 5727 0 0 0 0 15727 2160460000:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨4273,0,11454,1,by decide+kernel⟩
 · exact⟨2819,12908,94362,5,by decide+kernel⟩
 · exact⟨12819,12908,193086,9,by decide+kernel⟩
 · exact⟨1182,727,27453,1,by decide+kernel⟩
theorem c3u:bGQ.Net 132178 5 10000 0 0 0 0 0 10000 2160460000:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨5000,0,10000,1,by decide+kernel⟩
 · exact⟨2500,0,15000,1,by decide+kernel⟩
 · exact⟨5000,0,60000,3,by decide+kernel⟩
 · exact⟨1250,0,25000,1,by decide+kernel⟩
theorem c3v:bGQ.Net 132178 4 2581 0 3709 0 0 0 13708 2160243954:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨9999,0,19998,2,by decide+kernel⟩
 · exact⟨3427,0,13708,1,by decide+kernel⟩
 · exact⟨6854,0,57413,3,by decide+kernel⟩
theorem c3w:bGQ.Net 132178 3 0 0 2230 0 1847 0 14078 2160676046:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨10001,0,20002,2,by decide+kernel⟩
 · exact⟨7039,0,28156,2,by decide+kernel⟩
private theorem c3F:ceY 3 8 2913 3 (132178*3) ((3+8)*178276+11*3):=
 leaf c3s Dp Dp Dp ⟨1472,456,1101,2136173240,52117471900⟩ Kq
private theorem c2X:ceY 3 8 2913 3 (132178*3) ((3+8)*178276+11*3):=c3F
theorem cex:ceZ 3 8 2913:=by
 refine ce3 Dp Kq ?_
 intro n h₁ h₂ h₃
 change 3≤n at h₁
 have ht:n≤3:=by omega
 clear h₂ h₃
 interval_cases n
 · exact c2X
private theorem c3G:ceY 4 8 3033 3 (132178*4) 1997444:=
 leaf c3s Dp Dp Dp ⟨1472,475,1100,2478555787,54472780111⟩ Kq
private theorem c3H:ceY 4 8 3033 3 1997445 ((4+8)*178276+11*4):=
 leaf c3t Dp Dp Dp ⟨1472,456,1101,1746050962,56924239721⟩ Kq
private theorem c2Y:ceY 4 8 3033 3 (132178*4) ((4+8)*178276+11*4):=(connect c3G c3H)
private theorem c3I:ceY 4 8 3033 4 (132178*4) ((4+8)*178276+11*4):=
 leaf c3s Dp Dp Dp ⟨1472,456,1101,2128204859,52338392957⟩ Kq
private theorem c2Z:ceY 4 8 3033 4 (132178*4) ((4+8)*178276+11*4):=c3I
theorem ceA:ceZ 4 8 3033:=by
 refine ce3 Dp Kq ?_
 intro n h₁ h₂ h₃
 change 3≤n at h₁
 have ht:n≤4:=by omega
 clear h₂ h₃
 interval_cases n
 · exact c2Y
 · exact c2Z
private theorem c3J:ceY 5 8 3060 3 (132178*5) 1998749:=
 leaf c3s Dp Dp Dp ⟨1472,456,1099,2256193762,50513775095⟩ Kq
private theorem c3K:ceY 5 8 3060 3 1998750 ((5+8)*178276+11*5):=
 leaf c3t Dp Dp Dp ⟨1472,456,1101,1962191212,54627282634⟩ Kq
private theorem c3a:ceY 5 8 3060 3 (132178*5) ((5+8)*178276+11*5):=(connect c3J c3K)
private theorem c3L:ceY 5 8 3060 4 (132178*5) ((5+8)*178276+11*5):=
 leaf c3x Dp Dp Dp ⟨1472,456,1101,2207301536,51440848422⟩ Kq
private theorem c3b:ceY 5 8 3060 4 (132178*5) ((5+8)*178276+11*5):=c3L
private theorem c3M:ceY 5 8 3060 5 (132178*5) ((5+8)*178276+11*5):=
 leaf c3s Dp Dp Dp ⟨1472,456,1101,2127398896,52479582742⟩ Kq
private theorem c3c:ceY 5 8 3060 5 (132178*5) ((5+8)*178276+11*5):=c3M
theorem ceD:ceZ 5 8 3060:=by
 refine ce3 Dp Kq ?_
 intro n h₁ h₂ h₃
 change 3≤n at h₁
 have ht:n≤5:=by omega
 clear h₂ h₃
 interval_cases n
 · exact c3a
 · exact c3b
 · exact c3c
private theorem c3N:ceY 6 8 3133 3 (132178*6) 2048884:=
 leaf c3y Dp Dp Dp ⟨1472,456,1099,2256406950,50511542660⟩ Kq
private theorem c3O:ceY 6 8 3133 3 2048885 ((6+8)*178276+11*6):=
 leaf c3z Dp Dp Dp ⟨1472,456,1101,2059326288,53561560883⟩ Kq
private theorem c3d:ceY 6 8 3133 3 (132178*6) ((6+8)*178276+11*6):=(connect c3N c3O)
private theorem c3P:ceY 6 8 3133 4 (132178*6) ((6+8)*178276+11*6):=
 leaf c3x Dp Dp Dp ⟨1472,456,1101,2205252487,51518594097⟩ Kq
private theorem c3e:ceY 6 8 3133 4 (132178*6) ((6+8)*178276+11*6):=c3P
private theorem c3Q:ceY 6 8 3133 5 (132178*6) ((6+8)*178276+11*6):=
 leaf c3s Dp Dp Dp ⟨1472,456,1101,2124671086,52646733711⟩ Kq
private theorem c3f:ceY 6 8 3133 5 (132178*6) ((6+8)*178276+11*6):=c3Q
private theorem c3R:ceY 6 8 3133 6 (132178*6) ((6+8)*178276+11*6):=
 leaf c3s Dp Dp Dp ⟨1472,456,1101,2125164082,52639831767⟩ Kq
private theorem c3g:ceY 6 8 3133 6 (132178*6) ((6+8)*178276+11*6):=c3R
theorem ceH:ceZ 6 8 3133:=by
 refine ce3 Dp Kq ?_
 intro n h₁ h₂ h₃
 change 3≤n at h₁
 have ht:n≤6:=by omega
 clear h₂ h₃
 interval_cases n
 · exact c3d
 · exact c3e
 · exact c3f
 · exact c3g
private theorem c3S:ceY 7 8 3206 3 (132178*7) 2111961:=
 leaf c3A Dp Dp Dp ⟨1472,456,1099,2255201140,50525965955⟩ Kq
private theorem c3T:ceY 7 8 3206 3 2111962 ((7+8)*178276+11*7):=
 leaf c3B Dp Dp Dp ⟨1472,456,1102,2126151436,52905968731⟩ Kq
private theorem c3h:ceY 7 8 3206 3 (132178*7) ((7+8)*178276+11*7):=(connect c3S c3T)
private theorem c3U:ceY 7 8 3206 4 (132178*7) ((7+8)*178276+11*7):=
 leaf c3C Dp Dp Dp ⟨1472,456,1102,2264676948,50846670854⟩ Kq
private theorem c3i:ceY 7 8 3206 4 (132178*7) ((7+8)*178276+11*7):=c3U
private theorem c3V:ceY 7 8 3206 5 (132178*7) ((7+8)*178276+11*7):=
 leaf c3s Dp Dp Dp ⟨1472,456,1102,2125219711,52919944606⟩ Kq
private theorem c3j:ceY 7 8 3206 5 (132178*7) ((7+8)*178276+11*7):=c3V
private theorem c3W:ceY 7 8 3206 6 (132178*7) ((7+8)*178276+11*7):=
 leaf c3D Dp Dp Dp ⟨1472,456,1102,2306887887,50687721061⟩ Kq
private theorem c3k:ceY 7 8 3206 6 (132178*7) ((7+8)*178276+11*7):=c3W
private theorem c3X:ceY 7 8 3206 7 (132178*7) ((7+8)*178276+11*7):=
 leaf c3x Dp Dp Dp ⟨1472,456,1102,2200510946,51790576081⟩ Kq
private theorem c3l:ceY 7 8 3206 7 (132178*7) ((7+8)*178276+11*7):=c3X
theorem ceL:ceZ 7 8 3206:=by
 refine ce3 Dp Kq ?_
 intro n h₁ h₂ h₃
 change 3≤n at h₁
 have ht:n≤7:=by omega
 clear h₂ h₃
 interval_cases n
 · exact c3h
 · exact c3i
 · exact c3j
 · exact c3k
 · exact c3l
private theorem c3Y:ceY 8 8 3280 3 (132178*8) 2062221:=
 leaf c3E Dp Dp Dp ⟨1472,456,1098,2253671101,50400225057⟩ Kq
private theorem c3Z:ceY 8 8 3280 3 2062222 ((8+8)*178276+11*8):=
 leaf c3u Dp Dp Dp ⟨1472,456,1102,2212636143,51649865908⟩ Kq
private theorem c3m:ceY 8 8 3280 3 (132178*8) ((8+8)*178276+11*8):=(connect c3Y c3Z)
private theorem c4a:ceY 8 8 3280 4 (132178*8) ((8+8)*178276+11*8):=
 leaf c3v Dp Dp Dp ⟨1472,456,1102,2288723857,50691717754⟩ Kq
private theorem c3n:ceY 8 8 3280 4 (132178*8) ((8+8)*178276+11*8):=c4a
private theorem c4b:ceY 8 8 3280 5 (132178*8) ((8+8)*178276+11*8):=
 leaf c3w Dp Dp Dp ⟨1472,456,1102,2258735271,50919897742⟩ Kq
private theorem c3o:ceY 8 8 3280 5 (132178*8) ((8+8)*178276+11*8):=c4b
private theorem c4c:ceY 8 8 3280 6 (132178*8) ((8+8)*178276+11*8):=
 leaf c3D Dp Dp Dp ⟨1472,456,1102,2304585629,50688040094⟩ Kq
private theorem c3p:ceY 8 8 3280 6 (132178*8) ((8+8)*178276+11*8):=c4c
private theorem c4d:ceY 8 8 3280 7 (132178*8) ((8+8)*178276+11*8):=
 leaf c3x Dp Dp Dp ⟨1472,456,1102,2198386135,51877866036⟩ Kq
private theorem c3q:ceY 8 8 3280 7 (132178*8) ((8+8)*178276+11*8):=c4d
private theorem c4e:ceY 8 8 3280 8 (132178*8) ((8+8)*178276+11*8):=
 leaf c3D Dp Dp Dp ⟨1472,456,1102,2298552311,50688040094⟩ Kq
private theorem c3r:ceY 8 8 3280 8 (132178*8) ((8+8)*178276+11*8):=c4e
theorem ceQ:ceZ 8 8 3280:=by
 refine ce3 Dp Kq ?_
 intro n h₁ h₂ h₃
 change 3≤n at h₁
 have ht:n≤8:=by omega
 clear h₂ h₃
 interval_cases n
 · exact c3m
 · exact c3n
 · exact c3o
 · exact c3p
 · exact c3q
 · exact c3r
end aaa.adI.cdl
end
section
namespace aaa.adI.cdl
open bF1 bF4
theorem c4D:bGQ.Net 132178 6 1875 4166 0 0 1319 0 15483 2160027908:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨4513,0,10970,1,by decide+kernel⟩
 · exact⟨1319,2083,17358,1,by decide+kernel⟩
 · exact⟨13539,11942,188712,9,by decide+kernel⟩
 · exact⟨4027,1458,78248,3,by decide+kernel⟩
 · exact⟨29022,8401,623208,22,by decide+kernel⟩
theorem c4E:bGQ.Net 132178 6 10000 0 0 0 0 0 10000 2160460000:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨5000,0,10000,1,by decide+kernel⟩
 · exact⟨2500,0,15000,1,by decide+kernel⟩
 · exact⟨5000,0,60000,3,by decide+kernel⟩
 · exact⟨1250,0,25000,1,by decide+kernel⟩
 · exact⟨1000,0,30000,1,by decide+kernel⟩
theorem c4P:bGQ.Net 132178 5 602 0 1730 0 1980 0 13712 2160892092:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨5001,0,10002,1,by decide+kernel⟩
 · exact⟨3428,0,13712,1,by decide+kernel⟩
 · exact⟨6856,0,57430,3,by decide+kernel⟩
 · exact⟨1667,0,24403,1,by decide+kernel⟩
theorem c4X:bGQ.Net 132178 4 2581 0 3709 0 0 0 13708 2160243954:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨9999,0,19998,2,by decide+kernel⟩
 · exact⟨3427,0,13708,1,by decide+kernel⟩
 · exact⟨6854,0,57413,3,by decide+kernel⟩
theorem c4Y:bGQ.Net 132178 3 0 3149 0 0 2284 0 15435 2160676046:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨4568,0,10866,1,by decide+kernel⟩
 · exact⟨4568,3149,30868,2,by decide+kernel⟩
theorem c4Z:bGQ.Net 132178 2 0 0 5000 0 0 0 15000 2160460000:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨5000,0,10000,1,by decide+kernel⟩
theorem c5a:bGQ.Net 132178 2 0 0 0 0 3333 0 13332 2160243954:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨9999,0,19998,2,by decide+kernel⟩
theorem c5b:bGQ.Net 132178 7 1875 4166 0 0 1319 0 15483 2160027908:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨4513,0,10970,1,by decide+kernel⟩
 · exact⟨1319,2083,17358,1,by decide+kernel⟩
 · exact⟨13539,11942,188712,9,by decide+kernel⟩
 · exact⟨4027,1458,78248,3,by decide+kernel⟩
 · exact⟨29022,8401,623208,22,by decide+kernel⟩
 · exact⟨4999,0,124418,4,by decide+kernel⟩
theorem c5c:bGQ.Net 132178 7 10000 0 0 0 0 0 10000 2160460000:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨5000,0,10000,1,by decide+kernel⟩
 · exact⟨2500,0,15000,1,by decide+kernel⟩
 · exact⟨5000,0,60000,3,by decide+kernel⟩
 · exact⟨1250,0,25000,1,by decide+kernel⟩
 · exact⟨1000,0,30000,1,by decide+kernel⟩
 · exact⟨2500,0,105000,3,by decide+kernel⟩
theorem c5d:bGQ.Net 132178 6 879 1306 1734 0 1449 0 14489 2160460000:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨5000,0,10000,1,by decide+kernel⟩
 · exact⟨9549,1757,41306,3,by decide+kernel⟩
 · exact⟨14489,0,110120,6,by decide+kernel⟩
 · exact⟨5000,0,73016,3,by decide+kernel⟩
 · exact⟨14489,0,275298,10,by decide+kernel⟩
theorem c4F:bGQ.Net 132178 5 602 2268 1065 0 1667 0 15002 2160676046:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨10001,0,20002,2,by decide+kernel⟩
 · exact⟨2732,1134,14538,1,by decide+kernel⟩
 · exact⟨10001,0,70932,4,by decide+kernel⟩
 · exact⟨10001,0,146403,6,by decide+kernel⟩
theorem c4G:bGQ.Net 132178 4 576 0 0 0 3141 0 13140 2160243954:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨9999,0,19998,2,by decide+kernel⟩
 · exact⟨3141,0,13716,1,by decide+kernel⟩
 · exact⟨2190,0,19710,1,by decide+kernel⟩
theorem c4H:bGQ.Net 132178 3 0 0 2230 0 1847 0 14078 2160676046:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨10001,0,20002,2,by decide+kernel⟩
 · exact⟨7039,0,28156,2,by decide+kernel⟩
theorem c4I:bGQ.Net 132178 8 4514 5486 0 0 0 0 15486 2160460000:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨4514,0,10972,1,by decide+kernel⟩
 · exact⟨3542,11944,92916,5,by decide+kernel⟩
 · exact⟨13542,11944,188748,9,by decide+kernel⟩
 · exact⟨4028,1458,78262,3,by decide+kernel⟩
 · exact⟨14514,4201,311664,11,by decide+kernel⟩
 · exact⟨1250,0,30972,1,by decide+kernel⟩
 · exact⟨4271,1215,202356,5,by decide+kernel⟩
theorem c4J:bGQ.Net 132178 8 10000 0 0 0 0 0 10000 2160460000:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨5000,0,10000,1,by decide+kernel⟩
 · exact⟨2500,0,15000,1,by decide+kernel⟩
 · exact⟨5000,0,60000,3,by decide+kernel⟩
 · exact⟨1250,0,25000,1,by decide+kernel⟩
 · exact⟨1000,0,30000,1,by decide+kernel⟩
 · exact⟨2500,0,105000,3,by decide+kernel⟩
 · exact⟨5000,0,280000,7,by decide+kernel⟩
theorem c4K:bGQ.Net 132178 7 978 1306 1833 0 1350 0 14489 2160460000:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨5000,0,10000,1,by decide+kernel⟩
 · exact⟨9549,1757,41306,3,by decide+kernel⟩
 · exact⟨14489,0,110120,6,by decide+kernel⟩
 · exact⟨5000,0,73016,3,by decide+kernel⟩
 · exact⟨14489,0,275297,10,by decide+kernel⟩
 · exact⟨14489,0,385418,12,by decide+kernel⟩
theorem c4L:bGQ.Net 132178 7 794 0 1921 0 1788 0 13709 2160460000:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨5000,0,10000,1,by decide+kernel⟩
 · exact⟨13709,0,54836,4,by decide+kernel⟩
 · exact⟨13709,0,114836,6,by decide+kernel⟩
 · exact⟨5000,0,72618,3,by decide+kernel⟩
 · exact⟨1250,0,30456,1,by decide+kernel⟩
 · exact⟨13709,0,401927,12,by decide+kernel⟩
theorem c4M:bGQ.Net 132178 5 0 3333 0 0 2222 0 15554 2191687476:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨4444,0,11110,1,by decide+kernel⟩
 · exact⟨4444,3333,31108,2,by decide+kernel⟩
 · exact⟨6666,1111,56661,3,by decide+kernel⟩
 · exact⟨3333,0,49995,2,by decide+kernel⟩
theorem c4N:bGQ.Net 132178 5 602 0 602 0 2732 0 13336 2160892092:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨5001,0,10002,1,by decide+kernel⟩
 · exact⟨3334,0,13336,1,by decide+kernel⟩
 · exact⟨6668,0,58206,3,by decide+kernel⟩
 · exact⟨1667,0,24403,1,by decide+kernel⟩
theorem c4O:bGQ.Net 132178 4 0 0 5000 0 0 0 15000 2302055000:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨5000,0,10000,1,by decide+kernel⟩
 · exact⟨3750,0,15000,1,by decide+kernel⟩
 · exact⟨2500,0,20000,1,by decide+kernel⟩
theorem c4Q:bGQ.Net 132178 3 0 0 0 0 3333 0 13332 2160243954:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨9999,0,19998,2,by decide+kernel⟩
 · exact⟨3333,0,13332,1,by decide+kernel⟩
theorem c4R:bGQ.Net 132178 9 4514 5486 0 0 0 0 15486 2160460000:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨4514,0,10972,1,by decide+kernel⟩
 · exact⟨3542,11944,92916,5,by decide+kernel⟩
 · exact⟨13542,11944,188748,9,by decide+kernel⟩
 · exact⟨4028,1458,78262,3,by decide+kernel⟩
 · exact⟨14514,4201,311664,11,by decide+kernel⟩
 · exact⟨1250,0,30972,1,by decide+kernel⟩
 · exact⟨4271,1215,202356,5,by decide+kernel⟩
 · exact⟨7743,0,309687,8,by decide+kernel⟩
theorem c4S:bGQ.Net 132178 9 10000 0 0 0 0 0 10000 2160460000:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨5000,0,10000,1,by decide+kernel⟩
 · exact⟨2500,0,15000,1,by decide+kernel⟩
 · exact⟨5000,0,60000,3,by decide+kernel⟩
 · exact⟨1250,0,25000,1,by decide+kernel⟩
 · exact⟨1000,0,30000,1,by decide+kernel⟩
 · exact⟨2500,0,105000,3,by decide+kernel⟩
 · exact⟨5000,0,280000,7,by decide+kernel⟩
 · exact⟨625,0,45000,1,by decide+kernel⟩
theorem c4T:bGQ.Net 132178 8 979 1306 1834 0 1349 0 14489 2160460000:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨5000,0,10000,1,by decide+kernel⟩
 · exact⟨9549,1757,41306,3,by decide+kernel⟩
 · exact⟨14489,0,110120,6,by decide+kernel⟩
 · exact⟨5000,0,73016,3,by decide+kernel⟩
 · exact⟨14489,0,275297,10,by decide+kernel⟩
 · exact⟨14489,0,385406,12,by decide+kernel⟩
 · exact⟨14489,0,513521,14,by decide+kernel⟩
theorem c4U:bGQ.Net 132178 8 949 0 2077 0 1632 0 13708 2160243954:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨9999,0,19998,2,by decide+kernel⟩
 · exact⟨3427,0,13708,1,by decide+kernel⟩
 · exact⟨6854,0,57413,3,by decide+kernel⟩
 · exact⟨3333,0,48166,2,by decide+kernel⟩
 · exact⟨9999,0,242383,8,by decide+kernel⟩
 · exact⟨3427,0,100006,3,by decide+kernel⟩
 · exact⟨6854,0,267928,7,by decide+kernel⟩
theorem c4V:bGQ.Net 132178 6 0 1429 0 0 2857 0 14286 2192442230:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨5000,0,10000,1,by decide+kernel⟩
 · exact⟨5714,1429,28572,2,by decide+kernel⟩
 · exact⟨2381,0,18571,1,by decide+kernel⟩
 · exact⟨5000,0,75000,3,by decide+kernel⟩
 · exact⟨7143,0,142856,5,by decide+kernel⟩
theorem c4W:bGQ.Net 132178 5 0 0 1990 0 2007 0 13998 2192125858:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨10001,0,20002,2,by decide+kernel⟩
 · exact⟨6999,0,27996,2,by decide+kernel⟩
 · exact⟨2333,0,19333,1,by decide+kernel⟩
 · exact⟨10001,0,150015,6,by decide+kernel⟩
private theorem c5D:ceY 9 8 3353 3 (132178*9) 2021432:=
 leaf c4D Dp Dp Dp ⟨1472,456,1097,2251822206,50279124824⟩ Kq
private theorem c5E:ceY 9 8 3353 3 2021433 ((9+8)*178276+11*9):=
 leaf c4E Dp Dp Dp ⟨1472,456,1102,2260519219,50896871485⟩ Kq
private theorem c4x:ceY 9 8 3353 3 (132178*9) ((9+8)*178276+11*9):=(connect c5D c5E)
private theorem c5F:ceY 9 8 3353 4 (132178*9) ((9+8)*178276+11*9):=
 leaf c4P Dp Dp Dp ⟨1472,456,1102,2278014579,50733063153⟩ Kq
private theorem c4y:ceY 9 8 3353 4 (132178*9) ((9+8)*178276+11*9):=c5F
private theorem c5G:ceY 9 8 3353 5 (132178*9) ((9+8)*178276+11*9):=
 leaf c4X Dp Dp Dp ⟨1472,456,1102,2282977889,50708485625⟩ Kq
private theorem c4z:ceY 9 8 3353 5 (132178*9) ((9+8)*178276+11*9):=c5G
private theorem c5H:ceY 9 8 3353 6 (132178*9) ((9+8)*178276+11*9):=
 leaf c4Y Dp Dp Dp ⟨1472,456,1102,2229016610,51410009151⟩ Kq
private theorem c4A:ceY 9 8 3353 6 (132178*9) ((9+8)*178276+11*9):=c5H
private theorem c5I:ceY 9 8 3353 7 (132178*9) ((9+8)*178276+11*9):=
 leaf c4Z Dp Dp Dp ⟨1472,456,1102,2197620880,51943736561⟩ Kq
private theorem c4B:ceY 9 8 3353 7 (132178*9) ((9+8)*178276+11*9):=c5I
private theorem c5J:ceY 9 8 3353 8 (132178*9) ((9+8)*178276+11*9):=
 leaf c5a Dp Dp Dp ⟨1472,456,1102,2295724683,50688373801⟩ Kq
private theorem c4C:ceY 9 8 3353 8 (132178*9) ((9+8)*178276+11*9):=c5J
theorem ceV:ceZ 9 8 3353:=by
 refine ce3 Dp Kq ?_
 intro n h₁ h₂ h₃
 change 3≤n at h₁
 have ht:n≤8:=by omega
 clear h₂ h₃
 interval_cases n
 · exact c4x
 · exact c4y
 · exact c4z
 · exact c4A
 · exact c4B
 · exact c4C
private theorem c5e:ceY 10 8 3724 3 (132178*10) 2218887:=
 leaf c5b Dp Dp Dp ⟨1472,515,1097,3149162174,60368696847⟩ Kq
private theorem c5f:ceY 10 8 3724 3 2218888 ((10+8)*178276+11*10):=
 leaf c5c Dp Dp Dp ⟨1600,496,1197,3209319983,70693270717⟩ Kq
private theorem c4f:ceY 10 8 3724 3 (132178*10) ((10+8)*178276+11*10):=(connect c5e c5f)
private theorem c5g:ceY 10 8 3724 4 (132178*10) 2748732:=
 leaf c5d Dp Dp Dp ⟨1600,496,1195,3152818475,70805309772⟩ Kq
private theorem c5h:ceY 10 8 3724 4 2748733 ((10+8)*178276+11*10):=
 leaf c4E Dp Dp Dp ⟨1600,496,1197,3209319983,70693270717⟩ Kq
private theorem c4g:ceY 10 8 3724 4 (132178*10) ((10+8)*178276+11*10):=(connect c5g c5h)
private theorem c5i:ceY 10 8 3724 5 (132178*10) ((10+8)*178276+11*10):=
 leaf c4F Dp Dp Dp ⟨1600,496,1197,3089607743,72345952876⟩ Kq
private theorem c4h:ceY 10 8 3724 5 (132178*10) ((10+8)*178276+11*10):=c5i
private theorem c5j:ceY 10 8 3724 6 (132178*10) ((10+8)*178276+11*10):=
 leaf c4G Dp Dp Dp ⟨1600,496,1197,3186660391,70783007263⟩ Kq
private theorem c4i:ceY 10 8 3724 6 (132178*10) ((10+8)*178276+11*10):=c5j
private theorem c5k:ceY 10 8 3724 7 (132178*10) ((10+8)*178276+11*10):=
 leaf c4H Dp Dp Dp ⟨1600,496,1197,3209319983,70693270717⟩ Kq
private theorem c4j:ceY 10 8 3724 7 (132178*10) ((10+8)*178276+11*10):=c5k
private theorem c5l:ceY 10 8 3724 8 (132178*10) ((10+8)*178276+11*10):=
 leaf c5a Dp Dp Dp ⟨1600,496,1197,3209319983,70693270717⟩ Kq
private theorem c4k:ceY 10 8 3724 8 (132178*10) ((10+8)*178276+11*10):=c5l
theorem cdx:ceZ 10 8 3724:=by
 refine ce3 Dp Kq ?_
 intro n h₁ h₂ h₃
 change 3≤n at h₁
 have ht:n≤8:=by omega
 clear h₂ h₃
 interval_cases n
 · exact c4f
 · exact c4g
 · exact c4h
 · exact c4i
 · exact c4j
 · exact c4k
private theorem c5m:ceY 11 8 4270 3 (132178*11) 2295582:=
 leaf c4I Dp Dp Dp ⟨1472,574,1097,4226027779,70772292504⟩ Kq
private theorem c5n:ceY 11 8 4270 3 2295583 ((11+8)*178276+11*11):=
 leaf c4J Dp Dp Dp ⟨1600,560,1198,4437218593,85298882448⟩ Kq
private theorem c4l:ceY 11 8 4270 3 (132178*11) ((11+8)*178276+11*11):=(connect c5m c5n)
private theorem c5o:ceY 11 8 4270 4 (132178*11) 2612654:=
 leaf c4K Dp Dp Dp ⟨1600,528,1193,3746801669,77431175687⟩ Kq
private theorem c5p:ceY 11 8 4270 4 2612655 ((11+8)*178276+11*11):=
 leaf c4L Dp Dp Dp ⟨1600,496,1198,3158103826,71320481042⟩ Kq
private theorem c4m:ceY 11 8 4270 4 (132178*11) ((11+8)*178276+11*11):=(connect c5o c5p)
private theorem c5q:ceY 11 8 4270 5 (132178*11) ((11+8)*178276+11*11):=
 leaf c5d Dp Dp Dp ⟨1600,496,1198,3140796130,71643392847⟩ Kq
private theorem c4n:ceY 11 8 4270 5 (132178*11) ((11+8)*178276+11*11):=c5q
private theorem c5r:ceY 11 8 4270 6 (132178*11) 2674634:=
 leaf c4M Dp Dp Dp ⟨1600,496,1194,3150671685,70641471414⟩ Kq
private theorem c5s:ceY 11 8 4270 6 2674635 ((11+8)*178276+11*11):=
 leaf c4N Dp Dp Dp ⟨1600,496,1198,3153493316,71402146313⟩ Kq
private theorem c4o:ceY 11 8 4270 6 (132178*11) ((11+8)*178276+11*11):=(connect c5r c5s)
private theorem c5t:ceY 11 8 4270 7 (132178*11) ((11+8)*178276+11*11):=
 leaf c4O Dp Dp Dp ⟨1600,496,1198,3186338943,70958691766⟩ Kq
private theorem c4p:ceY 11 8 4270 7 (132178*11) ((11+8)*178276+11*11):=c5t
private theorem c5u:ceY 11 8 4270 8 (132178*11) ((11+8)*178276+11*11):=
 leaf c4Q Dp Dp Dp ⟨1600,496,1198,3212578264,70840590890⟩ Kq
private theorem c4q:ceY 11 8 4270 8 (132178*11) ((11+8)*178276+11*11):=c5u
theorem cdC:ceZ 11 8 4270:=by
 refine ce3 Dp Kq ?_
 intro n h₁ h₂ h₃
 change 3≤n at h₁
 have ht:n≤8:=by omega
 clear h₂ h₃
 interval_cases n
 · exact c4l
 · exact c4m
 · exact c4n
 · exact c4o
 · exact c4p
 · exact c4q
private theorem c5v:ceY 12 8 8674 3 (132178*12) 2375006:=
 leaf c4R Dp Dp Dp ⟨2392,1076,1778,43361095764,600039065684⟩ Kq
private theorem c5w:ceY 12 8 8674 3 2375007 ((12+8)*178276+11*12):=
 leaf c4S Dp Dp Dp ⟨2600,1170,1939,60945668226,844745349629⟩ Kq
private theorem c4r:ceY 12 8 8674 3 (132178*12) ((12+8)*178276+11*12):=(connect c5v c5w)
private theorem c5x:ceY 12 8 8674 4 (132178*12) 2231665:=
 leaf c4T Dp Dp Dp ⟨1600,560,1190,4405862835,83797680191⟩ Kq
private theorem c5y:ceY 12 8 8674 4 2231666 ((12+8)*178276+11*12):=
 leaf c4U Dp Dp Dp ⟨1600,560,1198,4439244898,85275351415⟩ Kq
private theorem c4s:ceY 12 8 8674 4 (132178*12) ((12+8)*178276+11*12):=(connect c5x c5y)
private theorem c5z:ceY 12 8 8674 5 (132178*12) ((12+8)*178276+11*12):=
 leaf c4K Dp Dp Dp ⟨1600,496,1198,3134700718,71774929582⟩ Kq
private theorem c4t:ceY 12 8 8674 5 (132178*12) ((12+8)*178276+11*12):=c5z
private theorem c5A:ceY 12 8 8674 6 (132178*12) ((12+8)*178276+11*12):=
 leaf c4V Dp Dp Dp ⟨1600,496,1198,3189604065,70932951578⟩ Kq
private theorem c4u:ceY 12 8 8674 6 (132178*12) ((12+8)*178276+11*12):=c5A
private theorem c5B:ceY 12 8 8674 7 (132178*12) ((12+8)*178276+11*12):=
 leaf c4W Dp Dp Dp ⟨1600,496,1198,3212557439,70841121615⟩ Kq
private theorem c4v:ceY 12 8 8674 7 (132178*12) ((12+8)*178276+11*12):=c5B
private theorem c5C:ceY 12 8 8674 8 (132178*12) ((12+8)*178276+11*12):=
 leaf c4G Dp Dp Dp ⟨1600,496,1198,3212557439,70841121615⟩ Kq
private theorem c4w:ceY 12 8 8674 8 (132178*12) ((12+8)*178276+11*12):=c5C
theorem cdH:ceZ 12 8 8674:=by
 refine ce3 Dp Kq ?_
 intro n h₁ h₂ h₃
 change 3≤n at h₁
 have ht:n≤8:=by omega
 clear h₂ h₃
 interval_cases n
 · exact c4r
 · exact c4s
 · exact c4t
 · exact c4u
 · exact c4v
 · exact c4w
end aaa.adI.cdl
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset abk.Geometry abk.agR aae abk.Protocol
open abk.a5m abk.a5m.Orbit Raw aeP aaq
open ProximityPrize.Benchmark bF1 bF4 bFY abk.asb
open aap aap.bF8 aab Plane aaf
open scoped Classical Pointwise
namespace cdl
open bGP (aj0 Low cfs cfY cfP cfZ)
open ce2.ce0 bF2
variable{k:Type} [Field k][CharP k 2130706433]{ρ:K →+* k}{fam:Family}{H:ahI k}
 {b u W d i j n a r p o f g w c L h t m s:ℕ}
structure af2 where
 dim:ℕ
 a:ℕ
 r:ℕ
 p:ℕ
 o:ℕ
 f:ℕ
 g:ℕ
 w:ℕ
 c:ℕ
namespace af2
variable{v:af2}
structure Valid(b n:ℕ) (v:af2):Prop where
 net:bGQ.Net 132178 v.dim v.a v.r v.p v.o v.f v.g v.w v.c
 fits:b≤v.dim+n
 scale:cdo.norm v.a v.r v.p v.o v.f v.g=10000
 height:v.w*132178≤v.c
def Cap(ρ:K →+* k)(fam:Family)(P:ce2.ce0.Biv k)(v:af2):Prop:=
 cfL (aSW ρ) (word ρ fam) 132178 0 10000 v.w v.c P
def base(b u n:ℕ)(v:af2):=bar b u n v.a v.r v.p v.o v.f v.g v.w v.c
def rule(b u n c w:ℕ)(v:af2):Rule:=
 ⟨10000,(v.base b u n).h,(v.base b u n).f,(v.base b u n).g,c,w⟩
def bGG(b u n L h s:ℕ)(v:af2):Prop:=
 10000*s+((v.base b u n).h+(v.base b u n).f*(h*b)) ≤
  (v.base b u n).g+(v.base b u n).f*(L+1107*b)
theorem c6l(hv:v.Valid b n):(v.base b u n).c=10000:=by
 exact hv.scale
theorem cfQ{ν:Shape}{μ:I→ℕ}(ad3:cfK ρ fam H μ u ν)
  (hh:h≤1096)(hv:v.Valid H.totalDegree ν.degree)
  (hc:v.Cap ρ fam (fiber H ν)):
  v.bGG H.totalDegree u ν.degree (altitude (131071+h) H) h (∑i,μ i):=by
 have hline:bGQ.Line (aSW ρ) (word ρ fam) 132178 v.a v.r v.p v.o v.f v.g v.w v.c
   (fiber H ν):=by
  unfold bGQ.Line
  change cfL _ _ _ 0 (cdo.norm _ _ _ _ _ _) _ _ _
  rw[hv.scale]
  exact hc
 have hu:(v.base H.totalDegree u ν.degree).cfM (altitude 132178 H) (∑i,μ i):=
  ad3 hv.net hv.fits hline hv.height
 unfold cfI.cfM at hu
 rw[c6l hv] at hu
 have hd:=Nat.mul_le_mul_left (v.base H.totalDegree u ν.degree).f (cfZ H hh)
 rw[Nat.mul_add,Nat.mul_add] at hd
 unfold bGG
 rw[Nat.mul_add _ (altitude _ _)]
 omega
end af2
variable{v v':af2}
def cfJ(ρ:K →+* k)(fam:Family)(P:ce2.ce0.Biv k)
  (b u n L h s:ℕ):Prop:=
 ∀v:af2,v.Valid b n→v.Cap ρ fam P→v.bGG b u n L h s
def bGY(d b u W i j n:ℕ)(v:af2):Prop:=
 ∀(k:Type) [Field k] [CharP k 2130706433] (ρ:K →+* k) (fam:Family)
  (P:ce2.ce0.Biv k)(L h s:ℕ),ajh fam 132167 →
  891≤h→h≤1096→i≤L→ L≤j→(131071+h)*b≤L →
  cfJ ρ fam P b u n L h s→v.Cap ρ fam P→cfs ρ fam d b u W L h s
theorem bGZ(hv:v.Valid b n)
  (hw:bGP.aj0 d b u W 0 i j 0 0 (v.rule b u n 0 0)):
  bGY d b u W i j n v:=by
 intro k _ _ ρ fam P L h s fit hf hh hi hj hd hq hc
 exact⟨0,0,fun _=>0,fun _=>le_rfl,cfy ρ fam,
  hw _ _ _ _ _ hf hh hi hj le_rfl le_rfl hd ⟨hq v hv hc,by simp[af2.rule]⟩⟩
theorem bGY.step(hprev:bGY d b u W i j n v)
  (hb:10000*262144+v.w*132178≤v.c+v.w*(m+1))
  (hv:v'.Valid b n)
  (hw:bGP.aj0 d b u W 1 i j 132178 m (v'.rule b u n v.c v.w)):
  bGY d b u W i j n v':=by
 intro k _ _ ρ fam P L h s fit hf hh hi hj hd hq hc
 by_cases hcap:v.Cap ρ fam P
 · exact hprev k ρ fam P L h s fit hf hh hi hj hd hq hcap
 obtain⟨Q,hQ,hg,hr⟩:=cfY hcap
 rw[Nat.zero_add] at hr
 have ho:132178≤height 132178 Q:=by
  simpa only[hg,mul_one] using cfV hQ.ne_zero 132178
 have hu:=cfP IRSProfile.card_index hQ hg (aSW ρ) (word ρ fam)
 have hn:height 132178 Q≤m:=by
  by_contra! h
  have hy:=Nat.mul_le_mul_left v.w (show m+1≤height 132178 Q from h)
  omega
 exact⟨1,_,_,cfO hQ hg _ _,cfX hQ hg (fun z hz=>(fit z hz).trans (by decide:132167≤132178)) ρ,
  hw _ _ _ _ _ hf hh hi hj ho hn hd ⟨hq v' hv hc,(Nat.add_comm ..).le.trans hr.le⟩⟩
def bGX(d b u W i j n:ℕ):Prop:=
 ∀(k:Type) [Field k] [CharP k 2130706433] (ρ:K →+* k) (fam:Family)
  (P:ce2.ce0.Biv k)(L h s:ℕ),ajh fam 132167 →
  891≤h→h≤1096→i≤L→ L≤j→(131071+h)*b≤L →
  cfJ ρ fam P b u n L h s→cfs ρ fam d b u W L h s
theorem bGY.done(hprev:bGY d b u W i j n v)
  (hw:10000≤v.w)(hc:10000*(262144-178276+132178)≤v.c):
  bGX d b u W i j n:=by
 intro k _ _ ρ fam P L h s fit hf hh hi hj hd hq
 exact hprev k ρ fam P L h s fit hf hh hi hj hd hq
  ((bFY.ce4 ρ fit).ce5 (aTl ρ) IRSProfile.card_index (by rwa[zero_add]) (by rwa[zero_add]) P)
theorem bGX.join(h₁:bGX d b u W i t n)(h₂:bGX d b u W (t+1) j n):bGX d b u W i j n:=by
 intro k _ _ ρ fam P L h s fit hf hh hi hj hd hq
 by_cases h:L≤t
 · exact h₁ k ρ fam P L _ s fit hf hh hi h hd hq
 exact h₂ k ρ fam P L _ s fit hf hh (by omega) hj hd hq
theorem pack(hu:u=8)
  (hp:∀n,(u+2)/3≤n→n≤u→ bGX d b u W i j n):Low d b u W i j:=by
 subst u
 intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hu hm hs ht hi hj
 obtain⟨ν,hn,hn',_,hh⟩:=basis (E:=E) ha.prime.ne_zero hu hm
 subst b
 exact hp ν.degree hn hn' k ρ fam (fiber H ν) _ _ _ fit hs ht hi hj
  (aFu _ ha.prime.ne_zero) (fun _ hv hc=>af2.cfQ hh ht hv hc)
end cdl
end aaa.adI
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset abk.Geometry abk.agR aae abk.Protocol
open abk.a5m abk.a5m.Orbit Raw aeP aaq
open ProximityPrize.Benchmark bF1 bF4 bFY abk.asb
open aap aap.bF8 aab Plane aaf
open scoped Classical Pointwise
namespace cdp
open bGP (cfY cfP cfZ)
open ce2.ce0 bF2
variable{k:Type} [Field k][CharP k 2130706433]{ρ:K →+* k}{fam:Family}{H:ahI k}
 {b u W d i j n a r p o f g w c L h t m s:ℕ}
open cdl (cfJ)
variable{v v':cdl.af2}
def bGY(d b u W i j n:ℕ)(v:cdl.af2):Prop:=
 ∀(k:Type) [Field k] [CharP k 2130706433] (ρ:K →+* k) (fam:Family)
  (P:ce2.ce0.Biv k)(L h s:ℕ),ajh fam 132167 →
  891≤h→h≤1096→i≤L→ L≤j→(131071+h)*b≤L →
  cfJ ρ fam P b u n L h s→v.Cap ρ fam P→cfs ρ fam d b u W L h s
theorem bGZ(hv:v.Valid b n)
  (hw:cdp.aj0 d b u W 0 i j 0 0 (v.rule b u n 0 0)):
  bGY d b u W i j n v:=by
 intro k _ _ ρ fam P L h s fit hf hh hi hj hd hq hc
 exact⟨0,0,fun _=>0,fun _=>le_rfl,cfy ρ fam,
  hw _ _ _ _ _ hf hh hi hj le_rfl le_rfl hd ⟨hq v hv hc,by simp[cdl.af2.rule]⟩⟩
theorem bGY.step(hprev:bGY d b u W i j n v)
  (hb:10000*262144+v.w*132178≤v.c+v.w*(m+1))
  (hv:v'.Valid b n)
  (hw:cdp.aj0 d b u W 1 i j 132178 m (v'.rule b u n v.c v.w)):
  bGY d b u W i j n v':=by
 intro k _ _ ρ fam P L h s fit hf hh hi hj hd hq hc
 by_cases hcap:v.Cap ρ fam P
 · exact hprev k ρ fam P L h s fit hf hh hi hj hd hq hcap
 obtain⟨Q,hQ,hg,hr⟩:=cfY hcap
 rw[Nat.zero_add] at hr
 have ho:132178≤height 132178 Q:=by
  simpa only[hg,mul_one] using cfV hQ.ne_zero 132178
 have hu:=cfP IRSProfile.card_index hQ hg (aSW ρ) (word ρ fam)
 have hn:height 132178 Q≤m:=by
  by_contra! h
  have hy:=Nat.mul_le_mul_left v.w (show m+1≤height 132178 Q from h)
  omega
 exact⟨1,_,_,cfO hQ hg _ _,cfX hQ hg (fun z hz=>(fit z hz).trans (by decide:132167≤132178)) ρ,
  hw _ _ _ _ _ hf hh hi hj ho hn hd ⟨hq v' hv hc,(Nat.add_comm ..).le.trans hr.le⟩⟩
def bGX(d b u W i j n:ℕ):Prop:=
 ∀(k:Type) [Field k] [CharP k 2130706433] (ρ:K →+* k) (fam:Family)
  (P:ce2.ce0.Biv k)(L h s:ℕ),ajh fam 132167 →
  891≤h→h≤1096→i≤L→ L≤j→(131071+h)*b≤L →
  cfJ ρ fam P b u n L h s→cfs ρ fam d b u W L h s
theorem bGY.done(hprev:bGY d b u W i j n v)
  (hw:10000≤v.w)(hc:10000*(262144-178276+132178)≤v.c):
  bGX d b u W i j n:=by
 intro k _ _ ρ fam P L h s fit hf hh hi hj hd hq
 exact hprev k ρ fam P L h s fit hf hh hi hj hd hq
  ((bFY.ce4 ρ fit).ce5 (aTl ρ) IRSProfile.card_index (by rwa[zero_add]) (by rwa[zero_add]) P)
theorem bGX.join(h₁:bGX d b u W i t n)(h₂:bGX d b u W (t+1) j n):bGX d b u W i j n:=by
 intro k _ _ ρ fam P L h s fit hf hh hi hj hd hq
 by_cases h:L≤t
 · exact h₁ k ρ fam P L _ s fit hf hh hi h hd hq
 exact h₂ k ρ fam P L _ s fit hf hh (by omega) hj hd hq
theorem pack(hu:u=8)
  (hp:∀n,(u+2)/3≤n→n≤u→ bGX d b u W i j n):Low d b u W i j:=by
 subst u
 intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hu hm hs ht hi hj
 obtain⟨ν,hn,hn',_,hh⟩:=cdl.basis (E:=E) ha.prime.ne_zero hu hm
 subst b
 exact hp ν.degree hn hn' k ρ fam (fiber H ν) _ _ _ fit hs ht hi hj
  (aFu _ ha.prime.ne_zero) (fun _ hv hc=>cdl.af2.cfQ hh ht hv hc)
end cdp
end aaa.adI
end
end
section
section
namespace aaa.adI.bGP
open aap bF8 bF1
theorem bGR:bGQ.Net 132178 10 2257 4356 0 0 1129 0 15486 2160360000:=bGQ.bGW 0xc008281c000009c40200130ec400001e3f0040021e4800000449004001e3e8000004e202c01304f8419038b500c004c69416bc0fbe00c003d6f83e3011a3004001153822080469004000ab68000011a3 Kq
theorem bGS:bGQ.Net 132178 9 1811 2767 728 780 1062 0 16118 2160360000:=bGQ.bGW 0x40024f9c000003e801400aeb3c000014d9004001e7b8000004e2014007a61400001f7b00400165bc000006f300c003a7f42c6014fa0080020120376c0dfc004000a6c800001237 Kq
theorem bGT:bGQ.Net 132178 8 177 5258 213 389 1250 0 17500 2313115000:=bGQ.bGW 0x40022774000004e2004001ec540000058e0080039cb0098c0b6e004001a3d40e2c05b700c004290c40d011250080021590583c0b6e004000de3000000b4a Kq
theorem bGU:bGQ.Net 132178 7 0 4999 0 0 1667 0 16667 2270822415:=bGQ.bGW 0x400215d8000004e202801046780000411b004001869408ac068300c003f78c3410138900800208d04e1c0d06004000d05000000d06 Kq
theorem bGV:bGQ.Net 132178 6 0 0 1850 1614 1562 0 16642 2199706276:=bGQ.bGW 0x14007ae9c0000208100c0049588000013a20040012018000009c4004000cde00c9c0d540040009d100000136e Kq
end aaa.adI.bGP
end
section
open aaa.aap.bF8 (bG0 bH1)
private def bG2:=bG0 0x2ce06b798d7c7f400000055f28001
private def bG1:=bG0 0x647141128203099108feba1c34a85f6359655ff604505e9e04e08684448aa0aab80002e11636000a
namespace aaa.adI.bGP
open aap bF8 bF1
private theorem bHE:Info 0 13 7 66554000000000000 66554000000000000 66487506128 ⟨6,12,5,1,1,88252⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,156,2634512,82000,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bG3:aj0 0 13 7 66554000000000000 0 1715506 2793127 0 0 ⟨10000,30923390124,15486,29468920000,0,0⟩:=
 buy bHE (bH1 0x394621181871aeb1d07390e6f392920000000000000000000585147def5a86dd3f01252c91e6811ba3dae10044042bc0d113eeacf06afc80 (bG0 0x3c28f7a0000000c9c44000)) Kq
theorem bIp:aj0 0 13 7 66554000000000000 0 1715506 2793127 0 0 ⟨10000,30923390124,15486,29468920000,0,0⟩:=
 bG3
private theorem bH3:bGP.af2.Valid 13 3 ⟨10,2257,4356,0,0,1129,0,15486,2160460000⟩:=⟨(bGR.bH2 Dp),by decide,by decide,by decide⟩
private theorem bIA:(bGY 0 13 7 66554000000000000 1715506 2793127 3 ⟨10,2257,4356,0,0,1129,0,15486,2160460000⟩):=bGZ bH3 bIp
private theorem bHQ:bGX 0 13 7 66554000000000000 1715506 2793127 3:=bIA.done Dp Kq
theorem bIe:bGX 0 13 7 66554000000000000 (131962*13) 2793127 3:=bHQ
private theorem bHH:Info 0 13 7 66554000000000000 66554000000000000 66487506128 ⟨6,12,5,1,1,88252⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,156,2634512,82000,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bG6:aj0 0 13 7 66554000000000000 0 1715506 2248720 0 0 ⟨10000,32566682716,16118,29929900000,0,0⟩:=
 buy bHH (bH1 0x2478360c03b20347ea506e38f4a9b200000000000000000000fec9da670a638968804280d904539a1efe0e005322ff3a51cf1a6eec07cc18 (bG0 0x2e6bfba1a72174400000056468001)) Kq
private theorem bG8:aj0 0 13 7 66554000000000000 0 2248721 2381322 0 0 ⟨10000,32566682716,16118,29929900000,0,0⟩:=
 buy bHH (bH1 0x2479c38602e2e605639c6b79d576fc00000000000000000000c1ad1dbdbef2dfcb805583fc069ecc2ed6ad00c41331385fe0687150a7cc18 (bG0 0xcc08016e84bd15c8f1994e46c8f20de3ed78da8344c000301210d0006)) Kq
private theorem bG9:aj0 0 13 7 66554000000000000 0 2381323 2414473 0 0 ⟨10000,32566682716,16118,29929900000,0,0⟩:=
 buy bHH (bH1 0x2499bef802dc52103795ca4b74c9340000000000000000000000cd8d4b6e7f84404083057609aaa0f5127b01ed43b28d681e9a72d4e7cc18 (bG0 0x12d5903350c090b381a9c58529d9112c843e7180fd687c6e16c078439b0c6ddf180002e01654400a)) Kq
private theorem bHa:aj0 0 13 7 66554000000000000 0 2414474 2447623 0 0 ⟨10000,32566682716,16118,29929900000,0,0⟩:=
 buy bHH (bH1 0x24de448c02e2835e3805c83d71259a0000000000000000000000fa36f843a811bb4083eb5db75f7ef9ee9701eea3b00ae6e71273b367bbd6 (bG0 0x128a503286c08e8541a38b05176d10f4383dc504fbab246f26107a15188c683a540002e0167f800a)) Kq
private theorem bHb:aj0 0 13 7 66554000000000000 0 2447624 2480774 0 0 ⟨10000,32566682716,16118,29929900000,0,0⟩:=
 buy bHH (bH1 0x252946b002ecb6fe5f7f7c9779f0960000000000000000000000000000000000000085f90a80f6d45569c301e033a8ad65d83074a5c7b160 (bG0 0x925240c766811953419e3a0283e744312b47a68f8fa4aa638949a07bf0350c6690d800030116ae800a)) Kq
private theorem bHc:aj0 0 13 7 66554000000000000 0 2480775 2513924 0 0 ⟨10000,32566682716,16118,29929900000,0,0⟩:=
 buy bHH (bH1 0x25d936ce03d1155942ffd627921862000000000000000000000011fdce9a002d49808c3ac66b7d4c511bb901e553adc4654db476d727b160 (bG0 0x1bbac8a22c3ff3159394bc0002e145534002)) Kq
private theorem bHd:aj0 0 13 7 66554000000000000 0 2513925 2580225 0 0 ⟨10000,32566682716,16118,29929900000,0,0⟩:=
 buy bHH (bH1 0x202ad45401a3549a04ca09a339b32c000000000000000000000032c5c4838cb6bec047e38dfdc1b71b378b019ae319b8cd6f88651ba66c88 (bG0 0x1585b449e5491cca25189f3e416760cb0eb40bc468180002e11d7d8006)) Kq
private theorem bHe:aj0 0 13 7 66554000000000000 0 2580226 2646526 0 0 ⟨10000,32566682716,16118,29929900000,0,0⟩:=
 buy bHH (bH1 0x2105f23201eaaa607bbc491e28758c000000000000000000000016a3159dced064c04b2a0ccc06b5603cbe01a0631900cd6f8867d5465685 (bG0 0x38766f18ec117bd6b98fb600900002c030750003)) Kq
private theorem bHf:aj0 0 13 7 66554000000000000 0 2646527 2712827 0 0 ⟨10000,32566682716,16118,29929900000,0,0⟩:=
 buy bHH (bH1 0x231e533a02d36472f710334169c19200000000000000000000000e0a527d4c689e805b606783d444f58fa101a3432f6a4c4fee6e8006828b bG2) Kq
private theorem bG7:aj0 0 13 7 66554000000000000 0 2712828 2793127 0 0 ⟨10000,32566682716,16118,29929900000,0,0⟩:=
 buy bHH (bH1 0x2446bed80210e4dbd49bc2603a9a6000000000000000000000009fcacb46391e40005d2e851b546e6d463301a34320a7c8d21a723a264a55 bG1) Kq
theorem bIs:aj0 0 13 7 66554000000000000 0 1715506 2793127 0 0 ⟨10000,32566682716,16118,29929900000,0,0⟩:=
 (aj0.bHP bG6 (aj0.bHP bG8 (aj0.bHP bG9 (aj0.bHP bHa (aj0.bHP bHb (aj0.bHP bHc (aj0.bHP bHd (aj0.bHP bHe (aj0.bHP bHf bG7)))))))))
private theorem bH6:bGP.af2.Valid 13 4 ⟨9,1811,2767,728,780,1062,0,16118,2160460000⟩:=⟨(bGS.bH2 Dp),by decide,by decide,by decide⟩
private theorem bID:(bGY 0 13 7 66554000000000000 1715506 2793127 4 ⟨9,1811,2767,728,780,1062,0,16118,2160460000⟩):=bGZ bH6 bIs
private theorem bHT:bGX 0 13 7 66554000000000000 1715506 2793127 4:=bID.done Dp Kq
theorem bIh:bGX 0 13 7 66554000000000000 (131962*13) 2793127 4:=bHT
private theorem bHJ:Info 0 13 7 66554000000000000 66554000000000000 66487506128 ⟨6,12,5,1,1,88252⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,156,2634512,82000,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bHq:aj0 0 13 7 66554000000000000 0 1715506 2248720 0 0 ⟨10000,38011361048,17500,31612120000,0,0⟩:=
 buy bHJ (bH1 0x257e4e9c04eb4100604ca58f3e753e00000000000000000001171810f1024cdd6fc042d7a6f7e02837ed5d0044c2f971ce74e67150a7cc18 (bG0 0x2759501c00000084348000)) Kq
private theorem bHr:aj0 0 13 7 66554000000000000 0 2248721 2513924 0 0 ⟨10000,38011361048,17500,31612120000,0,0⟩:=
 buy bHJ (bH1 0x27640cea05e8d1c758c4d0bdf621aa00000000000000000000c76e4c8702050c4d006dac10890c8fc730fe00f7634ccedfe0687af247cc18 (bG0 0x282ae1000000008f710000)) Kq
private theorem bHs:aj0 0 13 7 66554000000000000 0 2513925 2646526 0 0 ⟨10000,38011361048,17500,31612120000,0,0⟩:=
 buy bHJ (bH1 0x28b5f72e03b34f15489d050fe46c1600000000000000000000d6b459e1a63c98ce807824a2f55fd94f1c950102d357f4dcbf887f3d07cc18 (bG0 0x25a8003490004c844d694835f8803d6c1c71d450effa0a45268c08f68cf8c8b47a400030118bdc00a)) Kq
private theorem bHt:aj0 0 13 7 66554000000000000 0 2646527 2712827 0 0 ⟨10000,38011361048,17500,31612120000,0,0⟩:=
 buy bHJ (bH1 0x231e533a02d36472f710334169c19200000000000000000000000e0a527d4c689e805b606783d444f58fa101a3432f6a4c4fee6e8006828b bG2) Kq
private theorem bHu:aj0 0 13 7 66554000000000000 0 2712828 2793127 0 0 ⟨10000,38011361048,17500,31612120000,0,0⟩:=
 buy bHJ (bH1 0x2446bed80210e4dbd49bc2603a9a6000000000000000000000009fcacb46391e40005d2e851b546e6d463301a34320a7c8d21a723a264a55 bG1) Kq
theorem bIu:aj0 0 13 7 66554000000000000 0 1715506 2793127 0 0 ⟨10000,38011361048,17500,31612120000,0,0⟩:=
 (aj0.bHP bHq (aj0.bHP bHr (aj0.bHP bHs (aj0.bHP bHt bHu))))
private theorem bH8:bGP.af2.Valid 13 5 ⟨8,177,5258,213,389,1250,0,17500,2313115000⟩:=⟨bGT,by decide,by decide,by decide⟩
private theorem bIF:(bGY 0 13 7 66554000000000000 1715506 2793127 5 ⟨8,177,5258,213,389,1250,0,17500,2313115000⟩):=bGZ bH8 bIu
private theorem bHV:bGX 0 13 7 66554000000000000 1715506 2793127 5:=bIF.done Dp Kq
theorem bIj:bGX 0 13 7 66554000000000000 (131962*13) 2793127 5:=bHV
private theorem bHL:Info 0 13 7 66554000000000000 66554000000000000 66487506128 ⟨6,12,5,1,1,88252⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,156,2634512,82000,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bHA:aj0 0 13 7 66554000000000000 0 1715506 2793127 0 0 ⟨10000,36502935150,16667,31624396905,0,0⟩:=
 buy bHL (bH1 0x2c60b2ce083aaacb606e2f23c490800000000000000000000182ede879c1bc2970c06e1ce268991bf5b4310084031f7dd421da8934e7cc18 (bG0 0x2d865c9c000000a0140000)) Kq
theorem bIw:aj0 0 13 7 66554000000000000 0 1715506 2793127 0 0 ⟨10000,36502935150,16667,31624396905,0,0⟩:=
 bHA
private theorem bIa:bGP.af2.Valid 13 6 ⟨7,0,4999,0,0,1667,0,16667,2270822415⟩:=⟨bGU,by decide,by decide,by decide⟩
private theorem bIH:(bGY 0 13 7 66554000000000000 1715506 2793127 6 ⟨7,0,4999,0,0,1667,0,16667,2270822415⟩):=bGZ bIa bIw
private theorem bHX:bGX 0 13 7 66554000000000000 1715506 2793127 6:=bIH.done Dp Kq
theorem bIl:bGX 0 13 7 66554000000000000 (131962*13) 2793127 6:=bHX
private theorem bHN:Info 0 13 7 66554000000000000 66554000000000000 66487506128 ⟨6,12,5,1,1,88252⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,156,2634512,82000,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bHC:aj0 0 13 7 66554000000000000 0 1715506 2793127 0 0 ⟨10000,36910864980,16642,31548317656,0,0⟩:=
 buy bHN (bH1 0x43706c34273c269c4e911480076d4e000000000000000000086c8a9e2d14822a468176e12ab185f422f7150037942714c34b6ccbefcafc80 (bG0 0x46bacd08000000edee0000)) Kq
theorem bIy:aj0 0 13 7 66554000000000000 0 1715506 2793127 0 0 ⟨10000,36910864980,16642,31548317656,0,0⟩:=
 bHC
private theorem bIc:bGP.af2.Valid 13 7 ⟨6,0,0,1850,1614,1562,0,16642,2199706276⟩:=⟨bGV,by decide,by decide,by decide⟩
private theorem bIJ:(bGY 0 13 7 66554000000000000 1715506 2793127 7 ⟨6,0,0,1850,1614,1562,0,16642,2199706276⟩):=bGZ bIc bIy
private theorem bHZ:bGX 0 13 7 66554000000000000 1715506 2793127 7:=bIJ.done Dp Kq
theorem bIn:bGX 0 13 7 66554000000000000 (131962*13) 2793127 7:=bHZ
private theorem bHF:Info 2 13 7 66554000000000000 66554000000000000 66487506128 ⟨7,24,9,2,2,88263⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,173,2927236,147600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bG4:aj0 2 13 7 66554000000000000 0 1715506 2793127 0 0 ⟨10000,30923390124,15486,29468920000,0,0⟩:=
 buy bHF (bH1 0x20489b321030039c603c06245ab3e000000000000000000004bc49b0ed6ccf3707412cdf47c90ebadcff73006ef441f626b418a74bcafc80 (bG0 0x274d08a0000000c32dc000)) Kq
theorem bIq:aj0 2 13 7 66554000000000000 0 1715506 2793127 0 0 ⟨10000,30923390124,15486,29468920000,0,0⟩:=
 bG4
private theorem bH4:bGP.af2.Valid 13 3 ⟨10,2257,4356,0,0,1129,0,15486,2160460000⟩:=⟨(bGR.bH2 Dp),by decide,by decide,by decide⟩
private theorem bIB:(bGY 2 13 7 66554000000000000 1715506 2793127 3 ⟨10,2257,4356,0,0,1129,0,15486,2160460000⟩):=bGZ bH4 bIq
private theorem bHR:bGX 2 13 7 66554000000000000 1715506 2793127 3:=bIB.done Dp Kq
theorem bIf:bGX 2 13 7 66554000000000000 (131962*13) 2793127 3:=bHR
private theorem bHI:Info 2 13 7 66554000000000000 66554000000000000 66487506128 ⟨7,24,9,2,2,88263⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,173,2927236,147600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bHg:aj0 2 13 7 66554000000000000 0 1715506 2248720 0 0 ⟨10000,32566682716,16118,29929900000,0,0⟩:=
 buy bHI (bH1 0x1510c266034387243402a8e3e494c800000000000000000000bb02178f2ef7bce1005022511d4ebc07686200c1e32bc7bcb9e06eec07cc18 (bG0 0x1952854c0000008168c000)) Kq
private theorem bHi:aj0 2 13 7 66554000000000000 0 2248721 2381322 0 0 ⟨10000,32566682716,16118,29929900000,0,0⟩:=
 buy bHI (bH1 0x14a6ce00027604a2e63e91bdd51a6200000000000000000000c16de68586d7fe06c055917aaa41dc2a4d6d00c47331613034ae7150a7cc18 (bG0 0x569180ed4502a12607c82c1844e050cbe639bbe95c019061fa901b4a3e8e2b34940002e11608800a)) Kq
private theorem bHj:aj0 2 13 7 66554000000000000 0 2381323 2414473 0 0 ⟨10000,32566682716,16118,29929900000,0,0⟩:=
 buy bHI (bH1 0x13a469ca02bd8b7ae119d87c81e7a600000000000000000000005283ec20917aff80848f9f0eb61f74415601ef93b38cb87090737107cc18 (bG0 0x162eeded6cb26084c5ea10af46d000030135df4003)) Kq
private theorem bHk:aj0 2 13 7 66554000000000000 0 2414474 2447623 0 0 ⟨10000,32566682716,16118,29929900000,0,0⟩:=
 buy bHI (bH1 0x133ebdc4025652b17fdf38328dd77400000000000000000000009a04c2a105a441c07825af3913fd581ead01e3d3988ab65930714b6788c4 (bG0 0x1ae9388b1b42dabf0f3b66525de9c0aa89815b32595afdb941019cf938ef1d3cc0002c11607800a)) Kq
private theorem bHl:aj0 2 13 7 66554000000000000 0 2447624 2480774 0 0 ⟨10000,32566682716,16118,29929900000,0,0⟩:=
 buy bHI (bH1 0x13cbf874030025de4ea6645d1e11400000000000000000000000000000000000000085f90a80f6d45569c301e033a8ad375e3074a5c7b160 (bG0 0x212b96e4133a79c00000215ab9c001)) Kq
private theorem bHm:aj0 2 13 7 66554000000000000 0 2480775 2513924 0 0 ⟨10000,32566682716,16118,29929900000,0,0⟩:=
 buy bHI (bH1 0x1422d7da0384b077ea29fdef7828ae000000000000000000000011fdce9a002d49808c3ac66b7d4c511bb901e553adc4375e3076d727b160 (bG0 0x17e6f7f80000008aa5c000)) Kq
private theorem bHn:aj0 2 13 7 66554000000000000 0 2513925 2580225 0 0 ⟨10000,32566682716,16118,29929900000,0,0⟩:=
 buy bHI (bH1 0x13f7478a02c07e0b95db1549f9ce1c00000000000000000000000b183c340fc75f80834421a406bafab13201de2397ae363cb47600a76ef3 (bG0 0x15bb8316dd10a908b87221080111c00032237110003)) Kq
private theorem bHo:aj0 2 13 7 66554000000000000 0 2580226 2646526 0 0 ⟨10000,32566682716,16118,29929900000,0,0⟩:=
 buy bHI (bH1 0x137b166802efa11653322c412b9ea000000000000000000000006e041e379731ce8072cd9913abca6ee2ea01ce8370beb294087391c709fa (bG0 0x16e5713c00000086d4c000)) Kq
private theorem bHp:aj0 2 13 7 66554000000000000 0 2646527 2712827 0 0 ⟨10000,32566682716,16118,29929900000,0,0⟩:=
 buy bHI (bH1 0x122303540230efa73af188382afc780000000000000000000000345e294026772300565bb5770c543770bc019da32cb22f634e6b8fc6828b (bG0 0x1554632c0000007d7d4000)) Kq
private theorem bHh:aj0 2 13 7 66554000000000000 0 2712828 2793127 0 0 ⟨10000,32566682716,16118,29929900000,0,0⟩:=
 buy bHI (bH1 0x12b1b94402549daa0b0cb686002b0a0000000000000000000000fabfe486f4c820c058017a90724e5439f5019da31ddaaf634e6f30a64a55 (bG0 0x15d8730400000081b8c000)) Kq
theorem bIt:aj0 2 13 7 66554000000000000 0 1715506 2793127 0 0 ⟨10000,32566682716,16118,29929900000,0,0⟩:=
 (aj0.bHP bHg (aj0.bHP bHi (aj0.bHP bHj (aj0.bHP bHk (aj0.bHP bHl (aj0.bHP bHm (aj0.bHP bHn (aj0.bHP bHo (aj0.bHP bHp bHh)))))))))
private theorem bH7:bGP.af2.Valid 13 4 ⟨9,1811,2767,728,780,1062,0,16118,2160460000⟩:=⟨(bGS.bH2 Dp),by decide,by decide,by decide⟩
private theorem bIE:(bGY 2 13 7 66554000000000000 1715506 2793127 4 ⟨9,1811,2767,728,780,1062,0,16118,2160460000⟩):=bGZ bH7 bIt
private theorem bHU:bGX 2 13 7 66554000000000000 1715506 2793127 4:=bIE.done Dp Kq
theorem bIi:bGX 2 13 7 66554000000000000 (131962*13) 2793127 4:=bHU
private theorem bHK:Info 2 13 7 66554000000000000 66554000000000000 66487506128 ⟨7,24,9,2,2,88263⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,173,2927236,147600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bHv:aj0 2 13 7 66554000000000000 0 1715506 2248720 0 0 ⟨10000,38011361048,17500,31612120000,0,0⟩:=
 buy bHK (bH1 0x1b5c9d0a061d06fcdcc8a26f2ff234000000000000000000015378d2d572f2fea8c06625bf80950658e7320084c3518fce74e67af24875c3 (bG0 0x25865c100000008f6fc000)) Kq
private theorem bHw:aj0 2 13 7 66554000000000000 0 2248721 2513924 0 0 ⟨10000,38011361048,17500,31612120000,0,0⟩:=
 buy bHK (bH1 0x15b2293603f110d33a30098a4eda5400000000000000000000bfe0884f4aa76298c06d124afd95f9017b8100fb734ea1341a4e7a0ee7cc18 (bG0 0x187b50800000008e66c000)) Kq
private theorem bHx:aj0 2 13 7 66554000000000000 0 2513925 2646526 0 0 ⟨10000,38011361048,17500,31612120000,0,0⟩:=
 buy bHK (bH1 0x1679db0a035b2457afedd6fb5a238e00000000000000000000d6b459e1a63c98ce807824a2f55fd94f1c950102d357f4b36d7c7f3d07cc18 (bG0 0x1f85402b7cc03e40805d4a24f9424950e005353e872e252968f60101fed5b8f48b6e400030218bd800a)) Kq
private theorem bHy:aj0 2 13 7 66554000000000000 0 2646527 2712827 0 0 ⟨10000,38011361048,17500,31612120000,0,0⟩:=
 buy bHK (bH1 0x1297b82e025e2a4ef9b3cb3cf936a200000000000000000000000e0a527d4c689e805b606783d444f58fa101a3432f6a2f634e6e8006828b (bG0 0x15c6778400000080eac000)) Kq
private theorem bHz:aj0 2 13 7 66554000000000000 0 2712828 2793127 0 0 ⟨10000,38011361048,17500,31612120000,0,0⟩:=
 buy bHK (bH1 0x132e124202851fdd0b33b591dad7c800000000000000000000009fcacb46391e40005d2e851b546e6d463301a34320a7af634e723a264a55 (bG0 0x164ec9900000008543c000)) Kq
theorem bIv:aj0 2 13 7 66554000000000000 0 1715506 2793127 0 0 ⟨10000,38011361048,17500,31612120000,0,0⟩:=
 (aj0.bHP bHv (aj0.bHP bHw (aj0.bHP bHx (aj0.bHP bHy bHz))))
private theorem bH9:bGP.af2.Valid 13 5 ⟨8,177,5258,213,389,1250,0,17500,2313115000⟩:=⟨bGT,by decide,by decide,by decide⟩
private theorem bIG:(bGY 2 13 7 66554000000000000 1715506 2793127 5 ⟨8,177,5258,213,389,1250,0,17500,2313115000⟩):=bGZ bH9 bIv
private theorem bHW:bGX 2 13 7 66554000000000000 1715506 2793127 5:=bIG.done Dp Kq
theorem bIk:bGX 2 13 7 66554000000000000 (131962*13) 2793127 5:=bHW
private theorem bHM:Info 2 13 7 66554000000000000 66554000000000000 66487506128 ⟨7,24,9,2,2,88263⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,173,2927236,147600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bHB:aj0 2 13 7 66554000000000000 0 1715506 2793127 0 0 ⟨10000,36502935150,16667,31624396905,0,0⟩:=
 buy bHM (bH1 0x1bc5417e06da368f3197eb2bc4c26400000000000000000001607f9918742232598076d0966d3acc0895c700af53350cce74e68934e7cc18 (bG0 0x234fa760000000a0134000)) Kq
theorem bIx:aj0 2 13 7 66554000000000000 0 1715506 2793127 0 0 ⟨10000,36502935150,16667,31624396905,0,0⟩:=
 bHB
private theorem bIb:bGP.af2.Valid 13 6 ⟨7,0,4999,0,0,1667,0,16667,2270822415⟩:=⟨bGU,by decide,by decide,by decide⟩
private theorem bII:(bGY 2 13 7 66554000000000000 1715506 2793127 6 ⟨7,0,4999,0,0,1667,0,16667,2270822415⟩):=bGZ bIb bIx
private theorem bHY:bGX 2 13 7 66554000000000000 1715506 2793127 6:=bII.done Dp Kq
theorem bIm:bGX 2 13 7 66554000000000000 (131962*13) 2793127 6:=bHY
private theorem bHO:Info 2 13 7 66554000000000000 66554000000000000 66487506128 ⟨7,24,9,2,2,88263⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,173,2927236,147600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bHD:aj0 2 13 7 66554000000000000 0 1715506 2793127 0 0 ⟨10000,36910864980,16642,31548317656,0,0⟩:=
 buy bHO (bH1 0x1e4d494a07c96666656722ca95567c000000000000000000018614921139c7e4cd006d54406ebb0178b14a0080e31defce74e68934e7cc18 (bG0 0x294df640000000a0134000)) Kq
theorem bIz:aj0 2 13 7 66554000000000000 0 1715506 2793127 0 0 ⟨10000,36910864980,16642,31548317656,0,0⟩:=
 bHD
private theorem bId:bGP.af2.Valid 13 7 ⟨6,0,0,1850,1614,1562,0,16642,2199706276⟩:=⟨bGV,by decide,by decide,by decide⟩
private theorem bIK:(bGY 2 13 7 66554000000000000 1715506 2793127 7 ⟨6,0,0,1850,1614,1562,0,16642,2199706276⟩):=bGZ bId bIz
private theorem bH0:bGX 2 13 7 66554000000000000 1715506 2793127 7:=bIK.done Dp Kq
theorem bIo:bGX 2 13 7 66554000000000000 (131962*13) 2793127 7:=bH0
private theorem bHG:Info 3 13 7 66554000000000000 66532462382646800 66465968510 ⟨7,22,4,1,2,88386⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,357,6037423,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bG5:aj0 3 13 7 66554000000000000 0 1715506 2793127 0 0 ⟨10000,30923390124,15486,29468920000,0,0⟩:=
 buy bHG (bH1 0x246ea6dc0388a937a745382e65f49400000000000000000000cdc1cc2f5c5d12024033cfabc1c69bcf39850048f2c00a35c7be6b39a71868 (bG0 0x22c796ce1c3055e800002153658001)) Kq
theorem bIr:aj0 3 13 7 66554000000000000 0 1715506 2793127 0 0 ⟨10000,30923390124,15486,29468920000,0,0⟩:=
 bG5
private theorem bH5:bGP.af2.Valid 13 3 ⟨10,2257,4356,0,0,1129,0,15486,2160460000⟩:=⟨(bGR.bH2 Dp),by decide,by decide,by decide⟩
private theorem bIC:(bGY 3 13 7 66554000000000000 1715506 2793127 3 ⟨10,2257,4356,0,0,1129,0,15486,2160460000⟩):=bGZ bH5 bIr
private theorem bHS:bGX 3 13 7 66554000000000000 1715506 2793127 3:=bIC.done Dp Kq
theorem bIg:bGX 3 13 7 66554000000000000 (131962*13) 2793127 3:=bHS
end aaa.adI.bGP
end
section
open aaa.aap.bF8 (bG0 bH1)
namespace aaa.adI.bGP
open aap bF8 bF1
private theorem bI9:Info 3 13 7 66554000000000000 66532462382646800 66465968510 ⟨7,22,4,1,2,88386⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,357,6037423,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bIN:aj0 3 13 7 66554000000000000 0 1715506 2248720 0 0 ⟨10000,32566682716,16118,29929900000,0,0⟩:=
 buy bI9 (bH1 0x24eef05a038c8d0e0172cc47a3682c00000000000000000000e4b0552b116dbf49c047c0745b8339e24df3007dd3106642f1ea6eec07cc18 (bG0 0x31dfee3ed8e1b65717925f37cc0002a133c34003)) Kq
private theorem bIU:aj0 3 13 7 66554000000000000 0 2248721 2315021 0 0 ⟨10000,32566682716,16118,29929900000,0,0⟩:=
 buy bI9 (bH1 0x24bc52720316907e384575e7e8fffc00000000000000000000bcb562e7ed5e5ab6405267cc2fac3870d54a00be732c9ccccc406fcc67cc18 (bG0 0xdde00132e801b9a8029c240438080779d00f2ac8f2d4df2751a00780d178bba340000030115bd000a)) Kq
private theorem bIV:aj0 3 13 7 66554000000000000 0 2315022 2348172 0 0 ⟨10000,32566682716,16118,29929900000,0,0⟩:=
 buy bI9 (bH1 0x24bbac3202e7a231d9167eca4417d600000000000000000000b98d66b4481d9e65c0536c3c9dc3621de63a00c4133014ceee166fcc67cc18 (bG0 0xedc0040a0011b4004d4001544005da0019ec0072c002004008ef00281800b5100334000e9f0042e8013510059b001a43007c0c024f800b23403654010cac0545a01af8c08ce602f2a41042f8504e138153382c1126e295faf69e3ba791e04200e29e68a88de680002c106dd4024)) Kq
private theorem bIW:aj0 3 13 7 66554000000000000 0 2348173 2364747 0 0 ⟨10000,32566682716,16118,29929900000,0,0⟩:=
 buy bI9 (bH1 0x24651b7802f39c9bc06886dcbe24e4000000000000000000003c80bd3099b2be78807017005dc2bf6119f9018ae384acdbeefc70b687cc18 (bG0 0x598001860006b8001d60008100023a0009e8002c0000c3800372000f70004600013e0005b0001a28007920023600ecbe2d34f41742006d9682089009be982f2400e658847186162ec86ff0a23a800b725c3b04812f55e601fe1da10e8bddf000d3f088b6437980002c106ebc024)) Kq
private theorem bIX:aj0 3 13 7 66554000000000000 0 2364748 2381322 0 0 ⟨10000,32566682716,16118,29929900000,0,0⟩:=
 buy bI9 (bH1 0x2410580802ed6c95a09d52f1de658c000000000000000000000059ec73139963e1c078afc3aafe64b0c69801e343a19bde97a4701d47b160 (bG0 0x38400083c00139c002ec0007160011640513b46baad0293d606928c1115dc2d64207baae15a8aa3e90c0ba617238dfe6ce6433fea1802644a50bc787780002e10be40014)) Kq
private theorem bIY:aj0 3 13 7 66554000000000000 0 2381323 2397898 0 0 ⟨10000,32566682716,16118,29929900000,0,0⟩:=
 buy bI9 (bH1 0x24bf8daa034929634d3d4471b03a28000000000000000000000040d300a79ce2ae808291d14f62f838b28e01ed03b4e8e15bbe7238c7d6b2 (bG0 0x40d4005a840fc2286adab42e2afc4c441c8904a10fd96e46a07e072b11d8d04d5f00003011635800a)) Kq
private theorem bIZ:aj0 3 13 7 66554000000000000 0 2397899 2414473 0 0 ⟨10000,32566682716,16118,29929900000,0,0⟩:=
 buy bI9 (bH1 0x24f14620034c7653bd8edda5461edc000000000000000000000046220324fd7de78081c883783404472f4d01ed03ae8be15bbe72d4e7c17e (bG0 0x40b8005a680bd2186e83a02e17504c2d4488f5311017ea48ac400739a578d0c10400003011654000a)) Kq
private theorem bI0:aj0 3 13 7 66554000000000000 0 2414474 2447623 0 0 ⟨10000,32566682716,16118,29929900000,0,0⟩:=
 buy bI9 (bH1 0x24b18f160301549d8f2e8d1448e48600000000000000000000008686c3aef5ae12007f3f6c0861b7da3b5e01ea63aa56d9fb807238c7b160 (bG0 0x3b400101000464001370005540017700068c001cf00081c00245000a3c002e6000d34457a70f44e40cabd03a23410c5704decc16c9706b7141fec50992142e58d0e2c10461e515ec7c6eebb23720cb6ca53b304d31f736194d5e46918fbfbe00db3e98b530d9c0002c107034024)) Kq
private theorem bI1:aj0 3 13 7 66554000000000000 0 2447624 2480774 0 0 ⟨10000,32566682716,16118,29929900000,0,0⟩:=
 buy bI9 (bH1 0x25addaa60359fa04dd23883c2c9a9e000000000000000000000000000000000000008b0a0aee454424e7b601e5f3b50bda20c4754547cc18 (bG0 0x33a00079800120c002b10006840010040027cc44a0d07df94064c781069342bbb5077a1e15123a3d5c00b8ec523df8c706f7b5379a0029d90b8bc4c7800002e10c700014)) Kq
private theorem bIO:aj0 3 13 7 66554000000000000 0 2480775 2513924 0 0 ⟨10000,32566682716,16118,29929900000,0,0⟩:=
 buy bI9 (bH1 0x25dffd2603b52c5c857dd1b54921a20000000000000000000000230ddf027305c8c08d8f728cd67b7edc8601e5f3b7ded9a6dc75e4c7cc18 (bG0 0xb65c60938ca0faccdf92e6785aee0e3a4178e88545800030122628006)) Kq
private theorem bIP:aj0 3 13 7 66554000000000000 0 2513925 2547075 0 0 ⟨10000,32566682716,16118,29929900000,0,0⟩:=
 buy bI9 (bH1 0x26f9927e046b1d1c24d94b6c6c3c660000000000000000000000c4114ac1c6417180987963106e4d0cf58d01ef03c2b65f57147939e7d6b2 (bG0 0x12b171e69eb661afb0a113323ca800030138924003)) Kq
private theorem bIQ:aj0 3 13 7 66554000000000000 0 2547076 2580225 0 0 ⟨10000,32566682716,16118,29929900000,0,0⟩:=
 buy bI9 (bH1 0x26fda09604a8800ef19a388c48d13e0000000000000000000000b0fdb39a53e48c40980e1299c1f43a794901ef03c1b0e168287939e7cc18 (bG0 0x575a7a2319897166956f00002e046b70002)) Kq
private theorem bIR:aj0 3 13 7 66554000000000000 0 2580226 2646526 0 0 ⟨10000,32566682716,16118,29929900000,0,0⟩:=
 buy bI9 (bH1 0x2519aa9603488d14ac0d593f9002b200000000000000000000007296faba484fc6407d94a2498cd3d3318f01d88395195426e87391c76008 (bG0 0xa47455ce989b759cd2c78e5b831a0e169d60e0a4d1000030121b50006)) Kq
private theorem bIS:aj0 3 13 7 66554000000000000 0 2646527 2712827 0 0 ⟨10000,32566682716,16118,29929900000,0,0⟩:=
 buy bI9 (bH1 0x224928b40267ca821dbd8b51afd2120000000000000000000000000000000000000050ff773544d46455e301982319da46b17e6ae0265685 (bG0 0x5c5b13f45c6183fb9f10623a5c0002c031e00003)) Kq
private theorem bIT:aj0 3 13 7 66554000000000000 0 2712828 2793127 0 0 ⟨10000,32566682716,16118,29929900000,0,0⟩:=
 buy bI9 (bH1 0x242d1614035701bb77f5b01288d5200000000000000000000000be2af1a147c02b005ea7aa266bded7b2b501a5e32e8844ae3670e5866c88 (bG0 0x22e39f3319837aa000002157cec001)) Kq
theorem bJs:aj0 3 13 7 66554000000000000 0 1715506 2793127 0 0 ⟨10000,32566682716,16118,29929900000,0,0⟩:=
 (aj0.bHP bIN (aj0.bHP bIU (aj0.bHP bIV (aj0.bHP bIW (aj0.bHP bIX (aj0.bHP bIY (aj0.bHP bIZ (aj0.bHP bI0 (aj0.bHP bI1 (aj0.bHP bIO (aj0.bHP bIP (aj0.bHP bIQ (aj0.bHP bIR (aj0.bHP bIS bIT))))))))))))))
private theorem bJk:bGP.af2.Valid 13 4 ⟨9,1811,2767,728,780,1062,0,16118,2160460000⟩:=⟨(bGS.bH2 Dp),by decide,by decide,by decide⟩
private theorem bJw:(bGY 3 13 7 66554000000000000 1715506 2793127 4 ⟨9,1811,2767,728,780,1062,0,16118,2160460000⟩):=bGZ bJk bJs
private theorem bJd:bGX 3 13 7 66554000000000000 1715506 2793127 4:=bJw.done Dp Kq
theorem bJo:bGX 3 13 7 66554000000000000 (131962*13) 2793127 4:=bJd
private theorem bJa:Info 3 13 7 66554000000000000 66532462382646800 66465968510 ⟨7,22,4,1,2,88386⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,357,6037423,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bI2:aj0 3 13 7 66554000000000000 0 1715506 2248720 0 0 ⟨10000,38011361048,17500,31612120000,0,0⟩:=
 buy bJa (bH1 0x2b3424560804d86f18775c4b8b7abc00000000000000000001836ae7d82a8bc162405c814dc7cad4adff540049d339d9ce74e67af24875c3 (bG0 0x301ef3580000008f6fc000)) Kq
private theorem bI3:aj0 3 13 7 66554000000000000 0 2248721 2513924 0 0 ⟨10000,38011361048,17500,31612120000,0,0⟩:=
 buy bJa (bH1 0x277de82a052a7b59dc8593e6feb86200000000000000000000bbe0a32cc2ab87af806bd5bb5db0df87df5300fb734ea1514b607939e7cc18 (bG0 0x232d0f041c1df5bc0000215e494001)) Kq
private theorem bI4:aj0 3 13 7 66554000000000000 0 2513925 2646526 0 0 ⟨10000,38011361048,17500,31612120000,0,0⟩:=
 buy bJa (bH1 0x27f7155203d5d9b1972050bb7358d600000000000000000000ba713a0ada91af6600730fcd158e66f49d32010b935c1650ecaa7af247cc18 (bG0 0x7cd00124e002b380066f800f8b0025ec005de400ec58025e6006366010bcc02e8e0086e10ca5a2c3e740b07a8a327b9726fe96a5b7e02f1fcd0b72b9080002e10d0a0014)) Kq
private theorem bI5:aj0 3 13 7 66554000000000000 0 2646527 2712827 0 0 ⟨10000,38011361048,17500,31612120000,0,0⟩:=
 buy bJa (bH1 0x22478b200267119529d57225b6432a0000000000000000000000000000000000000051071df74463239a7d01982319da4539206ae5065685 (bG0 0x5ab1c7e26d1184d59510548cb40002c031e24003)) Kq
private theorem bI6:aj0 3 13 7 66554000000000000 0 2712828 2793127 0 0 ⟨10000,38011361048,17500,31612120000,0,0⟩:=
 buy bJa (bH1 0x23680a6002fb2e0541151a7436291e0000000000000000000000000000000000000052bffcd63d0e0ea41f0198230b7ac27af06e80061fcb (bG0 0x2d4998118f280fc00000055f1c001)) Kq
theorem bJt:aj0 3 13 7 66554000000000000 0 1715506 2793127 0 0 ⟨10000,38011361048,17500,31612120000,0,0⟩:=
 (aj0.bHP bI2 (aj0.bHP bI3 (aj0.bHP bI4 (aj0.bHP bI5 bI6))))
private theorem bJl:bGP.af2.Valid 13 5 ⟨8,177,5258,213,389,1250,0,17500,2313115000⟩:=⟨bGT,by decide,by decide,by decide⟩
private theorem bJx:(bGY 3 13 7 66554000000000000 1715506 2793127 5 ⟨8,177,5258,213,389,1250,0,17500,2313115000⟩):=bGZ bJl bJt
private theorem bJe:bGX 3 13 7 66554000000000000 1715506 2793127 5:=bJx.done Dp Kq
theorem bJp:bGX 3 13 7 66554000000000000 (131962*13) 2793127 5:=bJe
private theorem bJb:Info 3 13 7 66554000000000000 66532462382646800 66465968510 ⟨7,22,4,1,2,88386⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,357,6037423,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bI7:aj0 3 13 7 66554000000000000 0 1715506 2793127 0 0 ⟨10000,36502935150,16667,31624396905,0,0⟩:=
 buy bJb (bH1 0x2dddbe040969a220258857884226820000000000000000000181ebe1cff3b652ac406e5d21f81fc2e656d20085031ffd4e74e68934e7cc18 (bG0 0x30a1bd60000000a0130000)) Kq
theorem bJu:aj0 3 13 7 66554000000000000 0 1715506 2793127 0 0 ⟨10000,36502935150,16667,31624396905,0,0⟩:=
 bI7
private theorem bJm:bGP.af2.Valid 13 6 ⟨7,0,4999,0,0,1667,0,16667,2270822415⟩:=⟨bGU,by decide,by decide,by decide⟩
private theorem bJy:(bGY 3 13 7 66554000000000000 1715506 2793127 6 ⟨7,0,4999,0,0,1667,0,16667,2270822415⟩):=bGZ bJm bJu
private theorem bJf:bGX 3 13 7 66554000000000000 1715506 2793127 6:=bJy.done Dp Kq
theorem bJq:bGX 3 13 7 66554000000000000 (131962*13) 2793127 6:=bJf
private theorem bJc:Info 3 13 7 66554000000000000 66532462382646800 66465968510 ⟨7,22,4,1,2,88386⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,357,6037423,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bI8:aj0 3 13 7 66554000000000000 0 1715506 2793127 0 0 ⟨10000,36910864980,16642,31548317656,0,0⟩:=
 buy bJc (bH1 0x32bb02520c207df99790a965aafa3c00000000000000000002011507cde87461e3806cb8a9ec4f22549c460051f306934e74e6927667cc18 (bG0 0x37b5edf4000000aadf4000)) Kq
theorem bJv:aj0 3 13 7 66554000000000000 0 1715506 2793127 0 0 ⟨10000,36910864980,16642,31548317656,0,0⟩:=
 bI8
private theorem bJn:bGP.af2.Valid 13 7 ⟨6,0,0,1850,1614,1562,0,16642,2199706276⟩:=⟨bGV,by decide,by decide,by decide⟩
private theorem bJz:(bGY 3 13 7 66554000000000000 1715506 2793127 7 ⟨6,0,0,1850,1614,1562,0,16642,2199706276⟩):=bGZ bJn bJv
private theorem bJg:bGX 3 13 7 66554000000000000 1715506 2793127 7:=bJz.done Dp Kq
theorem bJr:bGX 3 13 7 66554000000000000 (131962*13) 2793127 7:=bJg
private theorem bJh:Low 0 13 7 66554000000000000 (131962*13) 2793127:=by
 apply pack Dp Dp
 intro t hl hu
 change 3≤t at hl
 interval_cases t
 · exact bIe
 · exact bIh
 · exact bIj
 · exact bIl
 · exact bIn
private theorem bJi:Low 2 13 7 66554000000000000 (131962*13) 2793127:=by
 apply pack Dp Dp
 intro t hl hu
 change 3≤t at hl
 interval_cases t
 · exact bIf
 · exact bIi
 · exact bIk
 · exact bIm
 · exact bIo
private theorem bJj:Low 3 13 7 66554000000000000 (131962*13) 2793127:=by
 apply pack Dp Dp
 intro t hl hu
 change 3≤t at hl
 interval_cases t
 · exact bIg
 · exact bJo
 · exact bJp
 · exact bJq
 · exact bJr
theorem bIL:bGc 13 7 66554:=by
 refine bIM (j:=2793127) Dp Dp Dp ?_ ?_
 · exact⟨by decide,by decide+kernel,[⟨8191,4896,8259,137,2803342,303310962784741⟩,⟨6486,3889,6475,104,2821673,120275003138451⟩,⟨1948,1181,1947,31,2874522,1003520319684⟩,⟨1252,771,1262,20,2988526,179347494932⟩,⟨2318,1487,2368,37,3165880,2385524668908⟩,⟨2250,1515,2361,36,3503095,2494747894406⟩,⟨10120,7135,10733,162,3565520,1159746032215043⟩],by decide+kernel⟩
 exact⟨bJh,fun _=>bJi,fun _=>bJj⟩
end aaa.adI.bGP
end
section
namespace aaa.adI.bGP
open aap bF8 bF1
theorem bJA:bGQ.Net 132178 11 3451 4421 1064 0 0 0 15486 2160360000:=bGQ.bGW 0x2801ce1cc00001e3f00c0081734000009c4020012f28000001e3f00400229a800840428004001e3e8000004e202c01304f8419038b500c004c69416bc0fbe00c003d6f83e3011a30080022e8045140850004000ab68000011a3 Kq
theorem bJB:bGQ.Net 132178 10 1620 1567 1268 1250 1009 0 16344 2160360000:=bGQ.bGW 0x34024b0b80fa0280a0740441e4815006e1a02c019c13009c42981004001e7bc000004e2014007882400001fec00400173ac000006a200c00358140df01aaf008001e2b02c0411ca0040009f300000132a Kq
theorem bJC:bGQ.Net 132178 9 2578 3768 1470 714 0 0 16666 2202878548:=bGQ.bGW 0x40026678000003e801400a421800001740004001f5f0000004e2004001a910049c05be00400190f8080805be00c003f1c84060113a0040010a90230405be004000ba0000000fd0 Kq
theorem bJD:bGQ.Net 132178 8 0 5659 0 321 1340 0 17641 2331752098:=bGQ.bGW 0x40022bf0000004ec00400206c0026c053c004001e82007a8053c004001b4901130053c00400175c014f0053c0040010ea02eb8053c004000e4c000000a78 Kq
theorem bJE:bGQ.Net 132178 7 0 0 2359 1616 1222 0 16814 2222440892:=bGQ.bGW 0x9c050958c418cb4a400c004b1f40000138800c00490180000144d0040012568000009c4004000c8980ca00dfd004000a268000012c3 Kq
theorem bJF:bGQ.Net 132178 10 2627 1567 2278 1250 0 0 16345 2160449410:=bGQ.bGW 0x3402484bc0fa0280a020012f50806041e0a02c019ba4c09c42981004001e7c8000004e2008003034c00000cc500c0045afc000013e70040011d5404a008e6008001e2a02c0411cc0040009f3800001329 Kq
theorem bJG:bGQ.Net 132178 10 1412 1529 1261 1090 1149 0 16119 2160425735:=bGQ.bGW 0x34024311009a028ea00c006f42c00c80b9a02c019784403842a71004001e7c8000004e202800f4c8400003ef700c0046654000013a5004001161c01e0096a008001da6028ec12d40040009d280000136b Kq
theorem bJH:bGQ.Net 132178 10 950 0 2077 0 1632 0 13709 2160360000:=bGQ.bGW 0x4803452c40000358d04002a0b140000358d038020b5740000358d0300186adc0000358d004001d970000004e200c00468f80000138801800702500000358d01000358d00000358d0040009c4000001388 Kq
theorem bJI:bGQ.Net 132178 10 1201 1306 2056 0 1127 0 14489 2160367575:=bGQ.bGW 0x4803268a00000389904002830840000389903801f2734000038990300176b6c00003899028010cd840000389900c00474e000001388018006b8a00000389900c00285681b74254d0040009c4000001388 Kq
end aaa.adI.bGP
end
section
open aaa.aap.bF8 (bG0 bH1)
namespace aaa.adI.bGP
open aap bF8 bF1
private theorem bJK:Info 0 14 7 67504000000000000 67504000000000000 67430776276 ⟨6,13,5,1,1,88269⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,182,3073597,82000,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bJJ:aj0 0 14 7 67504000000000000 0 1847468 2841730 0 0 ⟨10000,32970298632,15486,31629380000,0,0⟩:=
 buy bJK (bH1 0x2661c46c03283a73c1764242b2a860000000000000000000011a598716aedbda80004ed70ffda2445d5af4006443108ad421da754547cc18 (bG0 0xbee4010820017c2c023f5803a3140674540d21b90f8b970a7c5a081962f0bdc6f3800030116cd800a)) (by decide+kernel)
theorem bJO:aj0 0 14 7 67504000000000000 0 1847468 2841730 0 0 ⟨10000,32970298632,15486,31629380000,0,0⟩:=
 bJJ
private theorem bJM:bGP.af2.Valid 14 3 ⟨11,3451,4421,1064,0,0,0,15486,2160460000⟩:=⟨(bJA.bH2 (by decide)),by decide,by decide,by decide⟩
private theorem bJP:(bGY 0 14 7 67504000000000000 1847468 2841730 3 ⟨11,3451,4421,1064,0,0,0,15486,2160460000⟩):=bGZ bJM bJO
private theorem bJL:bGX 0 14 7 67504000000000000 1847468 2841730 3:=bJP.done (by decide) (by decide+kernel)
theorem bJN:bGX 0 14 7 67504000000000000 (131962*14) 2841730 3:=bJL
end aaa.adI.bGP
end
section
open aaa.aap.bF8 (bG0 bH1)
namespace aaa.adI.bGP
open aap bF8 bF1
private theorem bJ7:Info 0 14 7 67504000000000000 67504000000000000 67430776276 ⟨6,13,5,1,1,88269⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,182,3073597,82000,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bJQ:aj0 0 14 7 67504000000000000 0 1847468 2096426 0 0 ⟨10000,35175107744,16344,32090360000,0,0⟩:=
 buy bJ7 (bH1 0x1fc1e07c02c45c89536d98abd3f0a0000000000000000000009c7934a3e0af86154027628977d39c6da8310036b2b044c764de5ed8471868 (bG0 0x21ba31040000006ea80000)) Kq
private theorem bJZ:aj0 0 14 7 67504000000000000 0 2096427 2219394 0 0 ⟨10000,35175107744,16344,32090360000,0,0⟩:=
 buy bJ7 (bH1 0x23bfebb202feb5d755d39f99a86b2800000000000000000000eddf837bfdfbb66fc040dbc9dc66ae60cbc60057530075d274926c9d87cc18 (bG0 0x1fccf4155b41b0566410ffe2440002a132b04003)) Kq
private theorem bJ0:aj0 0 14 7 67504000000000000 0 2219395 2280878 0 0 ⟨10000,35175107744,16344,32090360000,0,0⟩:=
 buy bJ7 (bH1 0x238c3570027fc7c03e53c3100a2ed200000000000000000000cc7f8e860ac5ab920049b5089c171c525f5c0091431909df22b66d6fe7cc18 (bG0 0x6d10010020025c4005a4800d9d00214600528c00cfe8021630057c200ecd40294896ae3328ed4e39aa44ad96aa19d676917b33c6616026df068b0918c40002e10b9b4014)) Kq
private theorem bJ1:aj0 0 14 7 67504000000000000 0 2280879 2311620 0 0 ⟨10000,31176476188,14489,32090360000,0,0⟩:=
 buy bJ7 (bH1 0x236cd8f8029131ab96c38fba4f47ee000000000000000000009d19f318211521db4055b6b479ffb04983c000ef7340bfdfce906e5527cc18 (bG0 0x492000b34001be800467000b5e19ce2c1763f823bff06321911ca84354128a7310228000766e45926868038eb048b50847c0002e10e4d8010)) Kq
private theorem bJ2:aj0 0 14 7 67504000000000000 0 2311621 2326991 0 0 ⟨10000,35175107744,16344,32090360000,0,0⟩:=
 buy bJ7 (bH1 0x235dca080274a17aecd25cf82623a2000000000000000000000091c5afe1639cae4077ba32ac2e49975c4101e023a580e0a29c6eec07cc09 (bG0 0x198032006a00ce01a0034006c00d801b4037006e00d801d4037007200e401d003b807400ec01e003c007b00f801e803f008100fc01f80420082010a0210043008801120228046008c0118024c04700920124025004c80960130027004d809e013c027805100a5014c029005400aa015602b805700b0016a02c805b00b6017402f405e00be0180031c06200c6018c034006680d001a0035006b00d901b4036807100e301c4039807400ee01de03c007900f801f203e807f01000208041c085010c0220044808b811a023404800928126025404b00980137026c04f809e0146028e05300a7015402b205700af016402d405bc0b9017402f8060c0c2018a031c06500cd81a0034406a00d801b9037007080e201d103a407680ef01e603e607c80fd02020416084010b0220044c08cc11b023e048c094812c826204d409d01408286051c0a6815302b3056c0b1016702da05d20bb817e030a06320c78198033a06940d641b2037207080e4c1d003ae07800f401f283f008041050213043f0894118023a048b093c12c026404de09f21430292053e0ab215b82c505a60b8017842fd06160c6c195033e86940d701b7038187220e8c1db83cc07c30fd0204041e086c113a232047c092a12ca26484e30a00147c29e45590aee16642de45da0bfa188832386708d261af037207120e811da43cb87cb0ffd20b0430889811a0243e4a18982138228225218a8a15a02c705b64bb3180a31586578d0c9abe36f47108e889dce3d447df9030215544648c99210252c4c8a9d0942e2986557aaf6968a2e545f54c43d92633b26a48dabdc06398c7638f2d9f35bfe8831d0cf227f46d190cd28b25ff4de19f09454a98d54faadcb61fad225c16bbe37de309162c6c8e9989f3b968e4d491aecb68cee12de5dc1338b2f206e595cde3a0f74c7e9d1d4b0000034a0ac89be40001e100b80166)) Kq
private theorem bJ3:aj0 0 14 7 67504000000000000 0 2326992 2342361 0 0 ⟨10000,35175107744,16344,32090360000,0,0⟩:=
 buy bJ7 (bH1 0x235f754a0282dbee48e7a9bc114ee000000000000000000000002f4acc42013c934076fab76cdcf3c15d6d01e023a2ebe2680a6eec07c17e (bG0 0xa5a402cf700c3d80356f00e9ec04024011a5404de70158f005fd701ab7c0779e0219fc097e302b1400c4970385f41042c04b90c1619706831c1ef4809485c2cf530dbf704407115454c6b9d02266a4b16bf397411291f75ec6b5d685a8baece00d517d8afd15a80002c106cf8024)) Kq
private theorem bJ4:aj0 0 14 7 67504000000000000 0 2342362 2357732 0 0 ⟨10000,35175107744,16344,32090360000,0,0⟩:=
 buy bJ7 (bH1 0x2375d3f80298fc443b59edb3f24abc00000000000000000000006cccfb668227aa407936fd2a6e042e9a9201e1e3a8d9e1df306f3467cc18 (bG0 0x8b0101432e02f51c06fd3810ac30283160620f40f26e8260790611980fce7c2a1ad87318b1440463ae53cb122ea241ff6ae923412cfe0275d090b40edb40002e10bcb4014)) Kq
private theorem bJ5:aj0 0 14 7 67504000000000000 0 2357733 2373103 0 0 ⟨10000,35175107744,16344,32090360000,0,0⟩:=
 buy bJ7 (bH1 0x23ab5fd002c5f36cf3c1dfd8dd88be00000000000000000000000b40c7275f78b7007b0bddfd1d0777bd1e01e473ab3c67793c6fcc67cc18 (bG0 0x13fc20366760993a81c2130571861206804106cd03ee1c69ac2071cd0a8c8852680002e015bd400a)) Kq
private theorem bJ6:aj0 0 14 7 67504000000000000 0 2373104 2403845 0 0 ⟨10000,35175107744,16344,32090360000,0,0⟩:=
 buy bJ7 (bH1 0x2405c39802b20583a008fbe38e12ce000000000000000000000046e497b0b02cfe807d43919ffa5d9134db01e703ab0ce25d3870fd47c17e (bG0 0x8aeb0142fe02f4a806fc8810aad0282fa0620c00f2778260bb0612b00fd2f42a2c18735b714507c3b2ae4b24efa295076c586d4717a60284d6c8b580dac0002e10bfbc014)) Kq
private theorem bJR:aj0 0 14 7 67504000000000000 0 2403846 2434587 0 0 ⟨10000,35175107744,16344,32090360000,0,0⟩:=
 buy bJ7 (bH1 0x20e0cd2601d6e1c2d06f5814789b30000000000000000000000077b7b1144aeb098054f16259815d72ba2901ba035075da8e86671f06f928 (bG0 0x3fa8012804056b20199c407a31024d400b3b60378b8116e40590981cfe509a85434d3b129a486c50728c7f4fcec362f4ba54ab5024b5bf8a5fddbc0002c00af00014)) Kq
private theorem bJS:aj0 0 14 7 67504000000000000 0 2434588 2465329 0 0 ⟨10000,35175107744,16344,32090360000,0,0⟩:=
 buy bJ7 (bH1 0x206dd3f801d737712b9072de7c162c00000000000000000000000000000000000000535224b4c5bcdff99b01b7b351d2d54a1465c266f928 (bG0 0x839f8166aa03f39a0ba160242010783f99b5bfa6f4dadf4839006b0f178af394700002e113c9800a)) Kq
private theorem bJT:aj0 0 14 7 67504000000000000 0 2465330 2496071 0 0 ⟨10000,35175107744,16344,32090360000,0,0⟩:=
 buy bJ7 (bH1 0x1ec546ac0178e171f4d26c9fd3f1800000000000000000000000023047554b81444041cbeee4e3347dac5d01903316fcd5b06a607fe6828b (bG0 0x8364c165dd83f0a30b95ba23ed24774639b041d6cf0b7e17616063d7f10a9a41ac0002e112c3800a)) Kq
private theorem bJU:aj0 0 14 7 67504000000000000 0 2496072 2526813 0 0 ⟨10000,35175107744,16344,32090360000,0,0⟩:=
 buy bJ7 (bH1 0x1eee65ba01b6f52e078620b9427b4a00000000000000000000006c17c77de22ca1004230b209811d074b0a01903315e3d5b06a61032679b1 (bG0 0x42e5fbc640f6159e8ad0f5494980002e12d460003)) Kq
private theorem bJV:aj0 0 14 7 67504000000000000 0 2526814 2588296 0 0 ⟨10000,35175107744,16344,32090360000,0,0⟩:=
 buy bJ7 (bH1 0x1f24322001899864e5f58dab88ea8a00000000000000000000003593eac395b3c4c0417f3b6d8edea529c70190330d464d6f8861ca865685 (bG0 0x2de3413a7b496eea55b0b7e182a0c0a3298bb5e2140002c01c860006)) Kq
private theorem bJW:aj0 0 14 7 67504000000000000 0 2588297 2649780 0 0 ⟨10000,35175107744,16344,32090360000,0,0⟩:=
 buy bJ7 (bH1 0x2140144202101dc0bebefbbb574bcc000000000000000000000021fa0728e522c8804e46faac5854b9ae3d01a34322b04b63dc6884a66c88 (bG0 0x3a8dfb999b3217d3d6a8fe4c24c0002e130c6c003)) Kq
private theorem bJX:aj0 0 14 7 67504000000000000 0 2649781 2711263 0 0 ⟨10000,35175107744,16344,32090360000,0,0⟩:=
 buy bJ7 (bH1 0x22e104b4025b0493225a964d1298b00000000000000000000000000000000000000057c4deb0a3ac278946019db32484cad2e06db3c66c88 (bG0 0x39a5db968d261929bbd10819ed80002e133320003)) Kq
private theorem bJY:aj0 0 14 7 67504000000000000 0 2711264 2841730 0 0 ⟨10000,35175107744,16344,32090360000,0,0⟩:=
 buy bJ7 (bH1 0x21b78fb801bfe080daf886297d564e00000000000000000000002ea2c0484fbf3ac0540b8174e89b383a9b019ab32c764b63dc6a00866c88 (bG0 0x678500f0e60234dc0538580c78501e1c60499800b66d81cb4d0499720c0a34204a485915b0fe0a42f0d7c917a59d513d61140f3a32d6029eb2f898beb340002e10b3e0014)) Kq
private theorem bKc:bGP.af2.Valid 14 4 ⟨10,1620,1567,1268,1250,1009,0,16344,2160460000⟩:=
 ⟨(bJB.bH2 (by decide)),by decide,by decide,by decide⟩
private theorem bKa:aj0 0 14 7 67504000000000000 0 1847468 2280878 0 0 ⟨10000,35175107744,16344,32090360000,0,0⟩:=
 (aj0.bHP bJQ (aj0.bHP bJZ bJ0))
private theorem bKb:bGX 0 14 7 67504000000000000 1847468 2280878 4:=
 (bGZ bKc bKa).done (by decide) Kq
private theorem bKf:bGP.af2.Valid 14 4 ⟨10,1201,1306,2056,0,1127,0,14489,2160460000⟩:=
 ⟨(bJI.bH2 (by decide)),by decide,by decide,by decide⟩
private theorem bKd:aj0 0 14 7 67504000000000000 0 2280879 2311620 0 0 ⟨10000,31176476188,14489,32090360000,0,0⟩:=
 bJ1
private theorem bKe:bGX 0 14 7 67504000000000000 2280879 2311620 4:=
 (bGZ bKf bKd).done (by decide) Kq
private theorem bKi:bGP.af2.Valid 14 4 ⟨10,1620,1567,1268,1250,1009,0,16344,2160460000⟩:=
 ⟨(bJB.bH2 (by decide)),by decide,by decide,by decide⟩
private theorem bKg:aj0 0 14 7 67504000000000000 0 2311621 2841730 0 0 ⟨10000,35175107744,16344,32090360000,0,0⟩:=
 (aj0.bHP (aj0.bHP (aj0.bHP (aj0.bHP (aj0.bHP (aj0.bHP bJ2 bJ3) bJ4) (aj0.bHP bJ5 bJ6)) (aj0.bHP bJR bJS)) (aj0.bHP (aj0.bHP bJT bJU) bJV)) (aj0.bHP (aj0.bHP bJW bJX) bJY))
private theorem bKh:bGX 0 14 7 67504000000000000 2311621 2841730 4:=
 (bGZ bKi bKg).done (by decide) Kq
private theorem bJ8:bGX 0 14 7 67504000000000000 1847468 2841730 4:=
 bGX.join bKb (bGX.join bKe bKh)
theorem bJ9:bGX 0 14 7 67504000000000000 (131962*14) 2841730 4:=bJ8
end aaa.adI.bGP
end
section
open aaa.aap.bF8 (bG0 bH1)
namespace aaa.adI.bGP
open aap bF8 bF1
private theorem bK1:Info 0 14 7 67504000000000000 67504000000000000 67430776276 ⟨6,13,5,1,1,88269⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,182,3073597,82000,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bKD:aj0 0 14 7 67504000000000000 0 1847468 2841730 0 0 ⟨10000,37653946520,16666,32933106932,0,0⟩:=
 buy bK1 (bH1 0x2874f4f60685d3c05904e2cf18f85a0000000000000000000105573bec2488fd9f406b333debf0d5ac5f8800b9d33bdbdcbf887d8b47cc18 (bG0 0x2959e34c0000009278c000)) Kq
theorem bLZ:aj0 0 14 7 67504000000000000 0 1847468 2841730 0 0 ⟨10000,37653946520,16666,32933106932,0,0⟩:=
 bKD
private theorem bLy:bGP.af2.Valid 14 5 ⟨9,2578,3768,1470,714,0,0,16666,2202878548⟩:=⟨bJC,by decide,by decide,by decide⟩
private theorem bMf:(bGY 0 14 7 67504000000000000 1847468 2841730 5 ⟨9,2578,3768,1470,714,0,0,16666,2202878548⟩):=bGZ bLy bLZ
private theorem bLh:bGX 0 14 7 67504000000000000 1847468 2841730 5:=bMf.done Dp Kq
theorem bLJ:bGX 0 14 7 67504000000000000 (131962*14) 2841730 5:=bLh
private theorem bK4:Info 0 14 7 67504000000000000 67504000000000000 67430776276 ⟨6,13,5,1,1,88269⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,182,3073597,82000,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bKG:aj0 0 14 7 67504000000000000 0 1847468 2342361 0 0 ⟨10000,41106799836,17641,34382656784,0,0⟩:=
 buy bK4 (bH1 0x259b58a60514dd4f30ca490e1fa12400000000000000000001153a3c1da4d6544f40439d1ccf2202fc42c20044c2fa924e74e67150a7cc18 (bG0 0x279674bc00000084348000)) Kq
private theorem bKH:aj0 0 14 7 67504000000000000 0 2342362 2588296 0 0 ⟨10000,41106799836,17641,34382656784,0,0⟩:=
 buy bK4 (bH1 0x26cbb39e03f7e50a4dc0edc017991800000000000000000000a35aab002b1cbd870072d1e6811fc5cf74b4011ca3613bdfe0687939e7cc18 (bG0 0xfcd1ae0485de1b5c4d112c0853c0003013892c003)) Kq
private theorem bKI:aj0 0 14 7 67504000000000000 0 2588297 2649780 0 0 ⟨10000,41106799836,17641,34382656784,0,0⟩:=
 buy bK4 (bH1 0x20a2078201f5a25a5a8fdfadc387600000000000000000000000c08237e21f4cc0004b159b9168680931aa019db3200f4c69b2668b066c88 (bG0 0x3b7eb79e431a174b8728faffe400002e12fdac003)) Kq
private theorem bKJ:aj0 0 14 7 67504000000000000 0 2649781 2711263 0 0 ⟨10000,41106799836,17641,34382656784,0,0⟩:=
 buy bK4 (bH1 0x22a5b228020e919562fcb89c0bf0020000000000000000000000408674a272fba1005c21e80c2d755c589901a3433b994bcfe06cf206a400 (bG0 0xe41d04dd701b8310a28d43f7881aa858c569867d143e8c9307a41530acd42f40002c0152f400a)) Kq
private theorem bKK:aj0 0 14 7 67504000000000000 0 2711264 2841730 0 0 ⟨10000,41106799836,17641,34382656784,0,0⟩:=
 buy bK4 (bH1 0x232145da020caf1fcd4efd4c013e44000000000000000000000000000000000000005bbbd0d4f2dbc1f62d01a34330cc4ad2e06e80066c88 (bG0 0x6f4f812ff7835bc809ed9a1f0a386874f983d62668f2bf462da07d5fd58accbb500002e1157c800a)) Kq
theorem bL2:aj0 0 14 7 67504000000000000 0 1847468 2841730 0 0 ⟨10000,41106799836,17641,34382656784,0,0⟩:=
 (aj0.bHP bKG (aj0.bHP bKH (aj0.bHP bKI (aj0.bHP bKJ bKK))))
private theorem bLB:bGP.af2.Valid 14 6 ⟨8,0,5659,0,321,1340,0,17641,2331752098⟩:=⟨bJD,by decide,by decide,by decide⟩
private theorem bMi:(bGY 0 14 7 67504000000000000 1847468 2841730 6 ⟨8,0,5659,0,321,1340,0,17641,2331752098⟩):=bGZ bLB bL2
private theorem bLk:bGX 0 14 7 67504000000000000 1847468 2841730 6:=bMi.done Dp Kq
theorem bLM:bGX 0 14 7 67504000000000000 (131962*14) 2841730 6:=bLk
private theorem bK6:Info 0 14 7 67504000000000000 67504000000000000 67430776276 ⟨6,13,5,1,1,88269⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,182,3073597,82000,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bKQ:aj0 0 14 7 67504000000000000 0 1847468 2841730 0 0 ⟨10000,39608686664,16814,33907166244,0,0⟩:=
 buy bK6 (bH1 0x2f96976a0a2ca6c8886ad1c95c87c200000000000000000001f5655fc7af671cf7406776f823b268339e770044c300984e74e68fd907cc18 (bG0 0x31ef09d0000000a7d38000)) Kq
theorem bL4:aj0 0 14 7 67504000000000000 0 1847468 2841730 0 0 ⟨10000,39608686664,16814,33907166244,0,0⟩:=
 bKQ
private theorem bLD:bGP.af2.Valid 14 7 ⟨7,0,0,2359,1616,1222,0,16814,2222440892⟩:=⟨bJE,by decide,by decide,by decide⟩
private theorem bMk:(bGY 0 14 7 67504000000000000 1847468 2841730 7 ⟨7,0,0,2359,1616,1222,0,16814,2222440892⟩):=bGZ bLD bL4
private theorem bLm:bGX 0 14 7 67504000000000000 1847468 2841730 7:=bMk.done Dp Kq
theorem bLO:bGX 0 14 7 67504000000000000 (131962*14) 2841730 7:=bLm
private theorem bKS:Info 2 14 7 67504000000000000 67504000000000000 67430776276 ⟨7,26,9,2,2,88283⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,202,3415108,147600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bKj:aj0 2 14 7 67504000000000000 0 1847468 2342361 0 0 ⟨10000,32970298632,15486,31629380000,0,0⟩:=
 buy bKS (bH1 0x1585e332037386a04485f47c175a2400000000000000000000c13a6122c753686d404fd9a8573b62dc262800b8932b103cb9e06eec07cc18 (bG0 0x1a62cafc0000008168c000)) Kq
private theorem bKk:aj0 2 14 7 67504000000000000 0 2342362 2588296 0 0 ⟨10000,32970298632,15486,31629380000,0,0⟩:=
 buy bKS (bH1 0x17256ed60458801456056bfb6629b80000000000000000000136fd985abf9351b140700cc2ce0f13f4386f00a61368d9af00a27af24875c3 (bG0 0x217ed2a795bec3cc0000215f9fc001)) Kq
private theorem bKl:aj0 2 14 7 67504000000000000 0 2588297 2841730 0 0 ⟨10000,32970298632,15486,31629380000,0,0⟩:=
 buy bKS (bH1 0x431e7fd0e95c61190ce95c20c294ea00000000000000000057d063acd711f6f45297e784e5a44397916ea1013868e781d7ccf5668db68ab8 (bG0 0x13fd40163ea018d7401bdc001f60e0237f80285d002e2460350b803d5d6047748053d2c0631c60762a408e3700ace0a0d4610107f2014c00a1a6b30220b4a2c53a43a25fc4c60266362087e235898dd7a101abad628f180500003021be3001c)) Kq
theorem bLQ:aj0 2 14 7 67504000000000000 0 1847468 2841730 0 0 ⟨10000,32970298632,15486,31629380000,0,0⟩:=
 (aj0.bHP bKj (aj0.bHP bKk bKl))
private theorem bLo:bGP.af2.Valid 14 3 ⟨11,3451,4421,1064,0,0,0,15486,2160460000⟩:=⟨(bJA.bH2 Dp),by decide,by decide,by decide⟩
private theorem bL6:(bGY 2 14 7 67504000000000000 1847468 2841730 3 ⟨11,3451,4421,1064,0,0,0,15486,2160460000⟩):=bGZ bLo bLQ
private theorem bK8:bGX 2 14 7 67504000000000000 1847468 2841730 3:=bL6.done Dp Kq
theorem bLF:bGX 2 14 7 67504000000000000 (131962*14) 2841730 3:=bK8
private theorem bKU:Info 2 14 7 67504000000000000 67504000000000000 67430776276 ⟨7,26,9,2,2,88283⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,202,3415108,147600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bKp:aj0 2 14 7 67504000000000000 0 1847468 2096426 0 0 ⟨10000,35178006812,16345,32090360000,0,0⟩:=
 buy bKU (bH1 0x1c515a260b9dbf61018bfca253b2f8000000000000000000033961645be5e9beab01090d982c0fa35bbb4c00b3944fd2b0fd8697000afc80 (bG0 0x219bebac000000b02ac000)) Kq
theorem bLS:aj0 2 14 7 67504000000000000 0 1847468 2096426 0 0 ⟨10000,35178006812,16345,32090360000,0,0⟩:=
 bKp
private theorem bLq:bGP.af2.Valid 14 4 ⟨10,2627,1567,2278,1250,0,0,16345,2160460000⟩:=⟨(bJF.bH2 Dp),by decide,by decide,by decide⟩
private theorem bL8:(bGY 2 14 7 67504000000000000 1847468 2096426 4 ⟨10,2627,1567,2278,1250,0,0,16345,2160460000⟩):=bGZ bLq bLS
private theorem bLa:bGX 2 14 7 67504000000000000 1847468 2096426 4:=bL8.done Dp Kq
private theorem bKV:Info 2 14 7 67504000000000000 67504000000000000 67430776276 ⟨7,26,9,2,2,88283⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,202,3415108,147600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bKq:aj0 2 14 7 67504000000000000 0 2096427 2219394 0 0 ⟨10000,34700551076,16119,32090360000,0,0⟩:=
 buy bKV (bH1 0x1c426f3a08c53a7e2f6ef6b5c8593400000000000000000002d349ad64313559ba011f560f059e0e13e99200ecc467fd3f4f70972c0afc80 (bG0 0x9a0980d1eb01279001b0db8298f0043a0a875a949e2e8628708b9023513513772a580003011d65000a)) Kq
private theorem bKr:aj0 2 14 7 67504000000000000 0 2219395 2280878 0 0 ⟨10000,34700551076,16119,32090360000,0,0⟩:=
 buy bKV (bH1 0x1cada054098a1baf21cb2986711dc400000000000000000002a4839af82e8451fbc149895cbe776806bd8f0126e4824046da349c456afc80 (bG0 0x4205e02d312020025817a060125a962b34f94c027e115288cade28c90233b8194d1f9b00003221e62800a)) Kq
private theorem bKs:aj0 2 14 7 67504000000000000 0 2280879 2311620 0 0 ⟨10000,34700551076,16119,32090360000,0,0⟩:=
 buy bKV (bH1 0x1c8a95ae094bcde87534c753d6b12c0000000000000000000293b0afdae43a7079c14e6937b6e1547bf8c90131548827c708349c456afc80 (bG0 0x1c78c084cf0270840b91f03766410c170520d41971d0802142900b0d5e3dc51c9ec4e1d06d314c998560d9963e25dbac0b778b96009fde7949a2d340002c11092c014)) Kq
private theorem bKt:aj0 2 14 7 67504000000000000 0 2311621 2326991 0 0 ⟨10000,34700551076,16119,32090360000,0,0⟩:=
 buy bKV (bH1 0x1c04329c0915f57f4e9a13c9e994a0000000000000000000021a028f752197584181686ff7e695ef66f1fe017654a5ae4bfdbc9c456afc80 (bG0 0x52800a900150002ac0057800b200166002d4005c000bb001760030c0060000c500192003300066800d1001a80035c006c800dd001c4003840075800e8001de003c4007b000f9001fa0040c0081001090021a00448008a8011b0023c0048c00938012d00260004d4009e801400028a0053400a900155002b60059400b30016f002ea005f000c08018b003200065400d0801a700358006d400df801c60039a0076400ef001e9003e6007f4010100211004360089001168023d0048800944012e8026b004e400a1401478029e0055600af40163002db005d200bdc01840031b0065a00cf001a880365006e800e3401d0803b70079800f8df2c893b12024a204a54096c0132d026ee04f0c0a040146502962053f00aad815ad02bf4059740b5a8170f02ec405f2c0c1281880031d6065340cd401a1b0350a06b9c0da601bc503862072600e8981d8503bdc079d40f7481f6303fa008174106b8214c043b608964116b02369047e2091cc127a0259104c2a09a70139d827c7050980a3c414c482a17055440ad2c15ef82c6a05a320b6bc171e02eeb05f1a0c07c185903163063fe0ca2019a1833d7068d00d46c1add8365106db80de3c1c12838ac072ba0e7c41d3a03b210776e0f0fc1e5f03d6707bce0f9881f8283f7f07fdc1022c208484179083b8109ac21688432a0876611034222c044d708a5e115f422db0462308cc211a4023768472308e7c11e4423de847dd08fcc1209446ca8046c0000290000000153d8e9c000262019580e4)) Kq
private theorem bKv:aj0 2 14 7 67504000000000000 0 2326992 2334676 0 0 ⟨10000,34700551076,16119,32090360000,0,0⟩:=
 buy bKV (bH1 0x2889463a3078583e06a5f08cde95d4000000000000000000000ab6253900fc79668996060fe360f09858a603fe67be46f615daeca190879b (bG0 0x2e33606c4820ff67a25e3505a8210d985e20d9324fad10c1ac01d648d46fb3ca98ef98de9e38e9fd7e1874101604e420b9e2200002e21eac8010)) Kq
private theorem bKw:aj0 2 14 7 67504000000000000 0 2334677 2342361 0 0 ⟨10000,34700551076,16119,32090360000,0,0⟩:=
 buy bKV (bH1 0x283a14142dfcc1c29a045f94800ee4000000000000000000040981a6b0b401b8c98841676596a7100117fd0342875be6f55804e96c504e3e (bG0 0x9c1ad06b6080fd342258ca859ab90d76bd20824c4ed0c8bf73a9d0726460c10a72e2d87e923801447c039e1015a167a0668e440002e21e420010)) Kq
private theorem bKu:aj0 2 14 7 67504000000000000 0 2326992 2342361 0 0 ⟨10000,34700551076,16119,32090360000,0,0⟩:=
 (aj0.bHP bKv bKw)
theorem bLT:aj0 2 14 7 67504000000000000 0 2096427 2342361 0 0 ⟨10000,34700551076,16119,32090360000,0,0⟩:=
 (aj0.bHP bKq (aj0.bHP bKr (aj0.bHP bKs (aj0.bHP bKt bKu))))
private theorem bLr:bGP.af2.Valid 14 4 ⟨10,1412,1529,1261,1090,1149,0,16119,2160460000⟩:=⟨(bJG.bH2 Dp),by decide,by decide,by decide⟩
private theorem bL9:(bGY 2 14 7 67504000000000000 2096427 2342361 4 ⟨10,1412,1529,1261,1090,1149,0,16119,2160460000⟩):=bGZ bLr bLT
private theorem bLb:bGX 2 14 7 67504000000000000 2096427 2342361 4:=bL9.done Dp Kq
private theorem bKW:Info 2 14 7 67504000000000000 67504000000000000 67430776276 ⟨7,26,9,2,2,88283⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,202,3415108,147600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bKx:aj0 2 14 7 67504000000000000 0 2342362 2588296 0 0 ⟨10000,29257563212,13709,32090360000,0,0⟩:=
 buy bKW (bH1 0x1875969404eeb2bf11d24c9c44a70800000000000000000001682c5d114f16787dc06e66b90490e2c5a5b20081f362d2adbe847c7e4892c0 (bG0 0x2176bab298a147ac00002160d3c001)) Kq
private theorem bKy:aj0 2 14 7 67504000000000000 0 2588297 2841730 0 0 ⟨10000,29257563212,13709,32090360000,0,0⟩:=
 buy bKW (bH1 0x1dced1a6098de63900429c3e163dfc0000000000000000000254250408ecb97f25c0919522beeed417e23f00666375dbadbe84905768dcc7 (bG0 0x267f2dac000000a865c000)) Kq
theorem bLU:aj0 2 14 7 67504000000000000 0 2342362 2841730 0 0 ⟨10000,29257563212,13709,32090360000,0,0⟩:=
 (aj0.bHP bKx bKy)
private theorem bLs:bGP.af2.Valid 14 4 ⟨10,950,0,2077,0,1632,0,13709,2160460000⟩:=⟨(bJH.bH2 Dp),by decide,by decide,by decide⟩
private theorem bMa:(bGY 2 14 7 67504000000000000 2342362 2841730 4 ⟨10,950,0,2077,0,1632,0,13709,2160460000⟩):=bGZ bLs bLU
private theorem bLc:bGX 2 14 7 67504000000000000 2342362 2841730 4:=bMa.done Dp Kq
theorem bLH:bGX 2 14 7 67504000000000000 (131962*14) 2841730 4:=(bGX.join bLa (bGX.join bLb bLc))
private theorem bK2:Info 2 14 7 67504000000000000 67504000000000000 67430776276 ⟨7,26,9,2,2,88283⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,202,3415108,147600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bKE:aj0 2 14 7 67504000000000000 0 1847468 2841730 0 0 ⟨10000,37653946520,16666,32933106932,0,0⟩:=
 buy bK2 (bH1 0x1b929d9a0787159a55a99ab82b4e420000000000000000000176fdfc7b75d068748094fff8eff85d87c65e00c4b37fbbce74e68934e875c3 (bG0 0x22db4e18000000a0134000)) Kq
theorem bL0:aj0 2 14 7 67504000000000000 0 1847468 2841730 0 0 ⟨10000,37653946520,16666,32933106932,0,0⟩:=
 bKE
private theorem bLz:bGP.af2.Valid 14 5 ⟨9,2578,3768,1470,714,0,0,16666,2202878548⟩:=⟨bJC,by decide,by decide,by decide⟩
private theorem bMg:(bGY 2 14 7 67504000000000000 1847468 2841730 5 ⟨9,2578,3768,1470,714,0,0,16666,2202878548⟩):=bGZ bLz bL0
private theorem bLi:bGX 2 14 7 67504000000000000 1847468 2841730 5:=bMg.done Dp Kq
theorem bLK:bGX 2 14 7 67504000000000000 (131962*14) 2841730 5:=bLi
private theorem bK5:Info 2 14 7 67504000000000000 67504000000000000 67430776276 ⟨7,26,9,2,2,88283⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,202,3415108,147600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bKL:aj0 2 14 7 67504000000000000 0 1847468 2342361 0 0 ⟨10000,41106799836,17641,34382656784,0,0⟩:=
 buy bK5 (bH1 0x19e175ec05c4ab593c73e68e07fb72000000000000000000012ffd9ab6064144f2c06e7c9f901620d6164900a96363134e74e67af24875c3 (bG0 0x2203e7e40000008f6fc000)) Kq
private theorem bKM:aj0 2 14 7 67504000000000000 0 2342362 2588296 0 0 ⟨10000,41106799836,17641,34382656784,0,0⟩:=
 buy bK5 (bH1 0x1584b8040394b32f849ca1321a4d4e00000000000000000000a5c208e61832e21900727bcb6c39fefde7a9011a036005b5cd86794f47cc18 (bG0 0x1150ce7613ec85ec0000215e5a0001)) Kq
private theorem bKN:aj0 2 14 7 67504000000000000 0 2588297 2649780 0 0 ⟨10000,41106799836,17641,34382656784,0,0⟩:=
 buy bK5 (bH1 0x116ae42401c13d1ded0b343974d0c40000000000000000000000ab79309d38c23c404afab84a1d52de24d4019db3200f2f634e6676266c88 (bG0 0x1105d3fc1102b94c0000214fb10001)) Kq
private theorem bKO:aj0 2 14 7 67504000000000000 0 2649781 2711263 0 0 ⟨10000,41106799836,17641,34382656784,0,0⟩:=
 buy bK5 (bH1 0x11f93bc40237a25c1aa9bcd7be847c000000000000000000000032f30a647219240056fec1457219bad129019db338e8af634e69fb86a400 (bG0 0x155f24880000007ba54000)) Kq
private theorem bKP:aj0 2 14 7 67504000000000000 0 2711264 2841730 0 0 ⟨10000,41106799836,17641,34382656784,0,0⟩:=
 buy bK5 (bH1 0x131355880203974a49681234c9b258000000000000000000000000000000000000005bbbd0d4f2dbc1f62d01a34330cc3ee8786e80066c88 (bG0 0xf293e26bebc644ea906b012b57cc7299e52becbafc1d574079a9016b4af901221500002e2157c000a)) Kq
theorem bL3:aj0 2 14 7 67504000000000000 0 1847468 2841730 0 0 ⟨10000,41106799836,17641,34382656784,0,0⟩:=
 (aj0.bHP bKL (aj0.bHP bKM (aj0.bHP bKN (aj0.bHP bKO bKP))))
private theorem bLC:bGP.af2.Valid 14 6 ⟨8,0,5659,0,321,1340,0,17641,2331752098⟩:=⟨bJD,by decide,by decide,by decide⟩
private theorem bMj:(bGY 2 14 7 67504000000000000 1847468 2841730 6 ⟨8,0,5659,0,321,1340,0,17641,2331752098⟩):=bGZ bLC bL3
private theorem bLl:bGX 2 14 7 67504000000000000 1847468 2841730 6:=bMj.done Dp Kq
theorem bLN:bGX 2 14 7 67504000000000000 (131962*14) 2841730 6:=bLl
private theorem bK7:Info 2 14 7 67504000000000000 67504000000000000 67430776276 ⟨7,26,9,2,2,88283⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,202,3415108,147600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bKR:aj0 2 14 7 67504000000000000 0 1847468 2841730 0 0 ⟨10000,39608686664,16814,33907166244,0,0⟩:=
 buy bK7 (bH1 0x1cc8384e076de91c73017590cf1352000000000000000000016389af35d646c2300076c5615752427243b400a343306f4e74e68934e7cc18 (bG0 0x25b479b0000000a0134000)) Kq
theorem bL5:aj0 2 14 7 67504000000000000 0 1847468 2841730 0 0 ⟨10000,39608686664,16814,33907166244,0,0⟩:=
 bKR
private theorem bLE:bGP.af2.Valid 14 7 ⟨7,0,0,2359,1616,1222,0,16814,2222440892⟩:=⟨bJE,by decide,by decide,by decide⟩
private theorem bMl:(bGY 2 14 7 67504000000000000 1847468 2841730 7 ⟨7,0,0,2359,1616,1222,0,16814,2222440892⟩):=bGZ bLE bL5
private theorem bLn:bGX 2 14 7 67504000000000000 1847468 2841730 7:=bMl.done Dp Kq
theorem bLP:bGX 2 14 7 67504000000000000 (131962*14) 2841730 7:=bLn
private theorem bKT:Info 3 14 7 67504000000000000 67480372366406800 67407148642 ⟨7,24,4,1,2,88428⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,419,7092916,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bKm:aj0 3 14 7 67504000000000000 0 1847468 2342361 0 0 ⟨10000,32970298632,15486,31629380000,0,0⟩:=
 buy bKT (bH1 0x2508c3920445598720ffbd0f6622e200000000000000000000e77b2c763748564d0047d07b095ed31f030c0074830e90bcb9e06eec07cc18 (bG0 0x2e407479bb061900000005645c001)) Kq
private theorem bKn:aj0 3 14 7 67504000000000000 0 2342362 2588296 0 0 ⟨10000,32970298632,15486,31629380000,0,0⟩:=
 buy bKT (bH1 0x26faa13203b76507697e63fa0e40b2000000000000000000010a5ef7ee11becd470050f21824a2a695008f007d5317a8bcb9e0754547cc18 (bG0 0x16abc07d0f02ccfc10ddf06c5682f89517be44e93b7cf1f9e0b0ed090b5ff0f40002c116cd400a)) Kq
private theorem bKo:aj0 3 14 7 67504000000000000 0 2588297 2841730 0 0 ⟨10000,32970298632,15486,31629380000,0,0⟩:=
 buy bKT (bH1 0x297271b204262efd3f1363162adc2600000000000000000001531f85c45f7bec16c0502131554be68f0a33004bf3043baf00a27af247cc18 (bG0 0x279800acb002f0000cdf00387800f89004488012f90054580178700695801da30086000260f00ade8031fb00e74804369013cd005deb01c1c808829029bb80cfa30419b81520106f320258690d0b084b2591c30e8b1777496989fa4dfd955c201da4298b2052480002c1078c8024)) Kq
theorem bLR:aj0 3 14 7 67504000000000000 0 1847468 2841730 0 0 ⟨10000,32970298632,15486,31629380000,0,0⟩:=
 (aj0.bHP bKm (aj0.bHP bKn bKo))
private theorem bLp:bGP.af2.Valid 14 3 ⟨11,3451,4421,1064,0,0,0,15486,2160460000⟩:=⟨(bJA.bH2 Dp),by decide,by decide,by decide⟩
private theorem bL7:(bGY 3 14 7 67504000000000000 1847468 2841730 3 ⟨11,3451,4421,1064,0,0,0,15486,2160460000⟩):=bGZ bLp bLR
private theorem bK9:bGX 3 14 7 67504000000000000 1847468 2841730 3:=bL7.done Dp Kq
theorem bLG:bGX 3 14 7 67504000000000000 (131962*14) 2841730 3:=bK9
private theorem bKX:Info 3 14 7 67504000000000000 67480372366406800 67407148642 ⟨7,24,4,1,2,88428⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,419,7092916,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bKz:aj0 3 14 7 67504000000000000 0 1847468 2096426 0 0 ⟨10000,35178006812,16345,32090360000,0,0⟩:=
 buy bKX (bH1 0x321efa5c119992a42450ccb8ced6d80000000000000000000376840356121a628840f0b3c8b4e75e05a34a007534364e44b62894faaafc80 (bG0 0x357b190c000000adcf0000)) Kq
theorem bLV:aj0 3 14 7 67504000000000000 0 1847468 2096426 0 0 ⟨10000,35178006812,16345,32090360000,0,0⟩:=
 bKz
private theorem bLt:bGP.af2.Valid 14 4 ⟨10,2627,1567,2278,1250,0,0,16345,2160460000⟩:=⟨(bJF.bH2 Dp),by decide,by decide,by decide⟩
private theorem bMb:(bGY 3 14 7 67504000000000000 1847468 2096426 4 ⟨10,2627,1567,2278,1250,0,0,16345,2160460000⟩):=bGZ bLt bLV
private theorem bLd:bGX 3 14 7 67504000000000000 1847468 2096426 4:=bMb.done Dp Kq
private theorem bKY:Info 3 14 7 67504000000000000 67480372366406800 67407148642 ⟨7,24,4,1,2,88428⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,419,7092916,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bKA:aj0 3 14 7 67504000000000000 0 2096427 2219394 0 0 ⟨10000,34700551076,16119,32090360000,0,0⟩:=
 buy bKY (bH1 0x3362fb320ca5269eac43a8dd08f1be000000000000000000036c7fd081406919e4411284304d88f934907d00ab144de7563efe9a2deafc80 (bG0 0xd0320b7180b7ffce6113b858f16ffdfb12da54240002a02cf80006)) Kq
theorem bLW:aj0 3 14 7 67504000000000000 0 2096427 2219394 0 0 ⟨10000,34700551076,16119,32090360000,0,0⟩:=
 bKA
private theorem bLu:bGP.af2.Valid 14 4 ⟨10,1412,1529,1261,1090,1149,0,16119,2160460000⟩:=⟨(bJG.bH2 Dp),by decide,by decide,by decide⟩
private theorem bMc:(bGY 3 14 7 67504000000000000 2096427 2219394 4 ⟨10,1412,1529,1261,1090,1149,0,16119,2160460000⟩):=bGZ bLu bLW
private theorem bLe:bGX 3 14 7 67504000000000000 2096427 2219394 4:=bMc.done Dp Kq
private theorem bKZ:Info 3 14 7 67504000000000000 67480372366406800 67407148642 ⟨7,24,4,1,2,88428⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,419,7092916,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bKB:aj0 3 14 7 67504000000000000 0 2219395 2342361 0 0 ⟨10000,31176476188,14489,32090360000,0,0⟩:=
 buy bKZ (bH1 0x338d84dc100dc842bbe8d7ab70affe00000000000000000003b92820a8b0aa757ec0ff9e1060b201ee88d20075343b09454c1c99320afc80 (bG0 0x3fbdd6627246ed40000007726c001)) Kq
theorem bLX:aj0 3 14 7 67504000000000000 0 2219395 2342361 0 0 ⟨10000,31176476188,14489,32090360000,0,0⟩:=
 bKB
private theorem bLv:bGP.af2.Valid 14 4 ⟨10,1201,1306,2056,0,1127,0,14489,2160460000⟩:=⟨(bJI.bH2 Dp),by decide,by decide,by decide⟩
private theorem bMd:(bGY 3 14 7 67504000000000000 2219395 2342361 4 ⟨10,1201,1306,2056,0,1127,0,14489,2160460000⟩):=bGZ bLv bLX
private theorem bLf:bGX 3 14 7 67504000000000000 2219395 2342361 4:=bMd.done Dp Kq
private theorem bK0:Info 3 14 7 67504000000000000 67480372366406800 67407148642 ⟨7,24,4,1,2,88428⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,419,7092916,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bKC:aj0 3 14 7 67504000000000000 0 2342362 2841730 0 0 ⟨10000,29257563212,13709,32090360000,0,0⟩:=
 buy bK0 (bH1 0x2a8ffad205766b9a96c2adb1ea7f4400000000000000000001853b36399c53bb13c05c6db0659106df64e90040433cb03b19b47a0f0875c3 (bG0 0xff0f4375548d93d440933fa89fd6108a73e1453a0c80002e123998006)) Kq
theorem bLY:aj0 3 14 7 67504000000000000 0 2342362 2841730 0 0 ⟨10000,29257563212,13709,32090360000,0,0⟩:=
 bKC
private theorem bLw:bGP.af2.Valid 14 4 ⟨10,950,0,2077,0,1632,0,13709,2160460000⟩:=⟨(bJH.bH2 Dp),by decide,by decide,by decide⟩
private theorem bMe:(bGY 3 14 7 67504000000000000 2342362 2841730 4 ⟨10,950,0,2077,0,1632,0,13709,2160460000⟩):=bGZ bLw bLY
private theorem bLg:bGX 3 14 7 67504000000000000 2342362 2841730 4:=bMe.done Dp Kq
theorem bLI:bGX 3 14 7 67504000000000000 (131962*14) 2841730 4:=(bGX.join bLd (bGX.join bLe (bGX.join bLf bLg)))
private theorem bK3:Info 3 14 7 67504000000000000 67480372366406800 67407148642 ⟨7,24,4,1,2,88428⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,419,7092916,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bKF:aj0 3 14 7 67504000000000000 0 1847468 2841730 0 0 ⟨10000,37653946520,16666,32933106932,0,0⟩:=
 buy bK3 (bH1 0x296dbb60060fb08c656b040af10a840000000000000000000105573bec2488fd9f406b333debf0d5ac5f8800b9d33bdbce74e67d8b47cc18 (bG0 0x2347ef7c1e43f93000002161a50001)) Kq
theorem bL1:aj0 3 14 7 67504000000000000 0 1847468 2841730 0 0 ⟨10000,37653946520,16666,32933106932,0,0⟩:=
 bKF
private theorem bLA:bGP.af2.Valid 14 5 ⟨9,2578,3768,1470,714,0,0,16666,2202878548⟩:=⟨bJC,by decide,by decide,by decide⟩
private theorem bMh:(bGY 3 14 7 67504000000000000 1847468 2841730 5 ⟨9,2578,3768,1470,714,0,0,16666,2202878548⟩):=bGZ bLA bL1
private theorem bLj:bGX 3 14 7 67504000000000000 1847468 2841730 5:=bMh.done Dp Kq
theorem bLL:bGX 3 14 7 67504000000000000 (131962*14) 2841730 5:=bLj
end aaa.adI.bGP
end
section
open aaa.aap.bF8 (bG0 bH1)
namespace aaa.adI.bGP
open aap bF8 bF1
private theorem bMv:Info 3 14 7 67504000000000000 67480372366406800 67407148642 ⟨7,24,4,1,2,88428⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,419,7092916,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bMn:aj0 3 14 7 67504000000000000 0 1847468 2342361 0 0 ⟨10000,41106799836,17641,34382656784,0,0⟩:=
 buy bMv (bH1 0x27672e6205d5e07e0e2d57738cb34c0000000000000000000108ad918e07948e54c0463d6f61029c71fb210057b302804e74e67150a7cc18 (bG0 0x2b71488c00000084334000)) Kq
private theorem bMo:aj0 3 14 7 67504000000000000 0 2342362 2588296 0 0 ⟨10000,41106799836,17641,34382656784,0,0⟩:=
 buy bMv (bH1 0x276cd32e03d43366ea2b216f4d8ee000000000000000000000a35aab002b1cbd870072d1e6811fc5cf74b4011ca3613bd14b607939e7cc18 (bG0 0x8090012d6002c84006a380100300271a0060e800f3f8027230066b20114d40302c808ba73c48b8730f0cb7b04a40dfb72e2b36206de02ca3e08bc5f2ec0002e10cdb4014)) Kq
private theorem bMp:aj0 3 14 7 67504000000000000 0 2588297 2649780 0 0 ⟨10000,41106799836,17641,34382656784,0,0⟩:=
 buy bMv (bH1 0x207ce64601e51f828991fdb9bb05b80000000000000000000000c709ed5e9631800048e75ed87af72dd6ca019a731e8647a704651ba66c88 (bG0 0x31bc008af00193f2422e23c22b0798899b9ad36febc1f408b6069b4ce0af76a600002e113a8c00a)) Kq
private theorem bMq:aj0 3 14 7 67504000000000000 0 2649781 2711263 0 0 ⟨10000,41106799836,17641,34382656784,0,0⟩:=
 buy bMv (bH1 0x227ff1d602a8fc993897cb6254b35200000000000000000000005a4fd9753b5ea44059708945699b7b37c601a0333a1e4716c86b6bc6a400 (bG0 0xcfb2f6163b16182f8bd90af141000030132210003)) Kq
private theorem bMs:aj0 3 14 7 67504000000000000 0 2711264 2776497 0 0 ⟨10000,41106799836,17641,34382656784,0,0⟩:=
 buy bMv (bH1 0x248adaf202a905786d40ce3d6532980000000000000000000000000000000000000068fb162fa6d78fd7cc01b1534cb539ea9a724006b292 (bG0 0x2e100070400116c002c08007180012b21be2284f63e849f030d711429040c84aab1cbe656aea7799fcc2044174509f7f7180002e10ecf4010)) Kq
private theorem bMt:aj0 3 14 7 67504000000000000 0 2776498 2841730 0 0 ⟨10000,41106799836,17641,34382656784,0,0⟩:=
 buy bMv (bH1 0x23743962025c2d08a71e29bae8c2e2000000000000000000000000000000000000005bbbd0d4f2dbc1f62d01a34330cc4462fc6e80066c88 (bG0 0x41d000a1a0018fc003f5800a2c001ad61d1534636968556b30f6e3e2ea1a8949ab9f676d70028f924a9e03d10d30a80a3440002e10e52c010)) Kq
private theorem bMr:aj0 3 14 7 67504000000000000 0 2711264 2841730 0 0 ⟨10000,41106799836,17641,34382656784,0,0⟩:=
 (aj0.bHP bMs bMt)
theorem bMG:aj0 3 14 7 67504000000000000 0 1847468 2841730 0 0 ⟨10000,41106799836,17641,34382656784,0,0⟩:=
 (aj0.bHP bMn (aj0.bHP bMo (aj0.bHP bMp (aj0.bHP bMq bMr))))
private theorem bMC:bGP.af2.Valid 14 6 ⟨8,0,5659,0,321,1340,0,17641,2331752098⟩:=⟨bJD,by decide,by decide,by decide⟩
private theorem bMI:(bGY 3 14 7 67504000000000000 1847468 2841730 6 ⟨8,0,5659,0,321,1340,0,17641,2331752098⟩):=bGZ bMC bMG
private theorem bMx:bGX 3 14 7 67504000000000000 1847468 2841730 6:=bMI.done Dp Kq
theorem bME:bGX 3 14 7 67504000000000000 (131962*14) 2841730 6:=bMx
private theorem bMw:Info 3 14 7 67504000000000000 67480372366406800 67407148642 ⟨7,24,4,1,2,88428⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,419,7092916,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bMu:aj0 3 14 7 67504000000000000 0 1847468 2841730 0 0 ⟨10000,39608686664,16814,33907166244,0,0⟩:=
 buy bMw (bH1 0x30e66ec00b80f1af6cd9ea0af89d3800000000000000000001c87503eef89f1b790072d8e4c866fc4be044006e6315aace74e68fd907cc18 (bG0 0x34b857e0000000a7d28000)) Kq
theorem bMH:aj0 3 14 7 67504000000000000 0 1847468 2841730 0 0 ⟨10000,39608686664,16814,33907166244,0,0⟩:=
 bMu
private theorem bMD:bGP.af2.Valid 14 7 ⟨7,0,0,2359,1616,1222,0,16814,2222440892⟩:=⟨bJE,by decide,by decide,by decide⟩
private theorem bMJ:(bGY 3 14 7 67504000000000000 1847468 2841730 7 ⟨7,0,0,2359,1616,1222,0,16814,2222440892⟩):=bGZ bMD bMH
private theorem bMy:bGX 3 14 7 67504000000000000 1847468 2841730 7:=bMJ.done Dp Kq
theorem bMF:bGX 3 14 7 67504000000000000 (131962*14) 2841730 7:=bMy
private theorem bMz:Low 0 14 7 67504000000000000 (131962*14) 2841730:=by
 apply pack Dp Dp
 intro t hl hu
 change 3≤t at hl
 interval_cases t
 · exact bJN
 · exact bJ9
 · exact bLJ
 · exact bLM
 · exact bLO
private theorem bMA:Low 2 14 7 67504000000000000 (131962*14) 2841730:=by
 apply pack Dp Dp
 intro t hl hu
 change 3≤t at hl
 interval_cases t
 · exact bLF
 · exact bLH
 · exact bLK
 · exact bLN
 · exact bLP
private theorem bMB:Low 3 14 7 67504000000000000 (131962*14) 2841730:=by
 apply pack Dp Dp
 intro t hl hu
 change 3≤t at hl
 interval_cases t
 · exact bLG
 · exact bLI
 · exact bLL
 · exact bME
 · exact bMF
theorem bMm:bGc 14 7 67504:=by
 refine bIM (j:=2841730) Dp Dp Dp ?_ ?_
 · exact⟨by decide,by decide+kernel,[⟨9041,5365,9040,144,2853967,448736979872272⟩,⟨3967,2359,3970,63,2881302,16735857999408⟩,⟨1960,1173,1965,31,2926872,1013666319948⟩,⟨1208,740,1219,19,3047405,155814835563⟩,⟨618,388,621,9,3330473,11532658055⟩,⟨556,367,574,8,3743796,9003785668⟩],by decide+kernel⟩
 exact⟨bMz,fun _=>bMA,fun _=>bMB⟩
end aaa.adI.bGP
end
section
namespace aaa.adI.bGP
open aap bF8 bF1
theorem bMK:bGQ.Net 132178 12 4514 5486 0 0 0 0 15486 2160385925:=bGQ.bGW 0x2c0226ac000001e3f0fc0b6dc781498bbb800c0080c88000009c4020012e6dc00001e3f01400c59d012fc10af004001e3f0000004e202c01305c041a438b200c004c6d816c80fbc02400b8530baa034e6014005abd0baa00dd6004000ab70000011a2 Kq
theorem bML:bGQ.Net 132178 11 2627 1567 2278 1250 0 0 16345 2160449410:=bGQ.bGW 0x5403d9f7c17003e4a03402484bc0fa0280a020012f50806041e0a02c019ba4c09c42981004001e7c8000004e2008003034c00000cc500c0045afc000013e70040011d5404a008e6008001e2a02c0411cc0040009f3800001329 Kq
theorem bMP:bGQ.Net 132178 11 3052 2611 1822 693 0 0 15819 2145667380:=bGQ.bGW 0x1c014fca00000140600c0080840000009c4040024c52000003dcb01400b1f3000001406004001e1a0000004e202800f5ea400003dcb00c00443300000140600400133300e20071e004000ff9019d0071e004000a0300000130a Kq
theorem bMQ:bGQ.Net 132178 11 2871 2767 1791 780 0 0 16118 2160390229:=bGQ.bGW 0x5403de93400f43e5100c008249c000009c40040024eb4000003e801400aeb14000014da004001e7c4000004e2014007a65000001f7b00c004312c000014da00c003a7dc2c5014fd0080020110376c0dfe004000a6d000001236 Kq
theorem bMR:bGQ.Net 132178 11 2328 1306 3183 0 0 0 14489 2160367575:=bGQ.bGW 0x1c015989c000013880480320e0c00003899040027f928000038990040024780000003e80300176b6c00003899028010cd840000389900c00474e000001388018006b8a00000389900c00285681b74254d0040009c4000001388 Kq
theorem bMS:bGQ.Net 132178 10 2234 3250 503 852 886 0 16344 2160360000:=bGQ.bGW 0x1040b131a00380d3140040024f98000003e801400aa7d000001573004001e644000004e202c011ad182dec3f5700c004b7e014b0104700c003d7883e50119d0040010d18200c056d004000ab980000119d Kq
theorem bMT:bGQ.Net 132178 9 0 4500 0 0 1714 358 17288 2285093264:=bGQ.bGW 0x40029280000003e801c00ee530000021c40040021460000004e201c00b4d0000002dc200c0047fe8165814160040014ed8106006b200400102f025f406b2004000cd6000000d64 Kq
theorem bMU:bGQ.Net 132178 8 0 0 2609 1620 1054 0 16904 2234336943:=bGQ.bGW 0x3c0235e38023c3d400a80571b703920c42700c004bddc000013880040018468000006e10040012808000009c400c00257a823302aed004000a5180000126d Kq
theorem bMV:bGQ.Net 132178 12 3576 4452 986 0 0 0 15438 2156689681:=bGQ.bGW 0x2c022959c00001e2702801cce5c00001e2700c0080cf0000009c4020012e62000001e2701400b5b3007f01342004001e270000004e202c012f3c03f0438e200c004ba181488101c02400b77b0b7a0357600400119b022c803da004000a9f0000011d2 Kq
theorem bMW:bGQ.Net 132178 11 3123 2459 1875 668 0 0 15670 2138367057:=bGQ.bGW 0x1c0153e7c0000138a00c007f94c000009c4020012694000001e9b01400b40640000138a004001de94000004e20040018a600000061f00c0044f5c0000138a00c0038c4c271015f9008001fbd030dc0ea60040009c5000001386 Kq
theorem bMM:bGQ.Net 132178 11 2854 2693 1827 799 0 0 16118 2160360000:=bGQ.bGW 0x5403e4e6002243dcc00c00823a0000009c40040024e60000003e801400af258000014c7004001e7bc000004e2014007a62800001f7b00400166c8000006ed00c003a1e82a101569004000ff681b480723004000a63800001249 Kq
theorem bMN:bGQ.Net 132178 12 3633 4319 1024 0 0 0 15343 2149337898:=bGQ.bGW 0x58045220400003bef01c0143c3c000014df00c008015c000009c4040025c9e000003bef01400b0518037c1400004001df78000004e2058025a04073a472820040018af4055c059e02400b5cf8b1b036930080023100437c0800004000a6f800001231 Kq
theorem bMO:bGQ.Net 132178 11 3640 2043 1627 1063 0 0 15796 2108929771:=bGQ.bGW 0xb408a23a82624781c01400d450803500fcb010009844801840e56058030c0cc04ec5533004001d24c000004e200c00471c80000127d00c004393c0000138802400ab1688b903db900400105a81844065b0040009c4000001388 Kq
end aaa.adI.bGP
end
section
open aaa.aap.bF8 (bG0 bH1)
private def bMX:=bG0 0x6d6200fe780254a80583180d29201fc3404d9a80c03581e36c04d5d00ca34021d3405d12910859830ace09535e1dae3760611d302aa8027688d09a9a0000002e10af48014
namespace aaa.adI.bGP
open aap bF8 bF1
private theorem bNh:Info 0 15 7 68447000000000000 68447000000000000 68367046423 ⟨6,14,5,1,1,88288⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,210,3546458,82000,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bMY:aj0 0 15 7 68447000000000000 0 1979430 2433479 0 0 ⟨10000,35017993572,15486,33789840000,0,0⟩:=
 buy bNh (bH1 0x24c7c8cc02fb9ef5036bdc9c9b2e4600000000000000000000e2722db2eed6535dc04f0a7e88340b2d56170092d31d9a599ea87150a7cc18 (bG0 0x179c802a21c0569e95bc3feb450ca0dc05e50ddb58f0000301210d0006)) Kq
private theorem bMZ:aj0 0 15 7 68447000000000000 0 2433480 2546182 0 0 ⟨10000,35017993572,15486,33789840000,0,0⟩:=
 buy bNh (bH1 0x26938cc202e8d32a63957816ea1c26000000000000000000012216447afee4c0b1004b37ebf7883a2184220055a304b2cd1d70754547cc18 (bG0 0x102c0046700133c0054500171c00661001c28007cf0022c4009b5002b9400c470037a400fd9004898014eb00612401c6b008614027ef00c04c03a9001214c05ab901cf640970b032754115bb062fcc5b5f6dea1252bfb963fce60810ba10afe01016368a3f1db80002c107334024)) Kq
private theorem bM0:aj0 0 15 7 68447000000000000 0 2546183 2602533 0 0 ⟨10000,35017993572,15486,33789840000,0,0⟩:=
 buy bNh (bH1 0x2496572802f1efcb14a9c0430dd768000000000000000000000001d61d94586bea4080082d4790d6a7015f01d883a06d5a43ea72d4e788c4 (bG0 0x1c57f03082445ced28d20aa658f94a0dfd19f0df700dc000301217e4006)) Kq
private theorem bM1:aj0 0 15 7 68447000000000000 0 2602534 2658884 0 0 ⟨10000,35017993572,15486,33789840000,0,0⟩:=
 buy bNh (bH1 0x2031f5ca01dfad3a3b496fbaeda9380000000000000000000000368ece9faa2a01404935919dd1352a16eb019ae31f62cb63dc651ba66c88 (bG0 0x3e20cf5a70616d4a898fa0b0600002c02f2f8003)) Kq
private theorem bM2:aj0 0 15 7 68447000000000000 0 2658885 2771587 0 0 ⟨10000,35017993572,15486,33789840000,0,0⟩:=
 buy bNh (bH1 0x20e0fa24019dc3c0ec3ae9a22efed6000000000000000000000136b5869b8a3558804e2aba5da6b300b7d501903322394ad2e0674a066c88 bMX) Kq
private theorem bM3:aj0 0 15 7 68447000000000000 0 2771588 2891789 0 0 ⟨10000,35017993572,15486,33789840000,0,0⟩:=
 buy bNh (bH1 0x2324771e02590a9855a0029273b0e4000000000000000000000151d4db2efc4b96c05a1f8cea81dc887451019db32984c9d5e06e80065685 (bG0 0x3beadf49e1e19455a010b630b80002c033918003)) Kq
theorem bNJ:aj0 0 15 7 68447000000000000 0 1979430 2891789 0 0 ⟨10000,35017993572,15486,33789840000,0,0⟩:=
 (aj0.bHP bMY (aj0.bHP bMZ (aj0.bHP bM0 (aj0.bHP bM1 (aj0.bHP bM2 bM3)))))
private theorem bNw:bGP.af2.Valid 15 3 ⟨12,4514,5486,0,0,0,0,15486,2160460000⟩:=⟨(bMK.bH2 Dp),by decide,by decide,by decide⟩
private theorem bNR:(bGY 0 15 7 68447000000000000 1979430 2891789 3 ⟨12,4514,5486,0,0,0,0,15486,2160460000⟩):=bGZ bNw bNJ
private theorem bNp:bGX 0 15 7 68447000000000000 1979430 2891789 3:=bNR.done Dp Kq
theorem bNE:bGX 0 15 7 68447000000000000 (131962*15) 2891789 3:=bNp
private theorem bNi:Info 0 15 7 68447000000000000 68447000000000000 68367046423 ⟨6,14,5,1,1,88288⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,210,3546458,82000,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bM4:aj0 0 15 7 68447000000000000 0 1979430 2208074 0 0 ⟨10000,37338456222,16345,34250820000,0,0⟩:=
 buy bNi (bH1 0x31da9c640b5c14ee25acd6b34f8dec0000000000000000000394e1b2efde72b24040f8e5d45e151089d8910073943900ee526a97000afc80 (bG0 0x326dfe7034a257e69e97ffc3340002a14677c003)) Kq
theorem bNK:aj0 0 15 7 68447000000000000 0 1979430 2208074 0 0 ⟨10000,37338456222,16345,34250820000,0,0⟩:=
 bM4
private theorem bNx:bGP.af2.Valid 15 4 ⟨11,2627,1567,2278,1250,0,0,16345,2160460000⟩:=⟨(bML.bH2 Dp),by decide,by decide,by decide⟩
private theorem bNS:(bGY 0 15 7 68447000000000000 1979430 2208074 4 ⟨11,2627,1567,2278,1250,0,0,16345,2160460000⟩):=bGZ bNx bNK
private theorem bNq:bGX 0 15 7 68447000000000000 1979430 2208074 4:=bNS.done Dp Kq
private theorem bNj:Info 0 15 7 68447000000000000 68447000000000000 68367046423 ⟨6,14,5,1,1,88288⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,210,3546458,82000,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bM5:aj0 0 15 7 68447000000000000 0 2208075 2320777 0 0 ⟨10000,36054399322,15819,34088101180,0,0⟩:=
 buy bNj (bH1 0x23c65a7602bce53372bb6785177d7000000000000000000000dc53ba929dbc45d28046dfb6cfe722bb65d70078c30fe2d99ea86d7e27cc18 (bG0 0x429900ecca03c82886eea6fe1770d2adce8d90d15c0002e01fefc006)) Kq
private theorem bM6:aj0 0 15 7 68447000000000000 0 2320778 2377128 0 0 ⟨10000,36054399322,15819,34088101180,0,0⟩:=
 buy bNj (bH1 0x247fc28c02b2cc2de32a2a451906e400000000000000000000ba20a564d26107ef80571e809dbab0a0e6bd00cec3359cdcbf887150a7cc18 (bG0 0x3e40009240015980033d0007d2001328002fb00078800136a24b5dc110b242a1eb0733de144d383b25a0b258c229e926c978d483ac002880d00b59e2340002e10c04c014)) Kq
private theorem bM7:aj0 0 15 7 68447000000000000 0 2377129 2405304 0 0 ⟨10000,36054399322,15819,34088101180,0,0⟩:=
 buy bNj (bH1 0x23b4b8ce028c4a99097cc3cbbea7960000000000000000000056de7f384e7202b340694c9e7564fb3bf80c015e037431ddfd566fcc67cc18 (bG0 0x1ec00085069f341f42b00ebf0040bb011cec04e9b015c2c060ae01af5c078b9021edc0994502b79c0c654038e241069304c404164bf0691d81f3d9095dac2d5cd0ddfa444a051574806c93722b2c4b2f1d39f0d52b7885f873dda3258cb56e00d69938b1528000002c106dd4024)) Kq
private theorem bM8:aj0 0 15 7 68447000000000000 0 2405305 2433479 0 0 ⟨10000,36054399322,15819,34088101180,0,0⟩:=
 buy bNj (bH1 0x24212de002b306019d514d9848b8e2000000000000000000000042e1281dac75e1008032035808912e517301e8d3b2435dfd567150a7cc18 (bG0 0x8c7201468002fd10070ff010d900289f00631b80f50c0267280623240ffcf42a9830747a81481243bacc0b3a9922cc006ccf0147a570028433a8b6be3100002e10c04c014)) Kq
theorem bNL:aj0 0 15 7 68447000000000000 0 2208075 2433479 0 0 ⟨10000,36054399322,15819,34088101180,0,0⟩:=
 (aj0.bHP bM5 (aj0.bHP bM6 (aj0.bHP bM7 bM8)))
private theorem bNy:bGP.af2.Valid 15 4 ⟨11,3052,2611,1822,693,0,0,15819,2145667380⟩:=⟨bMP,by decide,by decide,by decide⟩
private theorem bNT:(bGY 0 15 7 68447000000000000 2208075 2433479 4 ⟨11,3052,2611,1822,693,0,0,15819,2145667380⟩):=bGZ bNy bNL
private theorem bNk:Info 0 15 7 68447000000000000 68447000000000000 68367046423 ⟨6,14,5,1,1,88288⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,210,3546458,82000,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bM9:aj0 0 15 7 68447000000000000 1 2208075 2433479 132178 162254 ⟨10000,36828621300,16118,34250820000,2145667380,15819⟩:=
 buy bNk (bH1 0x20e270540342c648e3f000b2c887802683fb6f1af7cd6a170001ed96911a68afcb409bfe584824e375489599d0e45587d5beac6723c6f928 (bG0 0x21f430a800000078558000)) Kq
theorem bNM:aj0 0 15 7 68447000000000000 1 2208075 2433479 132178 162254 ⟨10000,36828621300,16118,34250820000,2145667380,15819⟩:=
 bM9
private theorem bNz:bGP.af2.Valid 15 4 ⟨11,2871,2767,1791,780,0,0,16118,2160460000⟩:=⟨(bMQ.bH2 Dp),by decide,by decide,by decide⟩
private theorem bNU:(bGY 0 15 7 68447000000000000 2208075 2433479 4 ⟨11,2871,2767,1791,780,0,0,16118,2160460000⟩):=bNT.step (m:=162254) Kq bNz bNM
private theorem bNr:bGX 0 15 7 68447000000000000 2208075 2433479 4:=bNU.done Dp Kq
private theorem bNl:Info 0 15 7 68447000000000000 68447000000000000 68367046423 ⟨6,14,5,1,1,88288⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,210,3546458,82000,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bNa:aj0 0 15 7 68447000000000000 0 2433480 2891789 0 0 ⟨10000,33091603230,14489,34250820000,0,0⟩:=
 buy bNl (bH1 0x25eed90002d4cc4323b67cef6ad15c0000000000000000000122ca5ea8b75cd750c04278650c7cb2d46e11003452f8bb41fd987150a7cc18 (bG0 0x194c003b18008b38014ae0031b40078d40129c002e920076a60134ac03373c08d570192bc04b13c0ed62832a8e0bfdfa3443ed0cacb8048c0b689f3d4340002e10c04c014)) Kq
theorem bNN:aj0 0 15 7 68447000000000000 0 2433480 2891789 0 0 ⟨10000,33091603230,14489,34250820000,0,0⟩:=
 bNa
private theorem bNA:bGP.af2.Valid 15 4 ⟨11,2328,1306,3183,0,0,0,14489,2160460000⟩:=⟨(bMR.bH2 Dp),by decide,by decide,by decide⟩
private theorem bNV:(bGY 0 15 7 68447000000000000 2433480 2891789 4 ⟨11,2328,1306,3183,0,0,0,14489,2160460000⟩):=bGZ bNA bNN
private theorem bNs:bGX 0 15 7 68447000000000000 2433480 2891789 4:=bNV.done Dp Kq
theorem bNF:bGX 0 15 7 68447000000000000 (131962*15) 2891789 4:=(bGX.join bNq (bGX.join bNr bNs))
private theorem bNm:Info 0 15 7 68447000000000000 68447000000000000 68367046423 ⟨6,14,5,1,1,88288⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,210,3546458,82000,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bNb:aj0 0 15 7 68447000000000000 0 1979430 2891789 0 0 ⟨10000,38749954000,16344,34711800000,0,0⟩:=
 buy bNm (bH1 0x291b6a4006da108b923d1724fc87aa000000000000000000011da1c21b8f515902006abaa89df2f4f1c99100a9d3353f599ea87f3d07cc18 (bG0 0x2a1f838400000094730000)) Kq
theorem bNO:aj0 0 15 7 68447000000000000 0 1979430 2891789 0 0 ⟨10000,38749954000,16344,34711800000,0,0⟩:=
 bNb
private theorem bNB:bGP.af2.Valid 15 5 ⟨10,2234,3250,503,852,886,0,16344,2160460000⟩:=⟨(bMS.bH2 Dp),by decide,by decide,by decide⟩
private theorem bNW:(bGY 0 15 7 68447000000000000 1979430 2891789 5 ⟨10,2234,3250,503,852,886,0,16344,2160460000⟩):=bGZ bNB bNO
private theorem bNt:bGX 0 15 7 68447000000000000 1979430 2891789 5:=bNW.done Dp Kq
theorem bNG:bGX 0 15 7 68447000000000000 (131962*15) 2891789 5:=bNt
private theorem bNn:Info 0 15 7 68447000000000000 68447000000000000 68367046423 ⟨6,14,5,1,1,88288⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,210,3546458,82000,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bNc:aj0 0 15 7 68447000000000000 0 1979430 2433479 0 0 ⟨10000,42253965168,17288,36294479376,0,0⟩:=
 buy bNn (bH1 0x2703d6c205adfe9570f730b27babe200000000000000000001303566c145626f2a0047898bb1315ead3bd40044c2fbab4e74e6754547cc18 (bG0 0x292bb39800000088d1c000)) Kq
private theorem bNd:aj0 0 15 7 68447000000000000 0 2433480 2658884 0 0 ⟨10000,42253965168,17288,36294479376,0,0⟩:=
 buy bNn (bH1 0x2756b9560381414e7a091d44ca965800000000000000000000a4628e9cfc15fcb54078a17772e8fb4d0f780126436951dcbf887af247cc18 (bG0 0x265c01d6bc4fdc381a5aec29029c4478547d598101dc6650e64e0841b978ce28d0000030117e8000a)) Kq
private theorem bNe:aj0 0 15 7 68447000000000000 0 2658885 2771587 0 0 ⟨10000,42253965168,17288,36294479376,0,0⟩:=
 buy bNn (bH1 0x20e0fa24019dc3c0ec3ae9a22efed6000000000000000000000136b5869b8a3558804e2aba5da6b300b7d501903322394ad2e0674a066c88 bMX) Kq
private theorem bNf:aj0 0 15 7 68447000000000000 0 2771588 2891789 0 0 ⟨10000,42253965168,17288,36294479376,0,0⟩:=
 buy bNn (bH1 0x2324b60c0262a79ebb7de56745a20c000000000000000000000000000000000000005ccffc9a0525f24f6601a3433479c9d5e06e80066c88 (bG0 0x3c188f4c10c194382410b84bec0002c033918003)) Kq
theorem bNP:aj0 0 15 7 68447000000000000 0 1979430 2891789 0 0 ⟨10000,42253965168,17288,36294479376,0,0⟩:=
 (aj0.bHP bNc (aj0.bHP bNd (aj0.bHP bNe bNf)))
private theorem bNC:bGP.af2.Valid 15 6 ⟨9,0,4500,0,0,1714,358,17288,2285093264⟩:=⟨bMT,by decide,by decide,by decide⟩
private theorem bNX:(bGY 0 15 7 68447000000000000 1979430 2891789 6 ⟨9,0,4500,0,0,1714,358,17288,2285093264⟩):=bGZ bNC bNP
private theorem bNu:bGX 0 15 7 68447000000000000 1979430 2891789 6:=bNX.done Dp Kq
theorem bNH:bGX 0 15 7 68447000000000000 (131962*15) 2891789 6:=bNu
private theorem bNo:Info 0 15 7 68447000000000000 68447000000000000 68367046423 ⟨6,14,5,1,1,88288⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,210,3546458,82000,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bNg:aj0 0 15 7 68447000000000000 0 1979430 2891789 0 0 ⟨10000,42100793968,16904,36224775544,0,0⟩:=
 buy bNo (bH1 0x2f077c800a07d2f4f8ef7c0ed7ecaa00000000000000000001d513c9f66015eb978070502de2b01214af910060e30faece74e68fd907cc18 (bG0 0x30c4a8d8000000a7d38000)) Kq
theorem bNQ:aj0 0 15 7 68447000000000000 0 1979430 2891789 0 0 ⟨10000,42100793968,16904,36224775544,0,0⟩:=
 bNg
private theorem bND:bGP.af2.Valid 15 7 ⟨8,0,0,2609,1620,1054,0,16904,2234336943⟩:=⟨bMU,by decide,by decide,by decide⟩
private theorem bNY:(bGY 0 15 7 68447000000000000 1979430 2891789 7 ⟨8,0,0,2609,1620,1054,0,16904,2234336943⟩):=bGZ bND bNQ
private theorem bNv:bGX 0 15 7 68447000000000000 1979430 2891789 7:=bNY.done Dp Kq
theorem bNI:bGX 0 15 7 68447000000000000 (131962*15) 2891789 7:=bNv
end aaa.adI.bGP
end
section
open aaa.aap.bF8 (bG0 bH1)
namespace aaa.adI.bGP
open aap bF8 bF1
private theorem bOg:Info 2 15 7 68447000000000000 68447000000000000 68367046423 ⟨7,28,9,2,2,88303⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,233,3940509,147600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bNZ:aj0 2 15 7 68447000000000000 0 1979430 2433479 0 0 ⟨10000,34885076676,15438,33744596172,0,0⟩:=
 buy bOg (bH1 0x1da9391c09fa5d98caad55393237d40000000000000000000358c28c26637b65654139f94d92a912ae0d9400da246b3238492a9e7d2afc80 (bG0 0x15dd802f8400678e00e21401eec0043e500956a0149c002da380656500e1f401f9ac046fd80a010016ac60339a407603010f7d0273d205b4500d5c081f7b904ab200b29341add28411be09eec2185efc3c06f0941b516c3b276fd79061f68b47dd174ec89003650212e66dc40002e209bb0024)) Kq
private theorem bN0:aj0 2 15 7 68447000000000000 0 2433480 2489831 0 0 ⟨10000,34885076676,15438,33744596172,0,0⟩:=
 buy bOg (bH1 0x1f0a67600cf403e4e42b7b678930be000000000000000000039df9462bd3b94dd501aad8fb59497e6c5d0a013104c2fbc567b8a9548b8248 (bG0 0x462f60300a90220620191f3c1385ba10293157560016b280cbf79669027362595fc28e000032220ec800a)) Kq
private theorem bN1:aj0 2 15 7 68447000000000000 0 2489832 2546182 0 0 ⟨10000,34885076676,15438,33744596172,0,0⟩:=
 buy bOg (bH1 0x1e7efcc60cbda02a74dd274eac862400000000000000000002ce69726f25ac266e01cce88b3257ec3d92410178e4d85a4bd4bca9548b5b5e (bG0 0x3980e04f19e070bb80a7d92d3edf2867d6e72267c959582ba8d3290258cc796ea4ff800030220ec800a)) Kq
private theorem bN2:aj0 2 15 7 68447000000000000 0 2546183 2602533 0 0 ⟨10000,34885076676,15438,33744596172,0,0⟩:=
 buy bOg (bH1 0x1d8240440e3edc50430d50ee4727680000000000000000000044510b2956b4f180c2829ca7fde94bf9645802a9f569b64fce68acbaeb5b5e (bG0 0x444931c49cfbe0c2ca0d198b9cec000321509b4003)) Kq
private theorem bN3:aj0 2 15 7 68447000000000000 0 2602534 2658884 0 0 ⟨10000,34885076676,15438,33744596172,0,0⟩:=
 buy bOg (bH1 0x1e697e5a10e7dab9fe36fd9a09c84600000000000000000000152589f0608f18cf42c5660e1c9381cb80fd02ce6581b9cfce68b28e6b5b5e (bG0 0x11c598cb9de4a02c0000218ae08001)) Kq
private theorem bN4:aj0 2 15 7 68447000000000000 0 2658885 2771587 0 0 ⟨10000,34885076676,15438,33744596172,0,0⟩:=
 buy bOg (bH1 0x2e67db4245682cba5324b748e4bce8000000000000000000081214267ac4141a900bdd512ee029653e4208031cd7a93273b0330bd530a857 (bG0 0x12c00258004d0009b00140002780051000a40014e002a80054000ae0015c002d4005a000b600170002f8005f800c200188003100067000cb001a400340006b000dd001b4003800071000e6001d6003b80078000f4001f0003fc007f001060020c00438008880114002340047800910012900258004c0009c0013b002840051000a600150002b200571a6b81bd7801ad40366406e000df401c4003958074580eb801dd403c7807ac00f9101f8403fe0081b010750214c043900890011620234604778090f012600254c04bc40997013740277c050280a2c8149c029d8054e00ac6015e102c5805a080b6d0173502f0c05f880c1d0189e031fe065700cdc01a1e0351006bd40da901bc00385c072700e8a81d7e03be4079980f7301f6503fac08158106c02165043bc0899811760238004826092601295025c004cb809bf413c60282c051940a5e0151082abe056d80b058166702d8905c640bba017d50306f062480c7881954033780689a0d4201aed036ac06f080e1ac1c9a03a0c075e00ef501e6483d9a07d040fdb820310415f0847410cc822150453308c2811c402406049100944612c20260604d0e09c3813cbc280e051220a44c14ce82a268553a0ac8415d202c2a0596d0b4a816d502e3105d710bca817d4030230614a0c4a618c90320b064fe0cbe419bac33d6068880d2c01a900359286bcc0d9241b538370c06edf0ded81c0583861071730e3cc1c9d0397d073860e82e1d1883a660752c0eb281d7fc3b10076640ed381db70738f80ac6000001000000022c1efac000262029a80ee)) Kq
private theorem bN5:aj0 2 15 7 68447000000000000 0 2771588 2891789 0 0 ⟨10000,34885076676,15438,33744596172,0,0⟩:=
 buy bOg (bH1 0x13350e80021a51c4100abd79dcbf16000000000000000000000310565f7f271155805c05e1e5974019e862019db3319c3ee8786e80066c88 (bG0 0xfcb7a2837dc67a4790dd8b2c335473d5752c0b3af426d71b0969016022d908bcd280002e2157c000a)) Kq
theorem bOC:aj0 2 15 7 68447000000000000 0 1979430 2891789 0 0 ⟨10000,34885076676,15438,33744596172,0,0⟩:=
 (aj0.bHP bNZ (aj0.bHP bN0 (aj0.bHP bN1 (aj0.bHP bN2 (aj0.bHP bN3 (aj0.bHP bN4 bN5))))))
private theorem bOs:bGP.af2.Valid 15 3 ⟨12,3576,4452,986,0,0,0,15438,2156689681⟩:=⟨bMV,by decide,by decide,by decide⟩
private theorem bOJ:(bGY 2 15 7 68447000000000000 1979430 2891789 3 ⟨12,3576,4452,986,0,0,0,15438,2156689681⟩):=bGZ bOs bOC
private theorem bOh:Info 2 15 7 68447000000000000 68447000000000000 68367046423 ⟨7,28,9,2,2,88303⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,233,3940509,147600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bN6:aj0 2 15 7 68447000000000000 1 1979430 2891789 132178 162282 ⟨10000,35017993572,15486,33789840000,2156689681,15438⟩:=
 buy bOh (bH1 0x13093e4802e5dced13e5f54dcc050c3ccf9aaf0aa2366b90000ccd370a6163b93780e376d0c06028a867aeb9df14d68bb4dae26f3847355f (bG0 0x1705416c00000081c1c000)) Kq
theorem bOD:aj0 2 15 7 68447000000000000 1 1979430 2891789 132178 162282 ⟨10000,35017993572,15486,33789840000,2156689681,15438⟩:=
 bN6
private theorem bOt:bGP.af2.Valid 15 3 ⟨12,4514,5486,0,0,0,0,15486,2160460000⟩:=⟨(bMK.bH2 Dp),by decide,by decide,by decide⟩
private theorem bOK:(bGY 2 15 7 68447000000000000 1979430 2891789 3 ⟨12,4514,5486,0,0,0,0,15486,2160460000⟩):=bOJ.step (m:=162282) Kq bOt bOD
private theorem bOn:bGX 2 15 7 68447000000000000 1979430 2891789 3:=bOK.done Dp Kq
theorem bOz:bGX 2 15 7 68447000000000000 (131962*15) 2891789 3:=bOn
private theorem bOi:Info 2 15 7 68447000000000000 68447000000000000 68367046423 ⟨7,28,9,2,2,88303⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,233,3940509,147600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bN7:aj0 2 15 7 68447000000000000 0 1979430 2208074 0 0 ⟨10000,37338456222,16345,34250820000,0,0⟩:=
 buy bOi (bH1 0x1c1203f409816b98907e87187238e600000000000000000002cf6ad55057712744c11fe53a3aaa13d9704c00edf4695bba354897000afc80 (bG0 0x93b12e75228e0f6706d14f3a5cc00030146774003)) Kq
theorem bOE:aj0 2 15 7 68447000000000000 0 1979430 2208074 0 0 ⟨10000,37338456222,16345,34250820000,0,0⟩:=
 bN7
private theorem bOu:bGP.af2.Valid 15 4 ⟨11,2627,1567,2278,1250,0,0,16345,2160460000⟩:=⟨(bML.bH2 Dp),by decide,by decide,by decide⟩
private theorem bOL:(bGY 2 15 7 68447000000000000 1979430 2208074 4 ⟨11,2627,1567,2278,1250,0,0,16345,2160460000⟩):=bGZ bOu bOE
private theorem bOo:bGX 2 15 7 68447000000000000 1979430 2208074 4:=bOL.done Dp Kq
private theorem bOj:Info 2 15 7 68447000000000000 68447000000000000 68367046423 ⟨7,28,9,2,2,88303⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,233,3940509,147600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bN8:aj0 2 15 7 68447000000000000 0 2208075 2433479 0 0 ⟨10000,35668803956,15670,34007797627,0,0⟩:=
 buy bOj (bH1 0x2fcb305448548ed6b42dbff5afebb6000000000000000000148db458aae14daa35ca2748d924a29d0c679901eba79c0772bad1033e526dde (bG0 0x29900153800ac400578002cb0016b800b94005e0002ff00185800c7c0065000339001a4800d5c006d600378001c5800e6c0075e003c0001e8800fa4007f60040c002138010dc008a2004620023f80125c00956004c9002710013ec00a2e00533002a90015ac00b22005ab002e80017b400c26006370032c001a0400d4e006cf0037c801c8800e9a0077f003d5801f680101e0083f0043d8022b0011ca00923004af80267c013b400a2300532802ac4015f000b47005cb802fac0187800c9b0067a80355c01b6c00e2100745803bf401eda00fe400832804394022de011f600945804c9c027820146400a8a80572402d0a0174200c098063a40338e01aaf00dcd00727c03b4e01ebf00fec0084440449e023990127900999c04fce029790158c00b37405d62816c140f04819d000d2d606b7f036cf81bec00e3f60742d03b3281e2480f5ee07d4303fcb8207941085c086ab04485822db411b78090450495882544c12ec8099f104e2c827acc142000a381052eb82a0bc154da0ac9a0577e82c4cc1669e0b55205bc682e654177020bd4c05fa883046c1858a0c44e06306831e2c191f20ca3f065b20332e419b920cebb067bd0341cc1a24a0d1ad0690504744c07bf690000000229d75b40002a2037480ad)) Kq
theorem bOF:aj0 2 15 7 68447000000000000 0 2208075 2433479 0 0 ⟨10000,35668803956,15670,34007797627,0,0⟩:=
 bN8
private theorem bOv:bGP.af2.Valid 15 4 ⟨11,3123,2459,1875,668,0,0,15670,2138367057⟩:=⟨bMW,by decide,by decide,by decide⟩
private theorem bOM:(bGY 2 15 7 68447000000000000 2208075 2433479 4 ⟨11,3123,2459,1875,668,0,0,15670,2138367057⟩):=bGZ bOv bOF
private theorem bOk:Info 2 15 7 68447000000000000 68447000000000000 68367046423 ⟨7,28,9,2,2,88303⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,233,3940509,147600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bN9:aj0 2 15 7 68447000000000000 1 2208075 2433479 132178 163005 ⟨10000,36828097012,16118,34250820000,2138367057,15670⟩:=
 buy bOk (bH1 0x11c4d2dc023abb1de050a4bc3a4e9c23dc624586bd6969258000bba71f71c034df409563a3400c5c40a4ce91d0e440a034dae26723c6e143 (bG0 0x15bc61d000000078544000)) Kq
theorem bOG:aj0 2 15 7 68447000000000000 1 2208075 2433479 132178 163005 ⟨10000,36828097012,16118,34250820000,2138367057,15670⟩:=
 bN9
private theorem bOw:bGP.af2.Valid 15 4 ⟨11,2854,2693,1827,799,0,0,16118,2160460000⟩:=⟨(bMM.bH2 Dp),by decide,by decide,by decide⟩
private theorem bON:(bGY 2 15 7 68447000000000000 2208075 2433479 4 ⟨11,2854,2693,1827,799,0,0,16118,2160460000⟩):=bOM.step (m:=163005) Kq bOw bOG
private theorem bOp:bGX 2 15 7 68447000000000000 2208075 2433479 4:=bON.done Dp Kq
private theorem bOl:Info 2 15 7 68447000000000000 68447000000000000 68367046423 ⟨7,28,9,2,2,88303⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,233,3940509,147600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bOb:aj0 2 15 7 68447000000000000 0 2433480 2489831 0 0 ⟨10000,33091603230,14489,34250820000,0,0⟩:=
 buy bOl (bH1 0x38ae1d828e523ffd2c6184165a0ea800000000000000000029f3ba68c76aac679652a58d345101a202ca06021968b82a78d61135b0d52e43 (bG0 0xb677006ea10043ebc02a4ad01ac150113d680b580407a5b0054d1a83cb480f1a0d48ffa3821b40593c3180b2be3410201f3ea6e12cc400032228250010)) Kq
private theorem bOc:aj0 2 15 7 68447000000000000 0 2489832 2546182 0 0 ⟨10000,33091603230,14489,34250820000,0,0⟩:=
 buy bOl (bH1 0x3d506faabaac33b84218c3adc19b0600000000000000000039d4f39c23ca00884217620ded3dfd48c3014701ecc92c3efa02754a0d5692c3 (bG0 0xe43f808a1d80549aa03488d02121001543640dec38095423066a66848b6983537be2846e04db9e7b1d44b4c2a0f0902344192857c4dc0003222ac88010)) Kq
private theorem bOa:aj0 2 15 7 68447000000000000 0 2433480 2546182 0 0 ⟨10000,33091603230,14489,34250820000,0,0⟩:=
 (aj0.bHP bOb bOc)
private theorem bOd:aj0 2 15 7 68447000000000000 0 2546183 2658884 0 0 ⟨10000,33091603230,14489,34250820000,0,0⟩:=
 buy bOl (bH1 0x165d969c0327eb9e1c9379dbff63fa00000000000000000000ec2e1062b4376272c05c9720f629fc9d9fea00adc3302daf00a276ccc7cc18 (bG0 0x40d7c02c1b001efac0169d78114bdc0dfc6f0c0ca80b098591ab1bc1023f2b28f19a1340003221719800a)) Kq
private theorem bOe:aj0 2 15 7 68447000000000000 0 2658885 2891789 0 0 ⟨10000,33091603230,14489,34250820000,0,0⟩:=
 buy bOl (bH1 0x1a6ef7340678550915e6ff14fefc6000000000000000000001546119d139d7b2f98075b92341a2a1db088400a033490a3cb9e08361880f6c (bG0 0x216f42b800000099474000)) Kq
theorem bOH:aj0 2 15 7 68447000000000000 0 2433480 2891789 0 0 ⟨10000,33091603230,14489,34250820000,0,0⟩:=
 (aj0.bHP bOa (aj0.bHP bOd bOe))
private theorem bOx:bGP.af2.Valid 15 4 ⟨11,2328,1306,3183,0,0,0,14489,2160460000⟩:=⟨(bMR.bH2 Dp),by decide,by decide,by decide⟩
private theorem bOO:(bGY 2 15 7 68447000000000000 2433480 2891789 4 ⟨11,2328,1306,3183,0,0,0,14489,2160460000⟩):=bGZ bOx bOH
private theorem bOq:bGX 2 15 7 68447000000000000 2433480 2891789 4:=bOO.done Dp Kq
theorem bOA:bGX 2 15 7 68447000000000000 (131962*15) 2891789 4:=(bGX.join bOo (bGX.join bOp bOq))
private theorem bOm:Info 2 15 7 68447000000000000 68447000000000000 68367046423 ⟨7,28,9,2,2,88303⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,233,3940509,147600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bOf:aj0 2 15 7 68447000000000000 0 1979430 2891789 0 0 ⟨10000,38749954000,16344,34711800000,0,0⟩:=
 buy bOm (bH1 0x1c6990d008125eef921cdce0caae52000000000000000000018437454b009406d68092aa2fd41ce64a764a00b9337b894e74e68934e875c3 (bG0 0x24d741d4000000a0134000)) Kq
theorem bOI:aj0 2 15 7 68447000000000000 0 1979430 2891789 0 0 ⟨10000,38749954000,16344,34711800000,0,0⟩:=
 bOf
private theorem bOy:bGP.af2.Valid 15 5 ⟨10,2234,3250,503,852,886,0,16344,2160460000⟩:=⟨(bMS.bH2 Dp),by decide,by decide,by decide⟩
private theorem bOP:(bGY 2 15 7 68447000000000000 1979430 2891789 5 ⟨10,2234,3250,503,852,886,0,16344,2160460000⟩):=bGZ bOy bOI
private theorem bOr:bGX 2 15 7 68447000000000000 1979430 2891789 5:=bOP.done Dp Kq
theorem bOB:bGX 2 15 7 68447000000000000 (131962*15) 2891789 5:=bOr
end aaa.adI.bGP
end
section
open aaa.aap.bF8 (bG0 bH1)
namespace aaa.adI.bGP
open aap bF8 bF1
private theorem bPq:Info 3 15 7 68447000000000000 68421282350166800 68341328773 ⟨7,26,4,1,2,88473⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,487,8232849,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bO9:aj0 3 15 7 68447000000000000 0 1979430 2433479 0 0 ⟨10000,34622011986,15343,33656374776,0,0⟩:=
 buy bPq (bH1 0x25113a0e0375f09c09dbb89d472d9c00000000000000000000e49b9914153cdbd580490dedaf181f619a49007a4312ecbcb9e06eec07cc18 (bG0 0x521f424166121d94b4c65ab8fc2107717b8dd595d40002c1205a0006)) Kq
private theorem bPa:aj0 3 15 7 68447000000000000 0 2433480 2658884 0 0 ⟨10000,34622011986,15343,33656374776,0,0⟩:=
 buy bPq (bH1 0x25b6233c0324e633c857535418a67c00000000000000000000ffe20a4c83e663c2c047a3cb261469d9b384005b2308ffb0b3da705e47cc18 (bG0 0x54002e0013000b0005c00260017000b80058002a0017000b80064002c0017000b8005c00360016000c80064002e001c000b8006c002e001d000c0006c0036001b000c800780036001b000d80074003c001b000e8007c003a001e000f80074003e0020000f800740046001f00100008400420021001280078004a00210011800940044002500128008c004e002400138009c004a00280014800940052002b0014000a40052002d0014800b00056002d0016800bc0058002d0018800b40066002e0018800c4006600320019800cc006a0035001b000d4006a0039001b800e800720039001d800ec0078003d001e800f40086003c002080104008a004000228010c008e004500240011c009600470026801300096004f00278013c00a0005500288014c00b20054002c8015c00ba005a002d8017c00be006100310018c00ca006500358019800d6006d0036801c400e000730039801dc00f2007a003d801f401020082004180214010e008d00450023c011e0095004a802600136009d004e80294014800a90054802bc016200b2005b802ec017a00c0006280324019200d100690035c01b200e100718039801d600f1007a803e401f8010500838043c02260118008f8048c025a012e009c804ec028e014900a90056402c6016700b8805d80302018b00c88067c034801af00dc80714039a01da00f2807c403f6020a010a80894045e024301260097404de027d014780a80056602c5016c80bbc06040317019780d1c06ba037601c980eac079603e4020281094088e04670246012c409b205030296815580b0e05b502f6818740ca40691036581c2c0e9e078c03ee820a410f208ca04928260c13ca0a4d055902cac17460c230654834c81b960e69078a83efc20f01145090b84be427c614d40af685c24306a196c0d69870fc3b8e1f65108a08bfc49f6271914ac8aed85cc631291a138dd2c753c3e632125919ec95ce4f922a6a96914c006660a36649ceecf61682af454a24d453836a5335738aded9836ecb5f6a78b788dcda4efcb7bd6bfafe097b097486f2c422600015a1894fa74000022100ba4166)) Kq
private theorem bPb:aj0 3 15 7 68447000000000000 0 2658885 2771587 0 0 ⟨10000,34622011986,15343,33656374776,0,0⟩:=
 buy bPq (bH1 0x2904a92a044c4bf99fa19ae55d92c000000000000000000001134fb80150532207c0636cfd5a1e6072a5dd009f432c733e744c7c5847cc18 (bG0 0x10450026100059ac00d5900201b004e3200c10001e41804d4600c9b2021bf405d2e010b530324880a11fc23166889808f5687fb748e203280d88ae223c40002e10d300014)) Kq
private theorem bPc:aj0 3 15 7 68447000000000000 0 2771588 2891789 0 0 ⟨10000,34622011986,15343,33656374776,0,0⟩:=
 buy bPq (bH1 0x23836b3402932f8dcbf85ba14346000000000000000000000068160b6ff95cadb2403f66dab54f1596234900dcb2ce363ee8786d05666c88 (bG0 0x1b7c4030d64063c2c20292f6e4fee0d926398cd7d72c0003011fcc0006)) Kq
theorem bPG:aj0 3 15 7 68447000000000000 0 1979430 2891789 0 0 ⟨10000,34622011986,15343,33656374776,0,0⟩:=
 (aj0.bHP bO9 (aj0.bHP bPa (aj0.bHP bPb bPc)))
private theorem bPy:bGP.af2.Valid 15 3 ⟨12,3633,4319,1024,0,0,0,15343,2149337898⟩:=⟨bMN,by decide,by decide,by decide⟩
private theorem bPL:(bGY 3 15 7 68447000000000000 1979430 2891789 3 ⟨12,3633,4319,1024,0,0,0,15343,2149337898⟩):=bGZ bPy bPG
private theorem bPr:Info 3 15 7 68447000000000000 68421282350166800 68341328773 ⟨7,26,4,1,2,88473⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,487,8232849,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bPd:aj0 3 15 7 68447000000000000 1 1979430 2891789 132178 162947 ⟨10000,35017993572,15486,33789840000,2149337898,15343⟩:=
 buy bPr (bH1 0x23c1e61c0479991ed85a30b4b339343ab4fd1823ada94dde8009dea288cf7d623f80d99a248a9f41fe008bb9dd14bf7fd08e8a6f3846f720 (bG0 0x24b5112c00000081c18000)) Kq
theorem bPH:aj0 3 15 7 68447000000000000 1 1979430 2891789 132178 162947 ⟨10000,35017993572,15486,33789840000,2149337898,15343⟩:=
 bPd
private theorem bPz:bGP.af2.Valid 15 3 ⟨12,4514,5486,0,0,0,0,15486,2160460000⟩:=⟨(bMK.bH2 (by decide)),by decide,by decide,by decide⟩
private theorem bPM:(bGY 3 15 7 68447000000000000 1979430 2891789 3 ⟨12,4514,5486,0,0,0,0,15486,2160460000⟩):=bPL.step (m:=162947) Kq bPz bPH
private theorem bPv:bGX 3 15 7 68447000000000000 1979430 2891789 3:=bPM.done (by decide) Kq
theorem bPD:bGX 3 15 7 68447000000000000 (131962*15) 2891789 3:=bPv
private theorem bPs:Info 3 15 7 68447000000000000 68421282350166800 68341328773 ⟨7,26,4,1,2,88473⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,487,8232849,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bPe:aj0 3 15 7 68447000000000000 0 1979430 2433479 0 0 ⟨10000,35745605336,15796,33683987481,0,0⟩:=
 buy bPs (bH1 0x2584aa7a039eebd23dac050c89199800000000000000000000d6111d8c1ff1600b4051bb32852d4f93571200a5a325c7c55dcc7150a7cc18 (bG0 0x3d2700d7e283688e1138fd6f255c102a1fc0da7c8b00002e1210cc006)) Kq
private theorem bPf:aj0 3 15 7 68447000000000000 0 2433480 2546182 0 0 ⟨10000,35745605336,15796,33683987481,0,0⟩:=
 buy bPs (bH1 0x26e7c588038b652b98ac92e1968ae400000000000000000000f7dbaf1d0dccca2e0054cf4fadc39c9e8b9b008fa31f0e3eec2c754547cc18 (bG0 0x788001fa000848002320009300026e000a40002b4000b7800307000ce000364000e78003d80010580045c0012a0004f8001550005b800188c0069a001c78007ac0021480090200272800aac002e9800cc200380000f71004410012e20053e80176e00690801d920085c80260600adf00320500e78804380013d4805e0601c21008818029a400ce8e040fd814cbc06c80c241c61d7e4a96b16279eb0b86ae34bc78ebe504027700056e6b0a2e340c0002c10446803e)) Kq
private theorem bPh:aj0 3 15 7 68447000000000000 0 2546183 2574358 0 0 ⟨10000,35745605336,15796,33683987481,0,0⟩:=
 buy bPs (bH1 0x307e261609cc95484f3d4a589624bc00000000000000000000005f20402185dd85417df3db0fa8ccf1b7fa026ca4c512ea83e496c369f219 (bG0 0x1dd8002494002d680039680049fc14677856197c195e082320103259dc4b29287585ecc0c9d147b62225530404c6a8f0fc20c0c000301138b0010)) Kq
private theorem bPj:aj0 3 15 7 68447000000000000 0 2574359 2602533 0 0 ⟨10000,35745605336,15796,33683987481,0,0⟩:=
 buy bPs (bH1 0x37be450e10b6f998690582f17aa53a00000000000000000001a0f8c07cf9fee5d6022acd604e7e2f25a985020f25202a79ff0cac1b6b57a8 (bG0 0x39d40046a80057a4006e68008ddc00ba7000fbb4015f484b8f54a8c2f4560158867054dc71097673ae72fdb20571fc49203b290000301164f4010)) Kq
private theorem bPg:aj0 3 15 7 68447000000000000 0 2546183 2602533 0 0 ⟨10000,35745605336,15796,33683987481,0,0⟩:=
 (aj0.bHP bPh bPj)
private theorem bPk:aj0 3 15 7 68447000000000000 0 2602534 2658884 0 0 ⟨10000,35745605336,15796,33683987481,0,0⟩:=
 buy bPs (bH1 0x1fe5f22001c909081619dd6ffe85ec00000000000000000000009881a04da126d54046253370c42206b7dd0195931cddc7a704631e266c88 (bG0 0x3390007920011f4002ae00067f000fee00279c29bfd099df905aa7e0ebd042732186ae7012c18e36515ca25c89f1ee05ff4d31c1d8602245230a46b2240002e10a830014)) Kq
private theorem bPl:aj0 3 15 7 68447000000000000 0 2658885 2715236 0 0 ⟨10000,35745605336,15796,33683987481,0,0⟩:=
 buy bPs (bH1 0x213b84e80216e55788c687e94d721600000000000000000000007a283c97c19050404d6592456c614cee090190331e45463e00674a066c88 (bG0 0x73000140c003a502ad820bdc470fcb0a394bb0e783940349206b48460b4b3f8c0002e01415800a)) Kq
private theorem bPm:aj0 3 15 7 68447000000000000 0 2715237 2771587 0 0 ⟨10000,35745605336,15796,33683987481,0,0⟩:=
 buy bPs (bH1 0x221b7d9a0290f15d5a8ce40eae7a0800000000000000000000012f10ad7b58482f8052a9b7be7b3a997c8901959324e1454d506a12866c88 (bG0 0xcc6e8a2f444c17c23f6909e492c00030131800003)) Kq
private theorem bPn:aj0 3 15 7 68447000000000000 0 2771588 2891789 0 0 ⟨10000,35745605336,15796,33683987481,0,0⟩:=
 buy bPs (bH1 0x237dfa580276306c6ae065575ba0160000000000000000000001b5c435136516ed805ebf7c3d22e1f10a2401a3433c9143df786e8006828b (bG0 0x2e50006ce001014002688005d3000e420023840059d8753f712aa820e18fc25aef8677ff1254d635d204a4223a065f368116743e9ce0294e758a9013e40002e10bb80014)) Kq
theorem bPI:aj0 3 15 7 68447000000000000 0 1979430 2891789 0 0 ⟨10000,35745605336,15796,33683987481,0,0⟩:=
 (aj0.bHP bPe (aj0.bHP bPf (aj0.bHP bPg (aj0.bHP bPk (aj0.bHP bPl (aj0.bHP bPm bPn))))))
private theorem bPA:bGP.af2.Valid 15 4 ⟨11,3640,2043,1627,1063,0,0,15796,2108929771⟩:=⟨bMO,by decide,by decide,by decide⟩
private theorem bPN:(bGY 3 15 7 68447000000000000 1979430 2891789 4 ⟨11,3640,2043,1627,1063,0,0,15796,2108929771⟩):=bGZ bPA bPI
private theorem bPt:Info 3 15 7 68447000000000000 68421282350166800 68341328773 ⟨7,26,4,1,2,88473⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,487,8232849,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bPo:aj0 3 15 7 68447000000000000 1 1979430 2891789 132178 164623 ⟨10000,37338456222,16345,34250820000,2108929771,15796⟩:=
 buy bPt (bH1 0x22dab4de043fe7557b70b553f73a0625577abee1b1e10bd580293fdfd3a88563f100aa2ceb3c7590a581b39198044c6fcd59f26c21e7355f (bG0 0x23ae9a380000007e278000)) Kq
theorem bPJ:aj0 3 15 7 68447000000000000 1 1979430 2891789 132178 164623 ⟨10000,37338456222,16345,34250820000,2108929771,15796⟩:=
 bPo
private theorem bPB:bGP.af2.Valid 15 4 ⟨11,2627,1567,2278,1250,0,0,16345,2160460000⟩:=⟨(bML.bH2 (by decide)),by decide,by decide,by decide⟩
private theorem bPO:(bGY 3 15 7 68447000000000000 1979430 2891789 4 ⟨11,2627,1567,2278,1250,0,0,16345,2160460000⟩):=bPN.step (m:=164623) Kq bPB bPJ
private theorem bPw:bGX 3 15 7 68447000000000000 1979430 2891789 4:=bPO.done (by decide) Kq
theorem bPE:bGX 3 15 7 68447000000000000 (131962*15) 2891789 4:=bPw
private theorem bPu:Info 3 15 7 68447000000000000 68421282350166800 68341328773 ⟨7,26,4,1,2,88473⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,487,8232849,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bPp:aj0 3 15 7 68447000000000000 0 1979430 2891789 0 0 ⟨10000,38749954000,16344,34711800000,0,0⟩:=
 buy bPu (bH1 0x2a58c5f407e6a48cf08cdc5f0aca2e00000000000000000001204d9097c89afa95006a0a53dbdc1b6435e900a6c333ab4e74e67f3d07cc18 (bG0 0x2cb4a9a40000009471c000)) Kq
theorem bPK:aj0 3 15 7 68447000000000000 0 1979430 2891789 0 0 ⟨10000,38749954000,16344,34711800000,0,0⟩:=
 bPp
private theorem bPC:bGP.af2.Valid 15 5 ⟨10,2234,3250,503,852,886,0,16344,2160460000⟩:=⟨(bMS.bH2 (by decide)),by decide,by decide,by decide⟩
private theorem bPP:(bGY 3 15 7 68447000000000000 1979430 2891789 5 ⟨10,2234,3250,503,852,886,0,16344,2160460000⟩):=bGZ bPC bPK
private theorem bPx:bGX 3 15 7 68447000000000000 1979430 2891789 5:=bPP.done (by decide) Kq
theorem bPF:bGX 3 15 7 68447000000000000 (131962*15) 2891789 5:=bPx
end aaa.adI.bGP
end
section
open aaa.aap.bF8 (bG0 bH1)
namespace aaa.adI.bGP
open aap bF8 bF1
private theorem bOX:Info 2 15 7 68447000000000000 68447000000000000 68367046423 ⟨7,28,9,2,2,88303⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,233,3940509,147600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bOQ:aj0 2 15 7 68447000000000000 0 1979430 2433479 0 0 ⟨10000,42253965168,17288,36294479376,0,0⟩:=
 buy bOX (bH1 0x18824306059f1dbe6d27ec3a98f95c000000000000000000013433f7ee7fc0a7028076953e1ad78531a2ca00bb736da1bcb9e07d8b4875c3 (bG0 0x1e33d8d00000009277c000)) Kq
private theorem bOR:aj0 2 15 7 68447000000000000 0 2433480 2658884 0 0 ⟨10000,42253965168,17288,36294479376,0,0⟩:=
 buy bOX (bH1 0x1783a0e604ce2773e46e0959f9fbf200000000000000000000df56b4bff1ee4f31c0a56b705bf517b40283013ed3b35639704684942875c3 (bG0 0x2fcc5b9ed49b610994a88930999840003223dde8003)) Kq
private theorem bOT:aj0 2 15 7 68447000000000000 0 2658885 2715236 0 0 ⟨10000,42253965168,17288,36294479376,0,0⟩:=
 buy bOX (bH1 0x379729ca9feb53a7323ef59515421a000000000000000000001b417c92ff2bbb33e091ef6d19fde05a1a9f050ada104d7209874c0f54bc82 (bG0 0xc5fee0ea36a11749a14fdee1978261f2ef22685d22ffd783c36424bdfca5f9c1e77ab1293628ab08feacb38de90255e09a6b81d540003022b0b0010)) Kq
private theorem bOU:aj0 2 15 7 68447000000000000 0 2715237 2771587 0 0 ⟨10000,42253965168,17288,36294479376,0,0⟩:=
 buy bOX (bH1 0x304837a859d21fae6cc9e42b02ba32000000000000000000000000000000000000116d155729414b7ea3800451c8990dfa08d71c6e3195b4 (bG0 0xca2120edbae1198e414fe86193a6a1e88322531f82d924a3808fa44f2e85488ea669efe7a66ce8e31609f84a2901c5cdba4fc3bcc00030224de8010)) Kq
private theorem bOS:aj0 2 15 7 68447000000000000 0 2658885 2771587 0 0 ⟨10000,42253965168,17288,36294479376,0,0⟩:=
 (aj0.bHP bOT bOU)
private theorem bOV:aj0 2 15 7 68447000000000000 0 2771588 2891789 0 0 ⟨10000,42253965168,17288,36294479376,0,0⟩:=
 buy bOX (bH1 0x132eb676021a4e8489581788a22a7a000000000000000000000000000000000000005ccffc9a0525f24f6601a3433479bee8786e80066c88 (bG0 0xfcb7a2837dc67a4790dd8b2c335473d5752c0b3af426d71b0969016022d908bcd280002e2157c000a)) Kq
theorem bO5:aj0 2 15 7 68447000000000000 0 1979430 2891789 0 0 ⟨10000,42253965168,17288,36294479376,0,0⟩:=
 (aj0.bHP bOQ (aj0.bHP bOR (aj0.bHP bOS bOV)))
private theorem bO1:bGP.af2.Valid 15 6 ⟨9,0,4500,0,0,1714,358,17288,2285093264⟩:=⟨bMT,by decide,by decide,by decide⟩
private theorem bO7:(bGY 2 15 7 68447000000000000 1979430 2891789 6 ⟨9,0,4500,0,0,1714,358,17288,2285093264⟩):=bGZ bO1 bO5
private theorem bOZ:bGX 2 15 7 68447000000000000 1979430 2891789 6:=bO7.done (by decide) Kq
theorem bO3:bGX 2 15 7 68447000000000000 (131962*15) 2891789 6:=bOZ
private theorem bOY:Info 2 15 7 68447000000000000 68447000000000000 68367046423 ⟨7,28,9,2,2,88303⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,233,3940509,147600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bOW:aj0 2 15 7 68447000000000000 0 1979430 2891789 0 0 ⟨10000,42100793968,16904,36224775544,0,0⟩:=
 buy bOY (bH1 0x1c06eb7c075783a83ecb2c6230d71a000000000000000000014728f8ff248503d5007ef6a88f5ed336274e00bfa3407b4e74e68934e7cc18 (bG0 0x23ee5c0c000000a0134000)) Kq
theorem bO6:aj0 2 15 7 68447000000000000 0 1979430 2891789 0 0 ⟨10000,42100793968,16904,36224775544,0,0⟩:=
 bOW
private theorem bO2:bGP.af2.Valid 15 7 ⟨8,0,0,2609,1620,1054,0,16904,2234336943⟩:=⟨bMU,by decide,by decide,by decide⟩
private theorem bO8:(bGY 2 15 7 68447000000000000 1979430 2891789 7 ⟨8,0,0,2609,1620,1054,0,16904,2234336943⟩):=bGZ bO2 bO6
private theorem bO0:bGX 2 15 7 68447000000000000 1979430 2891789 7:=bO8.done (by decide) Kq
theorem bO4:bGX 2 15 7 68447000000000000 (131962*15) 2891789 7:=bO0
end aaa.adI.bGP
end
section
open aaa.aap.bF8 (bG0 bH1)
namespace aaa.adI.bGP
open aap bF8 bF1
private theorem bPX:Info 3 15 7 68447000000000000 68421282350166800 68341328773 ⟨7,26,4,1,2,88473⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,487,8232849,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bPR:aj0 3 15 7 68447000000000000 0 1979430 2433479 0 0 ⟨10000,42253965168,17288,36294479376,0,0⟩:=
 buy bPX (bH1 0x26c010aa05d17bff6e89c8dbf6e4f200000000000000000000f8d771c6f50c5b25404a2c902f1d1af62d9b0070c30ecbce74e67150a7cc18 (bG0 0x2a07162c00000084334000)) Kq
private theorem bPS:aj0 3 15 7 68447000000000000 0 2433480 2658884 0 0 ⟨10000,42253965168,17288,36294479376,0,0⟩:=
 buy bPX (bH1 0x3b132296131165dc837faef1dc14fc000000000000000000030cc1fc167350d6f5424e5678348d23a1def001ba3519a878e4e4b5876ba55a (bG0 0x58001400060001700050001800058001800064001600068001800064001a00060001a00070001900070001c00068001c0007c001c00070001e00084001e000700022000780023000800022000880023000880022000980024000940026000980026000a00029000a0002a000a0002f000a0002e000b0002c000cc002c000c00030000c80035000c80034000d00039000d80036000e8003a000f4003a000f8003e00104004200100004200110004900118004800120004e00134004e0013800540014c005600158005600170005f001700060001900063001a00068001a8006e001c40074001d00076001f0007f00200008400218008d0023000900025000980027c009e0029000a8002b800b3002d000ba0030800c70032800d00035800da0039c00e6003c000f6004040104004300116004800127004c0013a005080150005740162005c8017e0062c019a0069001b60071801d90079001fa008380223008d0024c00980027e00a5402b09ddab3aec09448265b09e8829040a9d82bff0b6102f260c38032a80d24c36780e2103aa80f3a03f47106b8443e11bc049cb132b84fc014bf05662167e45d9c185f065981a7946e461cbb077ce1f3c0825b21f408da024ec89a142831ca77e2ba88b61c2f79cc5b8337d0d67437d30e86f3c5e8faf2412b90ea94618922764b25936de504b54b02553d15ec05a19971e35e9e182f662c5192c9665599f8a69451a9fa6b8cdb1006cd400003fd81174146000024101c3c0ee)) Kq
private theorem bPT:aj0 3 15 7 68447000000000000 0 2658885 2715236 0 0 ⟨10000,42253965168,17288,36294479376,0,0⟩:=
 buy bPX (bH1 0x205e73d001ef683eb79e0c23348e5a000000000000000000000079b26c7690d4ba004927cf74a56e96f93d018ad31bab472eb0648ae66c88 (bG0 0x77500299800f2019ea54af9ca1fe574e689b739477f31b6066fc3b0b2f0cdc0002c0138cc00a)) Kq
private theorem bPU:aj0 3 15 7 68447000000000000 0 2715237 2771587 0 0 ⟨10000,42253965168,17288,36294479376,0,0⟩:=
 buy bPX (bH1 0x21dfb2640283bd68c40d20c1b24aec0000000000000000000000819225f0880c470051a4d9a5342c6d48f901959324e1454d506958266c88 (bG0 0xd120522a4f9417937f11086f16000030131290003)) Kq
private theorem bPV:aj0 3 15 7 68447000000000000 0 2771588 2891789 0 0 ⟨10000,42253965168,17288,36294479376,0,0⟩:=
 buy bPX (bH1 0x237db3c8026dfa6a073a824062af8a000000000000000000000000000000000000005ccffc9a0525f24f6601a3433479c3df786e80066c88 (bG0 0x2e50006c600100c002658005cf000e3e00235c0059887538f129e5e0e13c425a188675cd124efa35c284a3fa5a0604d68094b43f7de02955ed0a8e0eac0002e10bb80014)) Kq
theorem bP8:aj0 3 15 7 68447000000000000 0 1979430 2891789 0 0 ⟨10000,42253965168,17288,36294479376,0,0⟩:=
 (aj0.bHP bPR (aj0.bHP bPS (aj0.bHP bPT (aj0.bHP bPU bPV))))
private theorem bP4:bGP.af2.Valid 15 6 ⟨9,0,4500,0,0,1714,358,17288,2285093264⟩:=⟨bMT,by decide,by decide,by decide⟩
private theorem bQa:(bGY 3 15 7 68447000000000000 1979430 2891789 6 ⟨9,0,4500,0,0,1714,358,17288,2285093264⟩):=bGZ bP4 bP8
private theorem bPZ:bGX 3 15 7 68447000000000000 1979430 2891789 6:=bQa.done Dp Kq
theorem bP6:bGX 3 15 7 68447000000000000 (131962*15) 2891789 6:=bPZ
private theorem bPY:Info 3 15 7 68447000000000000 68421282350166800 68341328773 ⟨7,26,4,1,2,88473⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,487,8232849,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bPW:aj0 3 15 7 68447000000000000 0 1979430 2891789 0 0 ⟨10000,42100793968,16904,36224775544,0,0⟩:=
 buy bPY (bH1 0x2de7cfd00a03fd0b22af80f8cca41a0000000000000000000168d39a0c11a45c4280763959c3766cef36410096832b4cce74e68934e7cc18 (bG0 0x30b77bd0000000a0130000)) Kq
theorem bP9:aj0 3 15 7 68447000000000000 0 1979430 2891789 0 0 ⟨10000,42100793968,16904,36224775544,0,0⟩:=
 bPW
private theorem bP5:bGP.af2.Valid 15 7 ⟨8,0,0,2609,1620,1054,0,16904,2234336943⟩:=⟨bMU,by decide,by decide,by decide⟩
private theorem bQb:(bGY 3 15 7 68447000000000000 1979430 2891789 7 ⟨8,0,0,2609,1620,1054,0,16904,2234336943⟩):=bGZ bP5 bP9
private theorem bP0:bGX 3 15 7 68447000000000000 1979430 2891789 7:=bQb.done Dp Kq
theorem bP7:bGX 3 15 7 68447000000000000 (131962*15) 2891789 7:=bP0
private theorem bP1:Low 0 15 7 68447000000000000 (131962*15) 2891789:=by
 apply pack Dp Dp
 intro t hl hu
 change 3≤t at hl
 interval_cases t
 · exact bNE
 · exact bNF
 · exact bNG
 · exact bNH
 · exact bNI
private theorem bP2:Low 2 15 7 68447000000000000 (131962*15) 2891789:=by
 apply pack Dp Dp
 intro t hl hu
 change 3≤t at hl
 interval_cases t
 · exact bOz
 · exact bOA
 · exact bOB
 · exact bO3
 · exact bO4
private theorem bP3:Low 3 15 7 68447000000000000 (131962*15) 2891789:=by
 apply pack Dp Dp
 intro t hl hu
 change 3≤t at hl
 interval_cases t
 · exact bPD
 · exact bPE
 · exact bPF
 · exact bP6
 · exact bP7
theorem bPQ:bGc 15 7 68447:=by
 refine bIM (j:=2891789) Dp Dp Dp ?_ ?_
 · exact⟨by decide,by decide+kernel,[⟨8401,4926,8423,133,2900131,330026313274612⟩,⟨6233,3690,6262,99,2919668,102256110213032⟩,⟨2101,1239,2109,33,2948597,1309574997726⟩,⟨1582,952,1597,25,3011285,442447302065⟩,⟨997,604,1001,15,3148691,71637204826⟩,⟨558,345,564,8,3472128,7587779557⟩,⟨1345,926,1423,20,3922072,357139344258⟩],by decide+kernel⟩
 exact⟨bP1,fun _=>bP2,fun _=>bP3⟩
end aaa.adI.bGP
end
section
namespace aaa.adI.bGP
open aap bF8 bF1
theorem bVs:bGQ.Net 132178 14 5132 4868 0 0 0 0 14868 2112614020:=bGQ.bGW 0x24021478000001388008006b560000004d702c0221d8000001d0a01c01495300000138800400297b80000033a0100095db400000e850040022e60000003e8004001d4c0000004d702c0121e001fd83b1c00c0043f900000138802400ad76094003c2401400571e0940015140040009c4000001388 Kq
theorem bVt:bGQ.Net 132178 14 4514 5486 0 0 0 0 15486 2160385925:=bGQ.bGW 0x3402f557c00001e3f00400379c00000027102c0226ac000001e3f0fc0b6dc781498bbb800c0080c88000009c4020012e6dc00001e3f01400c59d012fc10af004001e3f0000004e202c01305c041a438b200c004c6d816c80fbc02400b8530baa034e6014005abd0baa00dd6004000ab70000011a2 Kq
theorem bVu:bGQ.Net 132178 13 3865 2058 1466 1145 0 0 15814 2101592681:=bGQ.bGW 0x1000e041783ee492890d00a054f02f1c8a5c0040031244010c02a403402280540bb0289d004002708400b00371058030bd8c0b54543d004001cdc8000004e200c00479780000123d00c004363c000013880040012e280f1006f10080021560320c0b740040009c4000001388 Kq
theorem bVv:bGQ.Net 132178 13 2859 2490 1816 1019 0 0 16344 2160360000:=bGQ.bGW 0x1dc1b19680628114ad0140100b2003b40d6c054040b13c0e203adf1040b38c9c22d0ce83058032d960017c55b7004002300400000429004001e7c0000004e2014007883800001fec0040016674000006ef00400136940e400718008001ff8036d40e30004000a66800001243 Kq
theorem bVw:bGQ.Net 132178 13 2328 1306 3183 0 0 0 14489 2160367575:=bGQ.bGW 0x60056587c0000389905804908a40000389901c015989c000013880480320e0c00003899040027f928000038990040024780000003e80300176b6c00003899028010cd840000389900c00474e000001388018006b8a00000389900c00285681b74254d0040009c4000001388 Kq
end aaa.adI.bGP
end
section
namespace aaa.adI.bGP
open aap bF8 bF1
theorem bVx:bGQ.Net 132178 12 2316 3250 588 852 802 0 16344 2160360000:=bGQ.bGW 0xb408eecc00f107b6805403d1d7003b03f701040b0fe280380d3140040024fa8000003e801400aa7a800001574004001e650000004e202c011ade02e003f5400c004b79814a8104a02400b86e0bb0034d40040010d10200c056e004000aba00000119c Kq
theorem bVy:bGQ.Net 132178 11 1982 3176 771 0 938 486 16344 2160360000:=bGQ.bGW 0x1c0148c44000014fb00c0082a50000009c40040024ef8000003e801400adcf0000014fb004001e784000004e2014007870c00001fec00c004494003d0140700c003b4f03170140700400103181c9c06ad004000a7d800001215 Kq
theorem bVz:bGQ.Net 132178 10 0 0 2975 1698 784 0 17156 2267645768:=bGQ.bGW 0x17c12d2e3cec0d140c0c4083b1b876ccad4301400bb4e0015c14fa0a805861b036e0c48101c00b4bac01782d5400400181600000071b0040012c40000009c400c002567021202c0d004000aa88000011bf Kq
theorem bVA:bGQ.Net 132178 14 6569 3431 0 0 0 0 14793 2028038604:=bGQ.bGW 0x2401e5f940000138802001897d40000134300400308100000027101c012cd080000138801800e4da80000134300c0070e08000009c40040020178000003e800c00562c800000d67004001a8b4000004e200c003fc340000138803800e68985a8477bf014004eb283a3025eb0040009c4000001388 Kq
theorem bVB:bGQ.Net 132178 13 4225 1778 1388 1221 0 0 15609 2083171850:=bGQ.bGW 0x21c1d20434950134a32901f66970afd5ae8c0b4088a344376c75a4020014f0a407a418c91040a86fec48b0c8fd05803039ec11445359004001c3c0000004e200c004a5880000112300c00429040000138800c0037008275015ed0080021a402edc0ad80040009c4000001388 Kq
theorem bVC:bGQ.Net 132178 13 3397 1321 2641 0 0 0 13962 2101551308:=bGQ.bGW 0x1000e17740000091702c023d65c00001b4502801de81c00001b4500c008263c000009170200138dc800001b4501c00f3c5000001b45008003d7ac0000091700c00525d400000f7a00c00442c400001388004001190c00000917008001cbf014a414a20040009c4000001388 Kq
theorem bVD:bGQ.Net 132178 14 6824 3176 0 0 0 0 14850 2013339490:=bGQ.bGW 0x2401df4000000138801000c1014000009ab004002fc1c0000027101c01295400000138800400258080000033900c006f620000009c4004001f980000003e800c005aa8000000c68004001a4b8000004e200c003f04000001388024008fb802a404ff8014004d3402a4028e80040009c4000001388 Kq
end aaa.adI.bGP
end
section
namespace aaa.adI.bGP
open aap bF8 bF1
theorem bVE:bGQ.Net 132178 13 4210 1747 1467 1109 0 0 15433 2079495958:=bGQ.bGW 0x21c1cc0a58790138932901f589e08c15ae4c01400efd5004cc0d4406003df1ec104c4b731040a6916833b0cc0d05802fa5d4088454a9004001c2fc000004e20040019040000005a100c00426040000138802400a3e1871f042870040010aa8165005bb0040009c4000001388 (by decide+kernel)
theorem bVF:bGQ.Net 132178 13 3535 1293 2586 0 0 0 13879 2094253946:=bGQ.bGW 0x600547454000036370580478acc0000363705003bb98400003637048030c7c40000363700400273b80000035e03801e75ac00003637030017050400003637004001bb2c0000050d00c0043c4c0000138801800693b800003637008001cf60143414340040009c4000001388 (by decide+kernel)
end aaa.adI.bGP
end
section
open aaa.aap.bF8 (bG0 bH1)
namespace aaa.adI.bGP
open aap bF8 bF1
private theorem bXn:Info 2 17 7 70311000000000000 70311000000000000 70217586719 ⟨7,32,9,2,2,88349⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,302,5103898,147600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bWZ:aj0 2 17 7 70311000000000000 0 2243354 2435526 0 0 ⟨10000,39207839714,15609,37566994050,0,0⟩:=
 buy bXn (bH1 0x1fabad6c0f8fcbc4b3e554b70b771200000000000000000003fbde34027c81a736c1c36973e28e58d7a0660120d4e192425568a98debeb90 (bG0 0xb039dbfd26c90ffa9c7989120dc0003014f200003)) Kq
private theorem bW0:aj0 2 17 7 70311000000000000 0 2435527 2529776 0 0 ⟨10000,39207839714,15609,37566994050,0,0⟩:=
 buy bXn (bH1 0x1d97e2dc0aac75563bd92245cd594c00000000000000000002f1e38ffd71816328815462a6fcaea55f6e0d0107f4833c3cb1fc9e7d2afc80 (bG0 0x126c801571e01924c01dbb202377802ac040341b604049c0506de066238083f240ada6a0e91c013f9ba5b9fa0916bec32e636387ce43d1732100a3c9994b5289800030210cf0014)) Kq
private theorem bW1:aj0 2 17 7 70311000000000000 0 2529777 2576901 0 0 ⟨10000,39207839714,15609,37566994050,0,0⟩:=
 buy bXn (bH1 0x1d7fb5a60b8b18cbcbc3fe8bd694260000000000000000000263452153bddd23ff418bfd6f7070db30d62d016924b002c767f4a1d38afc80 (bG0 0x40d2a058f1807e59e0bb30ea8d8a8ae55b26da4028d2d10ad3b2e9022447616e0910c0003021f77000a)) Kq
private theorem bW2:aj0 2 17 7 70311000000000000 0 2576902 2624026 0 0 ⟨10000,39207839714,15609,37566994050,0,0⟩:=
 buy bXn (bH1 0x1cd199860bf28f66f99173939c2c9e000000000000000000014d282dbb877a024701df784471aa2efb9335020264fab94bff0ea4058afc80 (bG0 0x31deb06e80d024f9203079ce4014e454dbc46f46c08e11caacea041021e9eb17b6d5500003021fe4800a)) Kq
theorem bX5:aj0 2 17 7 70311000000000000 0 2243354 2624026 0 0 ⟨10000,39207839714,15609,37566994050,0,0⟩:=
 (aj0.bHP bWZ (aj0.bHP bW0 (aj0.bHP bW1 bW2)))
private theorem bXK:bGP.af2.Valid 17 4 ⟨13,4225,1778,1388,1221,0,0,15609,2083171850⟩:=⟨bVB,by decide,by decide,by decide⟩
private theorem bYj:(bGY 2 17 7 70311000000000000 2243354 2624026 4 ⟨13,4225,1778,1388,1221,0,0,15609,2083171850⟩):=bGZ bXK bX5
private theorem bXo:Info 2 17 7 70311000000000000 70311000000000000 70217586719 ⟨7,32,9,2,2,88349⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,302,5103898,147600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bW3:aj0 2 17 7 70311000000000000 1 2243354 2624026 132178 166662 ⟨10000,41656321584,16344,38571740000,2083171850,15609⟩:=
 buy bXo (bH1 0x12fcb5ca02c9eedc5d93eaf4dd75e4165c42e172005cc99000099ebc1b851d1ba68087280259d7f0c75ba059bae3edddc62a6e6a9e66f928 (bG0 0x187b28380000007c634000)) Kq
theorem bX6:aj0 2 17 7 70311000000000000 1 2243354 2624026 132178 166662 ⟨10000,41656321584,16344,38571740000,2083171850,15609⟩:=
 bW3
private theorem bXL:bGP.af2.Valid 17 4 ⟨13,2859,2490,1816,1019,0,0,16344,2160460000⟩:=⟨(bVv.bH2 Dp),by decide,by decide,by decide⟩
private theorem bYk:(bGY 2 17 7 70311000000000000 2243354 2624026 4 ⟨13,2859,2490,1816,1019,0,0,16344,2160460000⟩):=bYj.step (m:=166662) Kq bXL bX6
private theorem bXA:bGX 2 17 7 70311000000000000 2243354 2624026 4:=bYk.done Dp Kq
private theorem bXp:Info 2 17 7 70311000000000000 70311000000000000 70217586719 ⟨7,32,9,2,2,88349⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,302,5103898,147600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bW4:aj0 2 17 7 70311000000000000 0 2624027 2718277 0 0 ⟨10000,35181142900,13962,37805927004,0,0⟩:=
 buy bXp (bH1 0x164a56a0038e388db053988ef049f400000000000000000000d571da9e94d1936180733fac315b64d3679000ed8369a13267147916880f6c (bG0 0x6b3c41257d833ed109924e1daeddceb1de12a176a98ab0885ee01a7a58109a72100002e1178b400a)) Kq
private theorem bW5:aj0 2 17 7 70311000000000000 0 2718278 2812527 0 0 ⟨10000,35181142900,13962,37805927004,0,0⟩:=
 buy bXp (bH1 0x179ae106056c255aa356c26c1ae5a6000000000000000000010ad472688a4e967a0079274f87d2c76d89c900cda35d94af00a27ef2e80f6c (bG0 0x1bd00a3c000000941b4000)) Kq
private theorem bW6:aj0 2 17 7 70311000000000000 0 2812528 3008527 0 0 ⟨10000,35181142900,13962,37805927004,0,0⟩:=
 buy bXp (bH1 0x1af137f8079ce414b67cd013671150000000000000000000016e038888f731b348c08f2cdcc32887fb574a00bde375cc3cb9e087f7885505 (bG0 0x21a436d80000009ea0c000)) Kq
theorem bX7:aj0 2 17 7 70311000000000000 0 2624027 3008527 0 0 ⟨10000,35181142900,13962,37805927004,0,0⟩:=
 (aj0.bHP bW4 (aj0.bHP bW5 bW6))
private theorem bXM:bGP.af2.Valid 17 4 ⟨13,3397,1321,2641,0,0,0,13962,2101551308⟩:=⟨bVC,by decide,by decide,by decide⟩
private theorem bYl:(bGY 2 17 7 70311000000000000 2624027 3008527 4 ⟨13,3397,1321,2641,0,0,0,13962,2101551308⟩):=bGZ bXM bX7
private theorem bXq:Info 2 17 7 70311000000000000 70311000000000000 70217586719 ⟨7,32,9,2,2,88349⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,302,5103898,147600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bW7:aj0 2 17 7 70311000000000000 1 2624027 3008527 132178 169413 ⟨10000,36921857314,14489,38571740000,2101551308,13962⟩:=
 buy bXq (bH1 0x145faeec03a511786f25f3ff9fcaae250c4ddb852bff3ec480005e66c826c688d780c8f614af1f3d06cbe469d3a43f2e34dae276e4a6f928 (bG0 0x18b10dac0000008ab54000)) Kq
theorem bX8:aj0 2 17 7 70311000000000000 1 2624027 3008527 132178 169413 ⟨10000,36921857314,14489,38571740000,2101551308,13962⟩:=
 bW7
private theorem bXN:bGP.af2.Valid 17 4 ⟨13,2328,1306,3183,0,0,0,14489,2160460000⟩:=⟨(bVw.bH2 Dp),by decide,by decide,by decide⟩
private theorem bYm:(bGY 2 17 7 70311000000000000 2624027 3008527 4 ⟨13,2328,1306,3183,0,0,0,14489,2160460000⟩):=bYl.step (m:=169413) Kq bXN bX8
private theorem bXB:bGX 2 17 7 70311000000000000 2624027 3008527 4:=bYm.done Dp Kq
theorem bXX:bGX 2 17 7 70311000000000000 (131962*17) 3008527 4:=(bGX.join bXA bXB)
private theorem bXv:Info 2 17 7 70311000000000000 70311000000000000 70217586719 ⟨7,32,9,2,2,88349⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,302,5103898,147600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bXd:aj0 2 17 7 70311000000000000 0 2243354 3008527 0 0 ⟨10000,43071899184,16344,39032720000,0,0⟩:=
 buy bXv (bH1 0x1d2b20a808ce35c0b4b3b03710d926000000000000000000017a33030926c5331f00978e909fc47695bf9700bb23805cce74e68934e875c3 (bG0 0x26a56cdc000000a0134000)) Kq
theorem bYd:aj0 2 17 7 70311000000000000 0 2243354 3008527 0 0 ⟨10000,43071899184,16344,39032720000,0,0⟩:=
 bXd
private theorem bXS:bGP.af2.Valid 17 5 ⟨12,2316,3250,588,852,802,0,16344,2160460000⟩:=⟨(bVx.bH2 Dp),by decide,by decide,by decide⟩
private theorem bYr:(bGY 2 17 7 70311000000000000 2243354 3008527 5 ⟨12,2316,3250,588,852,802,0,16344,2160460000⟩):=bGZ bXS bYd
private theorem bXE:bGX 2 17 7 70311000000000000 2243354 3008527 5:=bYr.done Dp Kq
theorem bXZ:bGX 2 17 7 70311000000000000 (131962*17) 3008527 5:=bXE
private theorem bXx:Info 2 17 7 70311000000000000 70311000000000000 70217586719 ⟨7,32,9,2,2,88349⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,302,5103898,147600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bXf:aj0 2 17 7 70311000000000000 0 2243354 2624026 0 0 ⟨10000,43305993776,16344,39493700000,0,0⟩:=
 buy bXx (bH1 0x150b70b8031ff89bddd90f7501ee80000000000000000000008666b882483cba43404534e79560742833c000cae2fe603cb9e06b4d87226d (bG0 0x1a10c4f80000007d2fc000)) Kq
private theorem bXg:aj0 2 17 7 70311000000000000 0 2624027 2812527 0 0 ⟨10000,43305993776,16344,39493700000,0,0⟩:=
 buy bXx (bH1 0x153f9030037622c7818a4abf6973fa000000000000000000009f2458c1a0f96d30004d964fdfa6b7713cd100c3630152af00a27150a7226d (bG0 0x193dc49400000084334000)) Kq
private theorem bXi:aj0 2 17 7 70311000000000000 0 2812528 2910527 0 0 ⟨10000,43305993776,16344,39493700000,0,0⟩:=
 buy bXx (bH1 0x3af73b0ab330322ae5ce99e3ab15d80000000000000000001d188b0748740a26efda3eea2987c7dc878e12031fb920abf8e7234f94946ce6 (bG0 0x1c7ae022b7402ae4a035ce0044b0e196614f55b3a340de44073da4ff23262e778794662922530ab72dac1ddbc9022da40aa119c7c0003022b800010)) Kq
private theorem bXj:aj0 2 17 7 70311000000000000 0 2910528 3008527 0 0 ⟨10000,43305993776,16344,39493700000,0,0⟩:=
 buy bXx (bH1 0x401d80b4da8c1e5c43059eee5333c800000000000000000034fca390e526cd748d5a2cb1bc794fd13cf0f3024468fd8d79086d5e5dd52776 (bG0 0x3354200f8f1804c66e017c83807859e026c4a80cc0aa044c31017d51a08878d848f61e801fa38998f162d4e6e8cdf69a9025453eaafbc6a00003422d6a8010)) Kq
private theorem bXh:aj0 2 17 7 70311000000000000 0 2812528 3008527 0 0 ⟨10000,43305993776,16344,39493700000,0,0⟩:=
 (aj0.bHP bXi bXj)
theorem bYf:aj0 2 17 7 70311000000000000 0 2243354 3008527 0 0 ⟨10000,43305993776,16344,39493700000,0,0⟩:=
 (aj0.bHP bXf (aj0.bHP bXg bXh))
private theorem bXU:bGP.af2.Valid 17 6 ⟨11,1982,3176,771,0,938,486,16344,2160460000⟩:=⟨(bVy.bH2 Dp),by decide,by decide,by decide⟩
private theorem bYt:(bGY 2 17 7 70311000000000000 2243354 3008527 6 ⟨11,1982,3176,771,0,938,486,16344,2160460000⟩):=bGZ bXU bYf
private theorem bXG:bGX 2 17 7 70311000000000000 2243354 3008527 6:=bYt.done Dp Kq
theorem bX1:bGX 2 17 7 70311000000000000 (131962*17) 3008527 6:=bXG
private theorem bXy:Info 2 17 7 70311000000000000 70311000000000000 70217586719 ⟨7,32,9,2,2,88349⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,302,5103898,147600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bXk:aj0 2 17 7 70311000000000000 0 2243354 3008527 0 0 ⟨10000,47338617800,17156,41026537680,0,0⟩:=
 buy bXy (bH1 0x197ac2ba05ef31efa8b125d2cf1ee800000000000000000000dbc1ad9ee2445273007dfa985418a7b84a0c00eb135ba94e74e67f3d07cc18 (bG0 0x202556fc0000009471c000)) Kq
theorem bYg:aj0 2 17 7 70311000000000000 0 2243354 3008527 0 0 ⟨10000,47338617800,17156,41026537680,0,0⟩:=
 bXk
private theorem bXV:bGP.af2.Valid 17 7 ⟨10,0,0,2975,1698,784,0,17156,2267645768⟩:=⟨bVz,by decide,by decide,by decide⟩
private theorem bYu:(bGY 2 17 7 70311000000000000 2243354 3008527 7 ⟨10,0,0,2975,1698,784,0,17156,2267645768⟩):=bGZ bXV bYg
private theorem bXH:bGX 2 17 7 70311000000000000 2243354 3008527 7:=bYu.done Dp Kq
theorem bX2:bGX 2 17 7 70311000000000000 (131962*17) 3008527 7:=bXH
private theorem bXl:Info 3 17 7 70311000000000000 70281102317686800 70187689036 ⟨7,30,4,1,2,88572⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,636,10766033,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bWQ:aj0 3 17 7 70311000000000000 0 2243354 2624026 0 0 ⟨10000,35866044132,14850,36051072860,0,0⟩:=
 buy bXl (bH1 0x370713de0f9f06b2cc274bcc17054200000000000000000004b3ee9bed97e4fd214170f9b5faec5cff273f00a084acf7cd1ccaa3d5abeb90 (bG0 0xc16001a52003970007dd8011400025fa0053d000b9e8019ce0039a400813c0122c00291f005d8000d5cc01ebe00473b00a62401870003a02808b1e01516e033cc00811881470c034c8a08b50817965041def0bea8823fe147226817d9e35344855bea1c024c4ab8e52c3680002e10a0f4024)) Kq
private theorem bWR:aj0 3 17 7 70311000000000000 0 2624027 3008527 0 0 ⟨10000,35866044132,14850,36051072860,0,0⟩:=
 buy bXl (bH1 0x38496476112fe5886632a3c5bae67a00000000000000000004b5e8f2fe20554a5f4129da2e2bd3788e40e00068f44218b9efa4a6290afc80 (bG0 0xb3ed82751489c7562ff2275b0f82181532916cd625c0002e130768006)) Kq
theorem bX3:aj0 3 17 7 70311000000000000 0 2243354 3008527 0 0 ⟨10000,35866044132,14850,36051072860,0,0⟩:=
 (aj0.bHP bWQ bWR)
private theorem bXI:bGP.af2.Valid 17 3 ⟨14,6824,3176,0,0,0,0,14850,2013339490⟩:=⟨bVD,by decide,by decide,by decide⟩
private theorem bYh:(bGY 3 17 7 70311000000000000 2243354 3008527 3 ⟨14,6824,3176,0,0,0,0,14850,2013339490⟩):=bGZ bXI bX3
private theorem bXm:Info 3 17 7 70311000000000000 70281102317686800 70187689036 ⟨7,30,4,1,2,88572⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,636,10766033,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bWS:aj0 3 17 7 70311000000000000 1 2243354 2435526 132178 173127 ⟨10000,39111810588,15486,38110760000,2013339490,14850⟩:=
 buy bXm (bH1 0x1eb8b230021a5ce357eced5e237cd80759ed761a0b68379a80009645446e38c4160056323bbc29ecc9afc029ac738ba35026305f0f46f928 (bG0 0x15a31263dcf3e144701a902049100003012c5c4003)) Kq
private theorem bWT:aj0 3 17 7 70311000000000000 1 2435527 2529776 132178 173127 ⟨10000,39111810588,15486,38110760000,2013339490,14850⟩:=
 buy bXm (bH1 0x214504a002a9355b2568c51e506efa090548b4656cdd7cdc00011a640a1ea253acc06845355823edfbe81529b7b399814cbd066723c6f928 (bG0 0x14eea848e7fa166933510fcd4e80002e03021c003)) Kq
private theorem bWU:aj0 3 17 7 70311000000000000 1 2529777 2624026 132178 173127 ⟨10000,39111810588,15486,38110760000,2013339490,14850⟩:=
 buy bXm (bH1 0x21bad5f00271476af75e158f4c288007504faf612360c04380008c8d2c9c4571dec0694e104ac94aea9ece21ae938e0c4cbd06688526f928 (bG0 0x9bf001b34004f186140088cc1d12d9d8431f9905d23c3f84e065ab810c6034480002e01452c00a)) Kq
private theorem bWV:aj0 3 17 7 70311000000000000 1 2624027 2718277 132178 173127 ⟨10000,39111810588,15486,38110760000,2013339490,14850⟩:=
 buy bXm (bH1 0x1f8caa4e01d0c58d3c83453f509b4405767b3e5efca5837780001e71d1c3ea8246804e21c6c6062196a0a321903346f7c6298c61cf065685 (bG0 0x460c00c378023862a3c46449b4c8a19f9ed07478cc17fa3c6e06001738b74d2580002e11304800a)) Kq
private theorem bWW:aj0 3 17 7 70311000000000000 1 2718278 2812527 132178 173127 ⟨10000,39111810588,15486,38110760000,2013339490,14850⟩:=
 buy bXm (bH1 0x210ec7320265135982b911d3d7b5c6049c835faab32dcd8b0000000000000000000056fd9c5a3d4ebf569f199033498744ae36668b066c88 (bG0 0xed82f652458e16996ef9080d5a40003012fda4003)) Kq
private theorem bWX:aj0 3 17 7 70311000000000000 1 2812528 2906777 132178 173127 ⟨10000,39111810588,15486,38110760000,2013339490,14850⟩:=
 buy bXm (bH1 0x21f239900288e150cd127a573d0d5404d40723af1f2121bd000000000000000000005a91952bad469fcb101990334391c032d06976c64a55 (bG0 0xccdabe461c9a178368310a6d5e000030131374003)) Kq
private theorem bWY:aj0 3 17 7 70311000000000000 1 2906778 3008527 132178 173127 ⟨10000,39111810588,15486,38110760000,2013339490,14850⟩:=
 buy bXm (bH1 0x2484dd6403a340f7acebf40e3147ee03b694ec4d59e95431800059736dbc89de384065a180a78d84a9b5e1118d533507bd48907191863510 (bG0 0x22e88d4b19e82d8400002158548001)) Kq
theorem bX4:aj0 3 17 7 70311000000000000 1 2243354 3008527 132178 173127 ⟨10000,39111810588,15486,38110760000,2013339490,14850⟩:=
 (aj0.bHP bWS (aj0.bHP bWT (aj0.bHP bWU (aj0.bHP bWV (aj0.bHP bWW (aj0.bHP bWX bWY))))))
private theorem bXJ:bGP.af2.Valid 17 3 ⟨14,4514,5486,0,0,0,0,15486,2160460000⟩:=⟨(bVt.bH2 Dp),by decide,by decide,by decide⟩
private theorem bYi:(bGY 3 17 7 70311000000000000 2243354 3008527 3 ⟨14,4514,5486,0,0,0,0,15486,2160460000⟩):=bYh.step (m:=173127) Kq bXJ bX4
private theorem bXz:bGX 3 17 7 70311000000000000 2243354 3008527 3:=bYi.done Dp Kq
theorem bXW:bGX 3 17 7 70311000000000000 (131962*17) 3008527 3:=bXz
private theorem bXr:Info 3 17 7 70311000000000000 70281102317686800 70187689036 ⟨7,30,4,1,2,88572⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,636,10766033,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bW8:aj0 3 17 7 70311000000000000 0 2243354 2624026 0 0 ⟨10000,38753380738,15433,37519207454,0,0⟩:=
 buy bXr (bH1 0x252f9540033b075921d578d26b8ace00000000000000000000c4e8b5c2521c26c20051cca4fc3a633c5eca00a7b32c46ce74e66eec07cc18 (bG0 0x1ff8008b50025f800a6d002da800c9700379800f6b004488013240055e40182e006d8c01f24008ea40290800be74037920105e804dd50175c007185022e880ae5903752011e6305eb68202880b4234415d46338f7b689c5df1bdc75aa845ccc00c50708bcfcf8c0002c106cf8024)) Kq
theorem bX9:aj0 3 17 7 70311000000000000 0 2243354 2624026 0 0 ⟨10000,38753380738,15433,37519207454,0,0⟩:=
 bW8
private theorem bXO:bGP.af2.Valid 17 4 ⟨13,4210,1747,1467,1109,0,0,15433,2079495958⟩:=⟨bVE,by decide,by decide,by decide⟩
private theorem bYn:(bGY 3 17 7 70311000000000000 2243354 2624026 4 ⟨13,4210,1747,1467,1109,0,0,15433,2079495958⟩):=bGZ bXO bX9
private theorem bXs:Info 3 17 7 70311000000000000 70281102317686800 70187689036 ⟨7,30,4,1,2,88572⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,636,10766033,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bW9:aj0 3 17 7 70311000000000000 1 2243354 2624026 132178 167293 ⟨10000,41656321584,16344,38571740000,2079495958,15433⟩:=
 buy bXs (bH1 0x225e2a0e041383c26b3a7e55018f7e165fc3f6bc1de1937e0009aaf0875d948fa04087510ff1d9e28f154059bae3ee674b3dd66a9e66f928 (bG0 0x23571b540000007c634000)) Kq
theorem bYa:aj0 3 17 7 70311000000000000 1 2243354 2624026 132178 167293 ⟨10000,41656321584,16344,38571740000,2079495958,15433⟩:=
 bW9
private theorem bXP:bGP.af2.Valid 17 4 ⟨13,2859,2490,1816,1019,0,0,16344,2160460000⟩:=⟨(bVv.bH2 Dp),by decide,by decide,by decide⟩
private theorem bYo:(bGY 3 17 7 70311000000000000 2243354 2624026 4 ⟨13,2859,2490,1816,1019,0,0,16344,2160460000⟩):=bYn.step (m:=167293) Kq bXP bYa
private theorem bXC:bGX 3 17 7 70311000000000000 2243354 2624026 4:=bYo.done Dp Kq
private theorem bXt:Info 3 17 7 70311000000000000 70281102317686800 70187689036 ⟨7,30,4,1,2,88572⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,636,10766033,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bXa:aj0 3 17 7 70311000000000000 0 2624027 2812527 0 0 ⟨10000,34914947966,13879,37711061298,0,0⟩:=
 buy bXt (bH1 0x27372d3603c864dcdec51f22d39060000000000000000000010ee3c3e910fc7ff88051a0d1660d09dd02a600739317b2b440ba754547cc18 (bG0 0x1966003b54008bdc014c40031ec007968012b4402ece00774a013670033c4408e480195b604bb320ef9a8333720c279635339f47ac080487d9f8a45cfec0002e10c700014)) Kq
private theorem bXb:aj0 3 17 7 70311000000000000 0 2812528 3008527 0 0 ⟨10000,34914947966,13879,37711061298,0,0⟩:=
 buy bXt (bH1 0x2af4f07c084e90518d3430d51598d80000000000000000000167468d7645175e140058b0f3dd898f86ee8a0056330bf0adbe847f3d07cc18 (bG0 0x2dfec4d40000009471c000)) Kq
theorem bYb:aj0 3 17 7 70311000000000000 0 2624027 3008527 0 0 ⟨10000,34914947966,13879,37711061298,0,0⟩:=
 (aj0.bHP bXa bXb)
private theorem bXQ:bGP.af2.Valid 17 4 ⟨13,3535,1293,2586,0,0,0,13879,2094253946⟩:=⟨bVF,by decide,by decide,by decide⟩
private theorem bYp:(bGY 3 17 7 70311000000000000 2624027 3008527 4 ⟨13,3535,1293,2586,0,0,0,13879,2094253946⟩):=bGZ bXQ bYb
private theorem bXu:Info 3 17 7 70311000000000000 70281102317686800 70187689036 ⟨7,30,4,1,2,88572⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,636,10766033,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bXc:aj0 3 17 7 70311000000000000 1 2624027 3008527 132178 170162 ⟨10000,36921857314,14489,38571740000,2094253946,13879⟩:=
 buy bXu (bH1 0x25bc9b20056cd40219109c78e6e3202079ec9e3f4d6f03550003a4c6e31481475200bbc0dee236d271020061cc142b45ca2664753ac6f928 (bG0 0x26a5802c00000088c48000)) Kq
theorem bYc:aj0 3 17 7 70311000000000000 1 2624027 3008527 132178 170162 ⟨10000,36921857314,14489,38571740000,2094253946,13879⟩:=
 bXc
private theorem bXR:bGP.af2.Valid 17 4 ⟨13,2328,1306,3183,0,0,0,14489,2160460000⟩:=⟨(bVw.bH2 Dp),by decide,by decide,by decide⟩
private theorem bYq:(bGY 3 17 7 70311000000000000 2624027 3008527 4 ⟨13,2328,1306,3183,0,0,0,14489,2160460000⟩):=bYp.step (m:=170162) Kq bXR bYc
private theorem bXD:bGX 3 17 7 70311000000000000 2624027 3008527 4:=bYq.done Dp Kq
theorem bXY:bGX 3 17 7 70311000000000000 (131962*17) 3008527 4:=(bGX.join bXC bXD)
private theorem bXw:Info 3 17 7 70311000000000000 70281102317686800 70187689036 ⟨7,30,4,1,2,88572⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,636,10766033,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bXe:aj0 3 17 7 70311000000000000 0 2243354 3008527 0 0 ⟨10000,43071899184,16344,39032720000,0,0⟩:=
 buy bXw (bH1 0x29f06456069432785af5a9e93285520000000000000000000109016467d250fd68406cb1d970a4534947e300af533baa4e74e67d8b47cc18 (bG0 0x234540939f65ddd800002161a50001)) Kq
theorem bYe:aj0 3 17 7 70311000000000000 0 2243354 3008527 0 0 ⟨10000,43071899184,16344,39032720000,0,0⟩:=
 bXe
private theorem bXT:bGP.af2.Valid 17 5 ⟨12,2316,3250,588,852,802,0,16344,2160460000⟩:=⟨(bVx.bH2 Dp),by decide,by decide,by decide⟩
private theorem bYs:(bGY 3 17 7 70311000000000000 2243354 3008527 5 ⟨12,2316,3250,588,852,802,0,16344,2160460000⟩):=bGZ bXT bYe
private theorem bXF:bGX 3 17 7 70311000000000000 2243354 3008527 5:=bYs.done Dp Kq
theorem bX0:bGX 3 17 7 70311000000000000 (131962*17) 3008527 5:=bXF
end aaa.adI.bGP
end
section
open aaa.aap.bF8 (bG0 bH1)
namespace aaa.adI.bGP
open aap bF8 bF1
private theorem bVZ:Info 0 17 7 70311000000000000 70311000000000000 70217586719 ⟨6,16,5,1,1,88329⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,272,4593508,82000,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bVG:aj0 0 17 7 70311000000000000 0 2243354 3008527 0 0 ⟨10000,37237133544,14868,37440916280,0,0⟩:=
 buy bVZ (bH1 0x33f7fb260a8aef5e5034348fc3d35e00000000000000000004181f330f41f175a34108c098a5774dac3a4f005fe43d3ee0d9c69c456afc80 (bG0 0x712800845c009be800b98c00df00010f68014ed401a38802173c02b98003a43005046c072ca00ac0bc111d501d835838ca0d6b298b3416cc03c42028e74a31000030110930014)) Kq
theorem bWw:aj0 0 17 7 70311000000000000 0 2243354 3008527 0 0 ⟨10000,37237133544,14868,37440916280,0,0⟩:=
 bVG
private theorem bWg:bGP.af2.Valid 17 3 ⟨14,5132,4868,0,0,0,0,14868,2112614020⟩:=⟨bVs,by decide,by decide,by decide⟩
private theorem bWG:(bGY 0 17 7 70311000000000000 2243354 3008527 3 ⟨14,5132,4868,0,0,0,0,14868,2112614020⟩):=bGZ bWg bWw
private theorem bV0:Info 0 17 7 70311000000000000 70311000000000000 70217586719 ⟨6,16,5,1,1,88329⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,272,4593508,82000,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bVH:aj0 0 17 7 70311000000000000 1 2243354 3008527 132178 166400 ⟨10000,39111810588,15486,38110760000,2112614020,14868⟩:=
 buy bV0 (bH1 0x21cc9bca035b59e919a15d5f6135c81d0ad8df92dfd769940006354216d33f5e26408d4d081c42c237d66179b2340304c9d5e06a1f666c88 (bG0 0x22cb4e780000007bd04000)) Kq
theorem bWx:aj0 0 17 7 70311000000000000 1 2243354 3008527 132178 166400 ⟨10000,39111810588,15486,38110760000,2112614020,14868⟩:=
 bVH
private theorem bWh:bGP.af2.Valid 17 3 ⟨14,4514,5486,0,0,0,0,15486,2160460000⟩:=⟨(bVt.bH2 Dp),by decide,by decide,by decide⟩
private theorem bWH:(bGY 0 17 7 70311000000000000 2243354 3008527 3 ⟨14,4514,5486,0,0,0,0,15486,2160460000⟩):=bWG.step (m:=166400) Kq bWh bWx
private theorem bV9:bGX 0 17 7 70311000000000000 2243354 3008527 3:=bWH.done Dp Kq
theorem bWq:bGX 0 17 7 70311000000000000 (131962*17) 3008527 3:=bV9
private theorem bV3:Info 0 17 7 70311000000000000 70311000000000000 70217586719 ⟨6,16,5,1,1,88329⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,272,4593508,82000,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bVN:aj0 0 17 7 70311000000000000 0 2243354 2435526 0 0 ⟨10000,39890778156,15814,37806464853,0,0⟩:=
 buy bV3 (bH1 0x245c260402ecdb877f6c0a1461ffbc00000000000000000000e7021679be9408e6c04895eae96fff7c18fc007623112bd6f8546eec07cc18 (bG0 0x2806404713c0910704f8d1fe711d60d303b30df766e4000301205a4006)) Kq
private theorem bVO:aj0 0 17 7 70311000000000000 0 2435527 2529776 0 0 ⟨10000,39890778156,15814,37806464853,0,0⟩:=
 buy bV3 (bH1 0x248fd8c602bbd83b27b19c14a4483400000000000000000000b2564610c88c9289c05ac16753e36468712a00d3733d42dcbf887150a7cc18 (bG0 0x5600017a000668001c80007c800227000990002a4000bd800350000ef00043b0013300057c001950007500eeed87ae380522b418000071068218980a09a0308520ece0c4900616bdb8728722463c8ba5963bd48d32108607f89d970a8b0a4000d19458b9fe2d40002c106f54024)) Kq
private theorem bVP:aj0 0 17 7 70311000000000000 0 2529777 2576901 0 0 ⟨10000,39890778156,15814,37806464853,0,0⟩:=
 buy bV3 (bH1 0x25e72a280371690407c3a42bb4ff50000000000000000000000016d9d89d9d3bb3009bb6438315e9fcfea001eda3d983dc04d476d7280f6c (bG0 0xa52b80e0e4813cd801d1a302d19704acafc8745c90fc30a5446a807a1a598d2b037c000301171bc00a)) Kq
private theorem bVQ:aj0 0 17 7 70311000000000000 0 2576902 2624026 0 0 ⟨10000,39890778156,15814,37806464853,0,0⟩:=
 buy bV3 (bH1 0x256680e4035c95f4fe19c287a82ffe00000000000000000000025e5476b60b3ad4408f0da5a090446e495101e0d3bed85ad1be754547cc18 (bG0 0x1f87e435dad466c6c4e65796844c8e0e051920ea68d4c00030122344006)) Kq
theorem bWA:aj0 0 17 7 70311000000000000 0 2243354 2624026 0 0 ⟨10000,39890778156,15814,37806464853,0,0⟩:=
 (aj0.bHP bVN (aj0.bHP bVO (aj0.bHP bVP bVQ)))
private theorem bWk:bGP.af2.Valid 17 4 ⟨13,3865,2058,1466,1145,0,0,15814,2101592681⟩:=⟨bVu,by decide,by decide,by decide⟩
private theorem bWK:(bGY 0 17 7 70311000000000000 2243354 2624026 4 ⟨13,3865,2058,1466,1145,0,0,15814,2101592681⟩):=bGZ bWk bWA
private theorem bV4:Info 0 17 7 70311000000000000 70311000000000000 70217586719 ⟨6,16,5,1,1,88329⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,272,4593508,82000,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bVR:aj0 0 17 7 70311000000000000 1 2243354 2624026 132178 165050 ⟨10000,41656321584,16344,38571740000,2101592681,15814⟩:=
 buy bV4 (bH1 0x1fc83b8402c712f729c83511182b46167bdd63722e75e96000008de8378f397b5d406fc8c8bc7a745e35e871ac73ce8acd59f263a926616b (bG0 0x20d5c91400000074468000)) Kq
theorem bWB:aj0 0 17 7 70311000000000000 1 2243354 2624026 132178 165050 ⟨10000,41656321584,16344,38571740000,2101592681,15814⟩:=
 bVR
private theorem bWl:bGP.af2.Valid 17 4 ⟨13,2859,2490,1816,1019,0,0,16344,2160460000⟩:=⟨(bVv.bH2 Dp),by decide,by decide,by decide⟩
private theorem bWL:(bGY 0 17 7 70311000000000000 2243354 2624026 4 ⟨13,2859,2490,1816,1019,0,0,16344,2160460000⟩):=bWK.step (m:=165050) Kq bWl bWB
private theorem bWb:bGX 0 17 7 70311000000000000 2243354 2624026 4:=bWL.done Dp Kq
private theorem bV5:Info 0 17 7 70311000000000000 70311000000000000 70217586719 ⟨6,16,5,1,1,88329⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,272,4593508,82000,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bVS:aj0 0 17 7 70311000000000000 0 2624027 2718277 0 0 ⟨10000,36921857314,14489,38571740000,0,0⟩:=
 buy bV5 (bH1 0x1f292042016b350850b6dc17fcbdb200000000000000000000000000000000000000451ff61317261ef2570190331e7b4c537061b2a66c88 (bG0 0x24f00141000aec805f660342a01c9f00fbe808b0404cfb02ac0017d500d574077fc043c18266e815e9c0c91607404043624276541736e0dcb208452c500fc30f381e40f12e8d8bf39e7a1164e96e32d1020c6d54dd69cea157a612000ba3df09beb9580002a105ffc024)) Kq
private theorem bVT:aj0 0 17 7 70311000000000000 0 2718278 2812527 0 0 ⟨10000,36921857314,14489,38571740000,0,0⟩:=
 buy bV5 (bH1 0x214b667201cfef759da504909732ea00000000000000000000020eef249ed2d0d14050b372978d632c378d018fc324dfc9d5e06884a66c88 (bG0 0x82220162c683e9180b84f623d1f8777659b45f26fae0ffc988a06f48028b1482e40002e11452c00a)) Kq
private theorem bVU:aj0 0 17 7 70311000000000000 0 2812528 2906777 0 0 ⟨10000,36921857314,14489,38571740000,0,0⟩:=
 buy bV5 (bH1 0x220ace2801eccf940dec69b5de1cf80000000000000000000000000000000000000056e0e82d127c6070b00190332bb4c9d5e06ae5066c88 (bG0 0x81a040b0b780f971416f8cc23be283bad7c6d3d34e09d22040766072c1870b36ed9c00030114c9000a)) Kq
private theorem bVV:aj0 0 17 7 70311000000000000 0 2906778 3008527 0 0 ⟨10000,36921857314,14489,38571740000,0,0⟩:=
 buy bV5 (bH1 0x23ab9686031fc376a2cc6291ca02a20000000000000000000002d34be2574b4b2f40614de9cf2bf13b186201903332d849d5e07011866c88 (bG0 0x2d394eb997fb7c8000000572ac001)) Kq
theorem bWC:aj0 0 17 7 70311000000000000 0 2624027 3008527 0 0 ⟨10000,36921857314,14489,38571740000,0,0⟩:=
 (aj0.bHP bVS (aj0.bHP bVT (aj0.bHP bVU bVV)))
private theorem bWm:bGP.af2.Valid 17 4 ⟨13,2328,1306,3183,0,0,0,14489,2160460000⟩:=⟨(bVw.bH2 Dp),by decide,by decide,by decide⟩
private theorem bWM:(bGY 0 17 7 70311000000000000 2624027 3008527 4 ⟨13,2328,1306,3183,0,0,0,14489,2160460000⟩):=bGZ bWm bWC
private theorem bWc:bGX 0 17 7 70311000000000000 2624027 3008527 4:=bWM.done Dp Kq
theorem bWs:bGX 0 17 7 70311000000000000 (131962*17) 3008527 4:=(bGX.join bWb bWc)
private theorem bV6:Info 0 17 7 70311000000000000 70311000000000000 70217586719 ⟨6,16,5,1,1,88329⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,272,4593508,82000,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bVW:aj0 0 17 7 70311000000000000 0 2243354 3008527 0 0 ⟨10000,43071899184,16344,39032720000,0,0⟩:=
 buy bV6 (bH1 0x289aceb206d58c6d1eaf8ce30f05380000000000000000000109016467d250fd68406cb1d970a4534947e300af533baa56f8547d8b47cc18 (bG0 0x29a7ba200000009278c000)) Kq
theorem bWD:aj0 0 17 7 70311000000000000 0 2243354 3008527 0 0 ⟨10000,43071899184,16344,39032720000,0,0⟩:=
 bVW
private theorem bWn:bGP.af2.Valid 17 5 ⟨12,2316,3250,588,852,802,0,16344,2160460000⟩:=⟨(bVx.bH2 Dp),by decide,by decide,by decide⟩
private theorem bWN:(bGY 0 17 7 70311000000000000 2243354 3008527 5 ⟨12,2316,3250,588,852,802,0,16344,2160460000⟩):=bGZ bWn bWD
private theorem bWd:bGX 0 17 7 70311000000000000 2243354 3008527 5:=bWN.done Dp Kq
theorem bWt:bGX 0 17 7 70311000000000000 (131962*17) 3008527 5:=bWd
private theorem bV7:Info 0 17 7 70311000000000000 70311000000000000 70217586719 ⟨6,16,5,1,1,88329⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,272,4593508,82000,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bVX:aj0 0 17 7 70311000000000000 0 2243354 3008527 0 0 ⟨10000,43305993776,16344,39493700000,0,0⟩:=
 buy bV7 (bH1 0x289aceb2040ba7ef2440421474fc1a0000000000000000000109016467d250fd68406cb1d970a4534947e300af533baa56f8547d8b47cc18 (bG0 0x148ec024bd404bc35cccf4e8aa7660f682ee0f1a64cc000301249e0006)) Kq
theorem bWE:aj0 0 17 7 70311000000000000 0 2243354 3008527 0 0 ⟨10000,43305993776,16344,39493700000,0,0⟩:=
 bVX
private theorem bWo:bGP.af2.Valid 17 6 ⟨11,1982,3176,771,0,938,486,16344,2160460000⟩:=⟨(bVy.bH2 Dp),by decide,by decide,by decide⟩
private theorem bWO:(bGY 0 17 7 70311000000000000 2243354 3008527 6 ⟨11,1982,3176,771,0,938,486,16344,2160460000⟩):=bGZ bWo bWE
private theorem bWe:bGX 0 17 7 70311000000000000 2243354 3008527 6:=bWO.done Dp Kq
theorem bWu:bGX 0 17 7 70311000000000000 (131962*17) 3008527 6:=bWe
private theorem bV8:Info 0 17 7 70311000000000000 70311000000000000 70217586719 ⟨6,16,5,1,1,88329⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,272,4593508,82000,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bVY:aj0 0 17 7 70311000000000000 0 2243354 3008527 0 0 ⟨10000,47338617800,17156,41026537680,0,0⟩:=
 buy bV8 (bH1 0x28e8be54059e9118d34ed9bcb0ce9a00000000000000000000dbc1ad9ee2445273007dfa985418a7b84a0c00eb135ba9599ea87f3d07cc18 (bG0 0x33e6e8e9d214ee800000062f74001)) Kq
theorem bWF:aj0 0 17 7 70311000000000000 0 2243354 3008527 0 0 ⟨10000,47338617800,17156,41026537680,0,0⟩:=
 bVY
private theorem bWp:bGP.af2.Valid 17 7 ⟨10,0,0,2975,1698,784,0,17156,2267645768⟩:=⟨bVz,by decide,by decide,by decide⟩
private theorem bWP:(bGY 0 17 7 70311000000000000 2243354 3008527 7 ⟨10,0,0,2975,1698,784,0,17156,2267645768⟩):=bGZ bWp bWF
private theorem bWf:bGX 0 17 7 70311000000000000 2243354 3008527 7:=bWP.done Dp Kq
theorem bWv:bGX 0 17 7 70311000000000000 (131962*17) 3008527 7:=bWf
private theorem bV1:Info 2 17 7 70311000000000000 70311000000000000 70217586719 ⟨7,32,9,2,2,88349⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,302,5103898,147600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bVI:aj0 2 17 7 70311000000000000 0 2243354 2624026 0 0 ⟨10000,35938503810,14793,36256860456,0,0⟩:=
 buy bV1 (bH1 0x3f6ada6eda7c2a041126b121ce530c0000000000000000004614bd6e86d1c723ca5ac139bae87bdb50369101dec9ba6ff81fcd4df8b8151b (bG0 0x476801246004ae80132e004eb8014260052b0015320056f80164a005b980177a006078018be0065b001a1a006b6801b8e00717801d220077d801eda007ee0020a20086780229e008e88024be0097580270600a0d00297e00ab4802c2a00b68802f1600c2980324a00cfc0035ba00de580397e00ee1803da200ff580421c0112380471601270804c82013dd8052820156e80590c0172b8060660191480687a01b3480716e01d90807b4c020318086720231e8092d60266280a0ae02a0c80b01802e2a80c19a032c980d53e037fd80eb6603dde81044c044878120c204c138140e6054a481655605e54018eee0697081be2e0760a81f3ea084618230fe0949b02767a0a72882c5260bc0c831de60d39083814a0edb903f02610aec8469fe12abb84ee3a14ced857ace170c0060d4e195c986a0929f0c88632c210ca7843c5211133044d12114ee84594a1176a8460d69000223c2a4fefec0002c2063b807b)) Kq
private theorem bVJ:aj0 2 17 7 70311000000000000 0 2624027 3008527 0 0 ⟨10000,35938503810,14793,36256860456,0,0⟩:=
 buy bV1 (bH1 0x2015604e0e6f78e9df77644724804200000000000000000004568ccfbb34f695ea8144a506938a8c05336a009a645d79ab2aa0a6290afc80 (bG0 0xd95e1a8747b910a20791a132e480003014d8a8003)) Kq
theorem bWy:aj0 2 17 7 70311000000000000 0 2243354 3008527 0 0 ⟨10000,35938503810,14793,36256860456,0,0⟩:=
 (aj0.bHP bVI bVJ)
private theorem bWi:bGP.af2.Valid 17 3 ⟨14,6569,3431,0,0,0,0,14793,2028038604⟩:=⟨bVA,by decide,by decide,by decide⟩
private theorem bWI:(bGY 2 17 7 70311000000000000 2243354 3008527 3 ⟨14,6569,3431,0,0,0,0,14793,2028038604⟩):=bGZ bWi bWy
private theorem bV2:Info 2 17 7 70311000000000000 70311000000000000 70217586719 ⟨7,32,9,2,2,88349⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,302,5103898,147600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bVK:aj0 2 17 7 70311000000000000 1 2243354 2624026 132178 172291 ⟨10000,39111810588,15486,38110760000,2028038604,14793⟩:=
 buy bV2 (bH1 0x127343100289172b1e33d5fa5951500a4822d3fa6c82ee4800127647c563267786406887658827593e1c66319e039d0c462a6e6723c6f928 (bG0 0x17f16eb800000078544000)) Kq
private theorem bVL:aj0 2 17 7 70311000000000000 1 2624027 2812527 132178 172291 ⟨10000,39111810588,15486,38110760000,2028038604,14793⟩:=
 buy bV2 (bH1 0x11537f3001d9d67d90e8d3231af5bc07c13b8b39e281966f000000000000000000005adefbbbe2eb75ae54299c436963ac3be6651ba66c88 (bG0 0x10fc35a5915d6e780000214ea38001)) Kq
private theorem bVM:aj0 2 17 7 70311000000000000 1 2812528 3008527 132178 172291 ⟨10000,39111810588,15486,38110760000,2028038604,14793⟩:=
 buy bV2 (bH1 0x137a380c024c436eb304444af0164a079c1eb5319a6ba01d800000000000000000006e05d0a676c12d7c7e219db36c0cc0a3726e80066c88 (bG0 0x113f722b8aa46f01191d2632df0787607152af2dae02a76c6d269014828611a9dd800002e2157c000a)) Kq
theorem bWz:aj0 2 17 7 70311000000000000 1 2243354 3008527 132178 172291 ⟨10000,39111810588,15486,38110760000,2028038604,14793⟩:=
 (aj0.bHP bVK (aj0.bHP bVL bVM))
private theorem bWj:bGP.af2.Valid 17 3 ⟨14,4514,5486,0,0,0,0,15486,2160460000⟩:=⟨(bVt.bH2 Dp),by decide,by decide,by decide⟩
private theorem bWJ:(bGY 2 17 7 70311000000000000 2243354 3008527 3 ⟨14,4514,5486,0,0,0,0,15486,2160460000⟩):=bWI.step (m:=172291) Kq bWj bWz
private theorem bWa:bGX 2 17 7 70311000000000000 2243354 3008527 3:=bWJ.done Dp Kq
theorem bWr:bGX 2 17 7 70311000000000000 (131962*17) 3008527 3:=bWa
end aaa.adI.bGP
end
section
open aaa.aap.bF8 (bG0 bH1)
namespace aaa.adI.bGP
open aap bF8 bF1
private theorem bYB:Info 3 17 7 70311000000000000 70281102317686800 70187689036 ⟨7,30,4,1,2,88572⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,636,10766033,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bYw:aj0 3 17 7 70311000000000000 0 2243354 2624026 0 0 ⟨10000,43305993776,16344,39493700000,0,0⟩:=
 buy bYB (bH1 0x2795baea0576538a14960db66d89f200000000000000000000f409dff5c3f6b69bc0567e60fcb2aa9d913d0095c323e14e74e6754547cc18 (bG0 0x30b92261e40a5a00000005b35c001)) Kq
private theorem bYx:aj0 3 17 7 70311000000000000 0 2624027 2812527 0 0 ⟨10000,43305993776,16344,39493700000,0,0⟩:=
 buy bYB (bH1 0x2547451403a3559531f9858e17adf800000000000000000000a00fd3732ae17188004d5b477acd7b1ae8b500c1b3007a3f9a7c7150a7226d (bG0 0x20d20439dc41c3162a91b294fc0002a134e14003)) Kq
private theorem bYy:aj0 3 17 7 70311000000000000 0 2812528 2906777 0 0 ⟨10000,43305993776,16344,39493700000,0,0⟩:=
 buy bYB (bH1 0x21fee6c0024775c8bb25fc094cb2c20000000000000000000000bd6501e7047a04c0543ae33183c0619f8b0186e326e2c2f9f86976c66c88 (bG0 0x8ae0018300046440a40691013a10bc483c7ac8f28fc424d1706c01c10bbbb6b00002e01481c00a)) Kq
private theorem bYz:aj0 3 17 7 70311000000000000 0 2906778 3008527 0 0 ⟨10000,43305993776,16344,39493700000,0,0⟩:=
 buy bYB (bH1 0x21480bf4029ae8f834dfae96749a4a0000000000000000000000384715384c7bc28045bc98963f76d35e64017322efe5bee878674a05e0bf (bG0 0x2a1f16297ccd4f000000050560001)) Kq
theorem bYM:aj0 3 17 7 70311000000000000 0 2243354 3008527 0 0 ⟨10000,43305993776,16344,39493700000,0,0⟩:=
 (aj0.bHP bYw (aj0.bHP bYx (aj0.bHP bYy bYz)))
private theorem bYI:bGP.af2.Valid 17 6 ⟨11,1982,3176,771,0,938,486,16344,2160460000⟩:=⟨(bVy.bH2 Dp),by decide,by decide,by decide⟩
private theorem bYO:(bGY 3 17 7 70311000000000000 2243354 3008527 6 ⟨11,1982,3176,771,0,938,486,16344,2160460000⟩):=bGZ bYI bYM
private theorem bYD:bGX 3 17 7 70311000000000000 2243354 3008527 6:=bYO.done Dp Kq
theorem bYK:bGX 3 17 7 70311000000000000 (131962*17) 3008527 6:=bYD
private theorem bYC:Info 3 17 7 70311000000000000 70281102317686800 70187689036 ⟨7,30,4,1,2,88572⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,636,10766033,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bYA:aj0 3 17 7 70311000000000000 0 2243354 3008527 0 0 ⟨10000,47338617800,17156,41026537680,0,0⟩:=
 buy bYC (bH1 0x29e2000805ab3ca06db272c0d68a0400000000000000000000dbc1ad9ee2445273007dfa985418a7b84a0c00eb135ba94e74e67f3d07cc18 (bG0 0x4c94bbd1b361f35bb31425fb640002c13b608003)) Kq
theorem bYN:aj0 3 17 7 70311000000000000 0 2243354 3008527 0 0 ⟨10000,47338617800,17156,41026537680,0,0⟩:=
 bYA
private theorem bYJ:bGP.af2.Valid 17 7 ⟨10,0,0,2975,1698,784,0,17156,2267645768⟩:=⟨bVz,by decide,by decide,by decide⟩
private theorem bYP:(bGY 3 17 7 70311000000000000 2243354 3008527 7 ⟨10,0,0,2975,1698,784,0,17156,2267645768⟩):=bGZ bYJ bYN
private theorem bYE:bGX 3 17 7 70311000000000000 2243354 3008527 7:=bYP.done Dp Kq
theorem bYL:bGX 3 17 7 70311000000000000 (131962*17) 3008527 7:=bYE
private theorem bYF:Low 0 17 7 70311000000000000 (131962*17) 3008527:=by
 apply pack Dp Dp
 intro t hl hu
 change 3≤t at hl
 interval_cases t
 · exact bWq
 · exact bWs
 · exact bWt
 · exact bWu
 · exact bWv
private theorem bYG:Low 2 17 7 70311000000000000 (131962*17) 3008527:=by
 apply pack Dp Dp
 intro t hl hu
 change 3≤t at hl
 interval_cases t
 · exact bWr
 · exact bXX
 · exact bXZ
 · exact bX1
 · exact bX2
private theorem bYH:Low 3 17 7 70311000000000000 (131962*17) 3008527:=by
 apply pack Dp Dp
 intro t hl hu
 change 3≤t at hl
 interval_cases t
 · exact bXW
 · exact bXY
 · exact bX0
 · exact bYK
 · exact bYL
theorem bYv:bGc 17 7 70311:=by
 refine bIM (j:=3008527) Dp Dp Dp ?_ ?_
 · exact⟨by decide,by decide+kernel,[⟨8377,4904,8389,127,3018970,334016550220366⟩,⟨3437,2031,3445,52,3046499,9660109443454⟩,⟨1599,951,1604,24,3098285,459408932875⟩,⟨749,445,753,11,3223015,22232121054⟩,⟨568,351,575,8,3545165,8284643514⟩,⟨523,346,541,7,4150730,7478512246⟩,⟨4988,3622,5351,70,4278624,82735986323567⟩],by decide+kernel⟩
 exact⟨bYF,fun _=>bYG,fun _=>bYH⟩
end aaa.adI.bGP
end
end
section
section
namespace aaa.adI.bGP
open aap bF8 bF1
theorem bYQ:bGQ.Net 132178 15 6569 3431 0 0 0 0 14793 2028038604:=bGQ.bGW 0x4003b5e4000001f402401e5f940000138802001897d40000134300400308100000027101c012cd080000138801800e4da80000134300c0070e08000009c40040020178000003e800c00562c800000d67004001a8b4000004e200c003fc340000138803800e68985a8477bf014004eb283a3025eb0040009c4000001388 (by decide+kernel)
theorem bYR:bGQ.Net 132178 15 3993 4963 522 0 0 0 15486 2160360000:=bGQ.bGW 0x38036890400001e3f03402f547800001e3f00400379b00000027102c0226a1000001e3f0fc0b6d0c01448bbc300c0080c64000009c4020012e67c00001e3f008004f070079406ad004001e3e8000004e202c01304f8419038b500c004c69416bc0fbe00c003d6f83e3011a30040012258255002c5004000ab68000011a3 (by decide+kernel)
theorem bYS:bGQ.Net 132178 14 3312 1885 823 940 739 0 15328 2083171850:=bGQ.bGW 0x4c0480b740d84275b1040d64af803009e450a407d0e8814e86cbc02401abbf804f01868034021349c040029bc06003ad98804e450ca0040022820000003e8004001c678000004e200c004aa340000112300c00429040000138800c0037008275015ed0080020f602c240c340040009c4000001388 (by decide+kernel)
end aaa.adI.bGP
end
section
namespace aaa.adI.bGP
open aap bF8 bF1
theorem bYT:bGQ.Net 132178 14 2048 2588 932 995 835 0 16345 2160449410:=bGQ.bGW 0x240218100065814b51dc1b280f05c81158500c009a398020c08140a8080a47c193c7715034023dd140610296f0040024ee4000003e80040022e140000042e004001e7c4000004e2008003034400000cc500c004353c00c414b500c003abcc2dd014b5008002029037fc0dce004000a7300000122a Kq
theorem bYU:bGQ.Net 132178 13 3118 3250 1390 852 0 0 16344 2160360000:=bGQ.bGW 0x1dc1ac6d9838c11a8c0b408ea6780f107b6805403d140803b03f701040b0fe280380d3140040024fa8000003e801400aa7a800001574004001e650000004e202c011ade02e003f5400c004b79814a8104a02400b86e0bb0034d40040010d10200c056e004000aba00000119c Kq
theorem bYV:bGQ.Net 132178 12 1916 3044 833 0 957 503 16344 2160360000:=bGQ.bGW 0x1c015e4240000138801c014a834000014d900c0082a38000009c40040024ea4000003e801400aeb3c000014d9004001e7b8000004e2014007881000001fec00400165bc000006f300c003a7f42c6014fa0080020120376c0dfc004000a6c800001237 Kq
theorem bYW:bGQ.Net 132178 11 1 0 1575 1842 1669 0 16928 2237509184:=bGQ.bGW 0x1340f3d62cbd20df121040cc6cfcbd20b80204802d57e4175c42cf07c04d96e42eb8721606c038f34c4a007846054020c124102c85ae00c00488f8000013de0040011e68000009c4004000d3200e640cac0040009ef000001332 Kq
theorem bYX:bGQ.Net 132178 15 7511 2489 0 0 0 0 14937 1974342786:=bGQ.bGW 0x400389e8000001f402401cfac80000138802401cfac800001388004002e5d80000027101c011fef80000138800c006bda0000009b900c006b63c000009c4004001ec04000003e8004001ec04000003e800400199fc000004e200c003d00c00001388004000eb68000009b9004000ea60000009c40040009c4000001388 Kq
end aaa.adI.bGP
end
section
namespace aaa.adI.bGP
open aap bF8 bF1
theorem bYY:bGQ.Net 132178 15 6952 3048 0 0 0 0 14878 2005978127:=bGQ.bGW 0x4003a3f0000001f402401dbe000000138801400f300000000be8004002f7500000027101c012794000001388024014ea3800001d0f00c006ea20000009c4004001f580000003e8004001ef80000003f8004001a2b8000004e200c003ea400000138801c006e0881aa43f5d014004c74022402a680040009c4000001388 (by decide+kernel)
theorem bYZ:bGQ.Net 132178 15 4514 5486 0 0 0 0 15486 2160385925:=bGQ.bGW 0x380368a1c00001e3f03402f557c00001e3f00400379c00000027102c0226ac000001e3f0fc0b6dc781498bbb800c0080c88000009c4020012e6dc00001e3f01400c59d012fc10af004001e3f0000004e202c01305c041a438b200c004c6d816c80fbc02400b8530baa034e6014005abd0baa00dd6004000ab70000011a2 (by decide+kernel)
theorem bY0:bGQ.Net 132178 14 3858 1202 757 972 818 0 14722 2046412934:=bGQ.bGW 0x2401fd49000001388030026e17000001cc11480fbb140340ccf4016c10420a43834f6dc024016679800001cc101400c568402000ffc0040021464000003e801800a66b400001cc1004001b2c0000004e200c0040b1c0000138801c00779e83cb838f901400508f84e1022310040009c4000001388 (by decide+kernel)
end aaa.adI.bGP
end
section
open aaa.aap.bF8 (bG0 bH1)
private def bY6:=bG0 0x879c40b8ce0104b5c17fd742547883e1cbc714444e72a9a0b225e071215f0b6ab2ac00030114c9000a
namespace aaa.adI.bGP
open aap bF8 bF1
private theorem bZv:Info 0 18 7 71234000000000000 71234000000000000 71133856866 ⟨6,17,5,1,1,88352⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,306,5167696,82000,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bY7:aj0 0 18 7 71234000000000000 0 2375316 3056352 0 0 ⟨10000,37893812964,14793,38284899060,0,0⟩:=
 buy bZv (bH1 0x346927d00afacb210de5fee3bf8be4000000000000000000041d8806ddd6a0757a01189228778cdc6cc5840074244979664e9c9e5ceafc80 (bG0 0x723000f940021ec004a8800a3600167e0031bc006e4000f5700224a004ce000ad48018890037e0007ff401270802ac600641200ec040231e00547900cdae01fb4804f7180ca83020ec8057bf40f08382a9fa07dfbb13881d4f0de21e5fd55e77ecfc22201439fa8ecd8e400002e109b94024)) Kq
theorem bZ4:aj0 0 18 7 71234000000000000 0 2375316 3056352 0 0 ⟨10000,37893812964,14793,38284899060,0,0⟩:=
 bY7
private theorem bZN:bGP.af2.Valid 18 3 ⟨15,6569,3431,0,0,0,0,14793,2028038604⟩:=⟨bYQ,by decide,by decide,by decide⟩
private theorem b0f:(bGY 0 18 7 71234000000000000 2375316 3056352 3 ⟨15,6569,3431,0,0,0,0,14793,2028038604⟩):=bGZ bZN bZ4
private theorem bZw:Info 0 18 7 71234000000000000 71234000000000000 71133856866 ⟨6,17,5,1,1,88352⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,306,5167696,82000,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bY8:aj0 0 18 7 71234000000000000 1 2375316 2714028 132178 172291 ⟨10000,41157932664,15486,40271220000,2028038604,14793⟩:=
 buy bZw (bH1 0x1f3325a402305d424e59469681dce808b1b737b419dfee5f0000fdb42d6c3d54e00055fb25ed6c088c8484319db36fad49d5e061cf066c88 (bG0 0x271b7d996a365680000004c138001)) Kq
private theorem bY9:aj0 0 18 7 71234000000000000 1 2714029 2881440 132178 172291 ⟨10000,41157932664,15486,40271220000,2028038604,14793⟩:=
 buy bZw (bH1 0x220f857c02edaa3474eded751e92000929b2b49617b8d28c8000dd69f3de847179406d9750554d11519958299db383b749d5e06ae506a400 (bG0 0x22af02811887f1b000002153248001)) Kq
private theorem bZa:aj0 0 18 7 71234000000000000 1 2881441 3056352 132178 172291 ⟨10000,41157932664,15486,40271220000,2028038604,14793⟩:=
 buy bZw (bH1 0x23ad430803596884817c4f6c6d60500826e91f0228cd9ac400011d93d17a45558a4078fb9d7b2dc1622a90219ab381e9c75850701186a400 (bG0 0x2d304cb19893324000000572ac001)) Kq
theorem bZ5:aj0 0 18 7 71234000000000000 1 2375316 3056352 132178 172291 ⟨10000,41157932664,15486,40271220000,2028038604,14793⟩:=
 (aj0.bHP bY8 (aj0.bHP bY9 bZa))
private theorem bZO:bGP.af2.Valid 18 3 ⟨15,3993,4963,522,0,0,0,15486,2160460000⟩:=⟨(bYR.bH2 Dp),by decide,by decide,by decide⟩
private theorem b0g:(bGY 0 18 7 71234000000000000 2375316 3056352 3 ⟨15,3993,4963,522,0,0,0,15486,2160460000⟩):=b0f.step (m:=172291) Kq bZO bZ5
private theorem bZG:bGX 0 18 7 71234000000000000 2375316 3056352 3:=b0g.done Dp Kq
theorem bZY:bGX 0 18 7 71234000000000000 (131962*18) 3056352 3:=bZG
private theorem bZB:Info 0 18 7 71234000000000000 71234000000000000 71133856866 ⟨6,17,5,1,1,88352⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,306,5167696,82000,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bZk:aj0 0 18 7 71234000000000000 0 2375316 2714028 0 0 ⟨10000,40574400384,15328,39650165900,0,0⟩:=
 buy bZB (bH1 0x364b2e020bfbea7b1d77b216c47056000000000000000000041b6a8a2b47396ae0c13d46fdb27e9719488b00a5f4510d7375c0a5ce6ae3a4 (bG0 0x1900019c001a0001b0001cc001c0001dc001e0001e800204002000022400220002380024400258002740026800290002a4002b0002cc002e0002e800314003280034400348003800038c003b8003cc003f0004100043c0046000484004a8004e000504005400056c00598005e00060c0065800694006d8007200076c007b80082400860008c8009440099800a1c00a9000b0800b9c00c3800cc400d7000e2800ef400fb00109401180012800139c014c00160401760018c801a7c01c2801e1c0201802260024e40278802a8c02dd00316803584039e003eec0445004a9805184059600623613179b49603be9c4095845bdc4b508517685833c5f810678a47036079b888411c8f2e09b404a8120b5db0c47f4d3c08e3c44f40f904bf1157b525b79357d543fc9514815cdfd662316d38c0017b8e8fcfc6140002810318407b)) Kq
private theorem bZm:aj0 0 18 7 71234000000000000 0 2714029 2797734 0 0 ⟨10000,40574400384,15328,39650165900,0,0⟩:=
 buy bZB (bH1 0x2c5831d805fefeac222a43f67bb0920000000000000000000000418bbfc26e4fb04115ec58719468fc8b220224f45c6adb8d888b3ac8f486 (bG0 0xf9bf025bde05c6940e58082434b05d1ea0f4c8c29435872ba514ac763e3e84c529ea9435d90d81ffbfc8604abfdd8da973a80002e1120c4010)) Kq
private theorem bZn:aj0 0 18 7 71234000000000000 0 2797735 2881440 0 0 ⟨10000,40574400384,15328,39650165900,0,0⟩:=
 buy bZB (bH1 0x3544ada80c31eea5c770757b45836a0000000000000000000289812c5d79f55606818ea7401424248e69370143f4904779a336a58b0aa5ce (bG0 0x21fc0029940033b400413800540c006eb44fe1143c30802590b435eb6c50a6dc7e79d4d06f8164cff65bc78e054f5681110feec00030115758010)) Kq
private theorem bZl:aj0 0 18 7 71234000000000000 0 2714029 2881440 0 0 ⟨10000,40574400384,15328,39650165900,0,0⟩:=
 (aj0.bHP bZm bZn)
private theorem bZo:aj0 0 18 7 71234000000000000 0 2881441 3056352 0 0 ⟨10000,40574400384,15328,39650165900,0,0⟩:=
 buy bZB (bH1 0x220ee7ea0202c6d53b006aacf939de0000000000000000000000a292a2c44c572d005982f1d540d016dbae018c33340649d5e06ae5066c88 bY6) Kq
theorem b0a:aj0 0 18 7 71234000000000000 0 2375316 3056352 0 0 ⟨10000,40574400384,15328,39650165900,0,0⟩:=
 (aj0.bHP bZk (aj0.bHP bZl bZo))
private theorem bZT:bGP.af2.Valid 18 4 ⟨14,3312,1885,823,940,739,0,15328,2083171850⟩:=⟨bYS,by decide,by decide,by decide⟩
private theorem b0l:(bGY 0 18 7 71234000000000000 2375316 3056352 4 ⟨14,3312,1885,823,940,739,0,15328,2083171850⟩):=bGZ bZT b0a
private theorem bZC:Info 0 18 7 71234000000000000 71234000000000000 71133856866 ⟨6,17,5,1,1,88352⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,306,5167696,82000,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bZp:aj0 0 18 7 71234000000000000 1 2375316 3056352 132178 167294 ⟨10000,43819542308,16345,40732200000,2083171850,15328⟩:=
 buy bZC (bH1 0x220ee7ea03897945238f4b2774d5d819a00103faae8596b0800295138c16d0ffe7c08a2dab2b1b4f49560569b233ee36c9d5e06ae5066c88 (bG0 0x2319356c0000007cb70000)) Kq
theorem b0b:aj0 0 18 7 71234000000000000 1 2375316 3056352 132178 167294 ⟨10000,43819542308,16345,40732200000,2083171850,15328⟩:=
 bZp
private theorem bZU:bGP.af2.Valid 18 4 ⟨14,2048,2588,932,995,835,0,16345,2160460000⟩:=⟨(bYT.bH2 Dp),by decide,by decide,by decide⟩
private theorem b0m:(bGY 0 18 7 71234000000000000 2375316 3056352 4 ⟨14,2048,2588,932,995,835,0,16345,2160460000⟩):=b0l.step (m:=167294) Kq bZU b0b
private theorem bZJ:bGX 0 18 7 71234000000000000 2375316 3056352 4:=b0m.done Dp Kq
theorem bZ0:bGX 0 18 7 71234000000000000 (131962*18) 3056352 4:=bZJ
private theorem bZD:Info 0 18 7 71234000000000000 71234000000000000 71133856866 ⟨6,17,5,1,1,88352⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,306,5167696,82000,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bZq:aj0 0 18 7 71234000000000000 0 2375316 3056352 0 0 ⟨10000,45232216416,16344,41193180000,0,0⟩:=
 buy bZD (bH1 0x2c45316407e6b3a0989c918f254f7c000000000000000000016113efd897214c4c409f66a6508fd27a590f00d1138ddc59cece8934e875c3 (bG0 0x38b9f6e1f596a900000006ab80001)) Kq
theorem b0c:aj0 0 18 7 71234000000000000 0 2375316 3056352 0 0 ⟨10000,45232216416,16344,41193180000,0,0⟩:=
 bZq
private theorem bZV:bGP.af2.Valid 18 5 ⟨13,3118,3250,1390,852,0,0,16344,2160460000⟩:=⟨(bYU.bH2 Dp),by decide,by decide,by decide⟩
private theorem b0n:(bGY 0 18 7 71234000000000000 2375316 3056352 5 ⟨13,3118,3250,1390,852,0,0,16344,2160460000⟩):=bGZ bZV b0c
private theorem bZK:bGX 0 18 7 71234000000000000 2375316 3056352 5:=b0n.done Dp Kq
theorem bZ1:bGX 0 18 7 71234000000000000 (131962*18) 3056352 5:=bZK
private theorem bZE:Info 0 18 7 71234000000000000 71234000000000000 71133856866 ⟨6,17,5,1,1,88352⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,306,5167696,82000,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bZr:aj0 0 18 7 71234000000000000 0 2375316 2714028 0 0 ⟨10000,45465786720,16344,41654160000,0,0⟩:=
 buy bZE (bH1 0x2708ab16050f9fd10c67270157fe7400000000000000000000c50033182e0fd411406d4873454dfe99896300e7434dad599ea87939e7cc18 (bG0 0x3132faa1bfefa040000005e4a4001)) Kq
private theorem bZs:aj0 0 18 7 71234000000000000 0 2714029 2881440 0 0 ⟨10000,45465786720,16344,41654160000,0,0⟩:=
 buy bZE (bH1 0x26ed87ee0437effcc0c811cbeaef6600000000000000000000acbdf3d02cdb8f9840764dc818724407300e0109c3662bd99ea87939e7cc18 (bG0 0x1523c5e3f56361af691593379ebc0003013892c003)) Kq
private theorem bZt:aj0 0 18 7 71234000000000000 0 2881441 3056352 0 0 ⟨10000,45465786720,16344,41654160000,0,0⟩:=
 buy bZE (bH1 0x220ee7ea0202c6d53b006aacf939de0000000000000000000000a292a2c44c572d005982f1d540d016dbae018c33340649d5e06ae5066c88 bY6) Kq
theorem b0d:aj0 0 18 7 71234000000000000 0 2375316 3056352 0 0 ⟨10000,45465786720,16344,41654160000,0,0⟩:=
 (aj0.bHP bZr (aj0.bHP bZs bZt))
private theorem bZW:bGP.af2.Valid 18 6 ⟨12,1916,3044,833,0,957,503,16344,2160460000⟩:=⟨(bYV.bH2 Dp),by decide,by decide,by decide⟩
private theorem b0o:(bGY 0 18 7 71234000000000000 2375316 3056352 6 ⟨12,1916,3044,833,0,957,503,16344,2160460000⟩):=bGZ bZW b0d
private theorem bZL:bGX 0 18 7 71234000000000000 2375316 3056352 6:=b0o.done Dp Kq
theorem bZ2:bGX 0 18 7 71234000000000000 (131962*18) 3056352 6:=bZL
private theorem bZF:Info 0 18 7 71234000000000000 71234000000000000 71133856866 ⟨6,17,5,1,1,88352⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,306,5167696,82000,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bZu:aj0 0 18 7 71234000000000000 0 2375316 3056352 0 0 ⟨10000,48712269952,16928,42962681024,0,0⟩:=
 buy bZF (bH1 0x2c320f3c073b40ff9a165523ef33340000000000000000000126939b02b9f08975408afa356590b89db6a100d6f352af56f8548934e7cc18 (bG0 0x38a73ed9f3c02e00000006ab80001)) Kq
theorem b0e:aj0 0 18 7 71234000000000000 0 2375316 3056352 0 0 ⟨10000,48712269952,16928,42962681024,0,0⟩:=
 bZu
private theorem bZX:bGP.af2.Valid 18 7 ⟨11,1,0,1575,1842,1669,0,16928,2237509184⟩:=⟨bYW,by decide,by decide,by decide⟩
private theorem b0p:(bGY 0 18 7 71234000000000000 2375316 3056352 7 ⟨11,1,0,1575,1842,1669,0,16928,2237509184⟩):=bGZ bZX b0e
private theorem bZM:bGX 0 18 7 71234000000000000 2375316 3056352 7:=b0p.done Dp Kq
theorem bZ3:bGX 0 18 7 71234000000000000 (131962*18) 3056352 7:=bZM
private theorem bZx:Info 2 18 7 71234000000000000 71234000000000000 71133856866 ⟨7,34,9,2,2,88375⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,340,5741885,147600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bZb:aj0 2 18 7 71234000000000000 0 2375316 2546616 0 0 ⟨10000,37495599396,14937,37479461790,0,0⟩:=
 buy bZx (bH1 0x1d30855c0a470cc26772b4b8cee30400000000000000000002d578b1133da04d59413c55dd9f120891858200ff947e1dbcc8449a010afc80 (bG0 0x14f860185f201c896021af20281c203039603a994048116059c620716f209194e0be0120fc68a1555201d546a830f56728f7235427239412690097be294f4f5e000030210550014)) Kq
private theorem bZc:aj0 2 18 7 71234000000000000 0 2546617 2714028 0 0 ⟨10000,37495599396,14937,37479461790,0,0⟩:=
 buy bZx (bH1 0x1dfb38640b7ee0a4895c0f5b161408000000000000000000031473835c212f2f9a41588d9e939adda087c200ffe485c4bacc8a9f614afc80 (bG0 0xaec000edd7014e4481e84302eb1d04b8628821be20140eaa2862102413cb15250a5c0003011efd800a)) Kq
theorem bZ6:aj0 2 18 7 71234000000000000 0 2375316 2714028 0 0 ⟨10000,37495599396,14937,37479461790,0,0⟩:=
 (aj0.bHP bZb bZc)
private theorem bZP:bGP.af2.Valid 18 3 ⟨15,7511,2489,0,0,0,0,14937,1974342786⟩:=⟨bYX,by decide,by decide,by decide⟩
private theorem b0h:(bGY 2 18 7 71234000000000000 2375316 2714028 3 ⟨15,7511,2489,0,0,0,0,14937,1974342786⟩):=bGZ bZP bZ6
private theorem bZy:Info 2 18 7 71234000000000000 71234000000000000 71133856866 ⟨7,34,9,2,2,88375⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,340,5741885,147600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bZd:aj0 2 18 7 71234000000000000 1 2375316 2546616 132178 175499 ⟨10000,37794841848,14878,37953991905,1974342786,14937⟩:=
 buy bZy (bH1 0x1cfab1780a6e3430c4c306f6c9d2080d1762220208aa3edf828ee9d59217309de6816fcd56daa81dc630611932b4b3bec308a69b316afc80 (bG0 0x49fd00ac4b01942c03bc2408ea40157f80346c6081630143cd833662084c4815d43ded2a52766cf2592705522a0bddba99f12c3773fa1009119696131b3c0002e210758014)) Kq
private theorem bZe:aj0 2 18 7 71234000000000000 1 2546617 2714028 132178 175499 ⟨10000,37794841848,14878,37953991905,1974342786,14937⟩:=
 buy bZy (bH1 0x1e28d72a0b68726028ac0141689e220869d7e663a43253dd030b1c204ffefc8f05817626a647c3df431f37110f449ffc3dc844a09c4afc80 (bG0 0x179700334d006fb400f3f00216480493e00a1440163fc0313e006d6600f3e202216804c8f00aca90186e003797007f1c81240002a2cc0620840e520021b2404fd0a0be3481c879044e8b19d4f0befb483f655887c38120d20261ac44fb540a54501536521002f5a4956c86d80002e209dc8024)) Kq
theorem bZ7:aj0 2 18 7 71234000000000000 1 2375316 2714028 132178 175499 ⟨10000,37794841848,14878,37953991905,1974342786,14937⟩:=
 (aj0.bHP bZd bZe)
private theorem bZQ:bGP.af2.Valid 18 3 ⟨15,6952,3048,0,0,0,0,14878,2005978127⟩:=⟨bYY,by decide,by decide,by decide⟩
private theorem b0i:(bGY 2 18 7 71234000000000000 2375316 2714028 3 ⟨15,6952,3048,0,0,0,0,14878,2005978127⟩):=b0h.step (m:=175499) Kq bZQ bZ7
private theorem bZz:Info 2 18 7 71234000000000000 71234000000000000 71133856866 ⟨7,34,9,2,2,88375⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,340,5741885,147600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bZf:aj0 2 18 7 71234000000000000 1 2375316 2546616 132178 173545 ⟨10000,41158719096,15486,40271220000,2005978127,14878⟩:=
 buy bZz (bH1 0x1267a03402b83c1a00d6e9287372ae0a212e491a146bf460800003dd828e0e05e70074295100dc9bffd0a829c4b3ad3b305cc26a9e67110d (bG0 0x169782ac0000007c634000)) Kq
private theorem bZg:aj0 2 18 7 71234000000000000 1 2546617 2714028 132178 173545 ⟨10000,41158719096,15486,40271220000,2005978127,14878⟩:=
 buy bZz (bH1 0x1264ee1c023b4b83a8c62e42ee7c0e079abf7ebfda203799000000000000000000006c074b99a57d23ce2421b2338983305cc26a9e66d408 (bG0 0x165b5c6b1381e072e783109db25400030131c14003)) Kq
theorem bZ8:aj0 2 18 7 71234000000000000 1 2375316 2714028 132178 173545 ⟨10000,41158719096,15486,40271220000,2005978127,14878⟩:=
 (aj0.bHP bZf bZg)
private theorem bZR:bGP.af2.Valid 18 3 ⟨15,4514,5486,0,0,0,0,15486,2160460000⟩:=⟨(bYZ.bH2 Dp),by decide,by decide,by decide⟩
private theorem b0j:(bGY 2 18 7 71234000000000000 2375316 2714028 3 ⟨15,4514,5486,0,0,0,0,15486,2160460000⟩):=b0i.step (m:=173545) Kq bZR bZ8
private theorem bZH:bGX 2 18 7 71234000000000000 2375316 2714028 3:=b0j.done Dp Kq
private theorem bZA:Info 2 18 7 71234000000000000 71234000000000000 71133856866 ⟨7,34,9,2,2,88375⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,340,5741885,147600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem bZh:aj0 2 18 7 71234000000000000 0 2714029 2797734 0 0 ⟨10000,41158719096,15486,40271220000,0,0⟩:=
 buy bZA (bH1 0x121e7316021b0bce7ecda215c0c2780000000000000000000000c3f3fa9af40a134059dffbe4bfe53adb34019cc347942e0e2e695806bc22 (bG0 0x15b7c5aa5f5b907318201029264800030131290003)) Kq
private theorem bZi:aj0 2 18 7 71234000000000000 0 2797735 2881440 0 0 ⟨10000,41158719096,15486,40271220000,0,0⟩:=
 buy bZA (bH1 0x12adca92027effc25ce9bc5e21360c00000000000000000000000000000000000000624df4d78d6ea97415019cc34da2ae0e2e6ce5a6bc22 (bG0 0x110f2e6312bf068000002154b28001)) Kq
private theorem bZj:aj0 2 18 7 71234000000000000 0 2881441 3056352 0 0 ⟨10000,41158719096,15486,40271220000,0,0⟩:=
 buy bZA (bH1 0x1299705a01f9b226d6fdd9713db6b20000000000000000000000000000000000000056799a170a5ec6de370186e31886298c0e6d05662995 (bG0 0xd03ce21a080584da8eb77a27c4a26c338d2501a306d8579cecc9018bde08e6cc3f40002e21532800a)) Kq
theorem bZ9:aj0 2 18 7 71234000000000000 0 2714029 3056352 0 0 ⟨10000,41158719096,15486,40271220000,0,0⟩:=
 (aj0.bHP bZh (aj0.bHP bZi bZj))
private theorem bZS:bGP.af2.Valid 18 3 ⟨15,4514,5486,0,0,0,0,15486,2160460000⟩:=⟨(bYZ.bH2 Dp),by decide,by decide,by decide⟩
private theorem b0k:(bGY 2 18 7 71234000000000000 2714029 3056352 3 ⟨15,4514,5486,0,0,0,0,15486,2160460000⟩):=bGZ bZS bZ9
private theorem bZI:bGX 2 18 7 71234000000000000 2714029 3056352 3:=b0k.done Dp Kq
theorem bZZ:bGX 2 18 7 71234000000000000 (131962*18) 3056352 3:=(bGX.join bZH bZI)
end aaa.adI.bGP
end
section
namespace aaa.adI.bGP
open aap bF8 bF1
theorem bY1:bGQ.Net 132178 14 1992 1714 1531 1213 673 0 16344 2160360000:=bGQ.bGW 0xb40a7e2f0310066f904403f31b01500268d00c00998c8020c081400c0090b5c0334089c1040b618544730c9350c40730f742310b9e70280172e24074c2643004001e7c0000004e2014007883800001fec00c00454b40000140b00c0036414128019d4008001e7402dbc1138004000a05800001305 (by decide+kernel)
theorem bY2:bGQ.Net 132178 14 1201 1306 2056 0 1127 0 14489 2160367575:=bGQ.bGW 0x6806597f8000038990600571cb800003899058049a9a80000389905003d83200000389904803268a00000389904002830840000389903801f2734000038990300176b6c00003899028010cd840000389900c00474e000001388018006b8a00000389900c00285681b74254d0040009c4000001388 (by decide+kernel)
theorem bY3:bGQ.Net 132178 15 7511 1440 0 0 0 1049 14937 1974342786:=bGQ.bGW 0x40039b10000001f41541228fe84564aed326420622008ac93aaf10c0cbfd0835009b4b19c113d4684939139f0040028e0800bc02d004c02ba3f40a1c3c2a0d406682f807a8cdb1004001dbf00000041900400199fc000004e200c003d00c00001388004000eb68000009b9004000ea60000009c40040009c4000001388 (by decide+kernel)
end aaa.adI.bGP
end
section
namespace aaa.adI.bGP
open aap bF8 bF1
theorem bY4:bGQ.Net 132178 15 7143 1825 0 0 0 1032 14921 1994952401:=bGQ.bGW 0x2442280d086f910bdd154125cca84300af2826420c20c886013b4810c0ce9a9832e09ba019c117e578458114381d010fc9d8391d6faf1040972f882540ce280d40677a140500ce28004001e744000004080040019fbc000004e200c003e14c0000138800c002e09807701be7014004b55816502ca50040009c4000001388 (by decide+kernel)
theorem bY5:bGQ.Net 132178 14 3982 1114 712 1050 810 0 14736 2042739657:=bGQ.bGW 0x2401fbc60000013880040033a0000000266004003132000cc02820740525b280c884f2001400c7f9801380fd2004002798000a0032a02c016ded401f42aad004001b888000004cc004001b0f0000004e200c00408280000138801c0076c2039a8398c01400503104a2022ee0040009c4000001388 (by decide+kernel)
end aaa.adI.bGP
end
section
open aaa.aap.bF8 (bG0 bH1)
private def b1a:=bG0 0x4db4006c54009d6c2cf0fc73dff848f23482bf6502336e248c6606a63d58c500c3000030114c8c00a
namespace aaa.adI.bGP
open aap bF8 bF1
private theorem b1p:Info 3 18 7 71234000000000000 71202012301446800 71101869168 ⟨7,32,4,1,2,88627⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,718,12159285,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem b1b:aj0 3 18 7 71234000000000000 0 2375316 2546616 0 0 ⟨10000,37495599396,14937,37479461790,0,0⟩:=
 buy b1p (bH1 0x24ab351a0315fc165b984ac41e544800000000000000000000d2f5b27c0a2826c5404a93172ce016437b3a008b031cf5bcb9e06d7e27cc18 (bG0 0x3e8002040010c000880004780024c0012f0009d0005100029c0015c000b30005d0003060018e000d00006b00037c001ce000f10007d40040c0021e00119000928004c40027e0014c800ad8005a8002f40018c000cf0006c800391001dc000fa800834004520024500133000a1a00552002cf0017c000c90006a800386001e0000ff200878004830026880149400b02005e60032bc01b3800ea8007e7004460025040141600aee805f400340c01c8000fa80089f004c4002a450177e00d1c0075800421a025550153280c17a06eda03fe902510015a180cb5c0785f047cbc2b1e41a1dc31f9c5f1dd07ba084320e24399936238a4a585696c2d135173620001a7ad0a81b4580002a1028e0062)) Kq
private theorem b1c:aj0 3 18 7 71234000000000000 0 2546617 2714028 0 0 ⟨10000,37495599396,14937,37479461790,0,0⟩:=
 buy b1p (bH1 0x25ef1e2a038b49d4f1fbf0cb1a40c000000000000000000000e8b53edcf37a131e804fff1d8fc98b78ba7c0086a31eec3aad827150a7cc18 (bG0 0x673c0078b4008e2800a90c00cb3c00f7280130b4017d9401e65802793c034d1c048a080679d409ab640f4e901a2ae43193a46bcb22d504fe02bc8488ae643340003010c048014)) Kq
private theorem b1d:aj0 3 18 7 71234000000000000 0 2714029 3056352 0 0 ⟨10000,37495599396,14937,37479461790,0,0⟩:=
 buy b1p (bH1 0x2852e97204456a790e8fe0fa96bf2a0000000000000000000118f9fc95a11a837ec055164f4c9f80d22bf10070931b01bcb9e076ccc7cc18 (bG0 0x282e005dd600dce0020d0004ec700bf5801d7280499a80bb3201e600050ca40dd240272fd073fec16aa704bfb7916952475051436f6c04401f48c6af7bc0002e10c998014)) Kq
theorem b1x:aj0 3 18 7 71234000000000000 0 2375316 3056352 0 0 ⟨10000,37495599396,14937,37479461790,0,0⟩:=
 (aj0.bHP b1b (aj0.bHP b1c b1d))
private theorem b1t:bGP.af2.Valid 18 3 ⟨15,7511,1440,0,0,0,1049,14937,1974342786⟩:=⟨bY3,by decide,by decide,by decide⟩
private theorem b1A:(bGY 3 18 7 71234000000000000 2375316 3056352 3 ⟨15,7511,1440,0,0,0,1049,14937,1974342786⟩):=bGZ b1t b1x
private theorem b1q:Info 3 18 7 71234000000000000 71202012301446800 71101869168 ⟨7,32,4,1,2,88627⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,718,12159285,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem b1e:aj0 3 18 7 71234000000000000 1 2375316 2546616 132178 175499 ⟨10000,37746939108,14921,37788606015,1974342786,14937⟩:=
 buy b1q (bH1 0x247ee96e0321974ff331effe322c8c028bfb69e09c65214f80c01df511ed5c8ef38053e05a202a0666637e18a9a33a88c4455e6d7e27cc18 (bG0 0x1a0400718001eec0087c00252c00a41002d4800c8f0037d800f9b0045f8013bb0059540196a00747402186009b9402d7400d65403fbd01326805d2901cb0008f8902da440ecda04e9f41acee09712437460e164459f6355d3749c951186443200ca5de0b3dff040002c106b90024)) Kq
private theorem b1f:aj0 3 18 7 71234000000000000 1 2546617 2714028 132178 175499 ⟨10000,37746939108,14921,37788606015,1974342786,14937⟩:=
 buy b1q (bH1 0x25e44a5c0379ab62a27ba93abe70b4019aeb2b1395ea0e3e00e03af16d2dbcd683805535c8b74d2ba4329c1093232e063eec2c7150a7cc18 (bG0 0x76900101e002334004d2800a9300174e00337c00720800fdf002366004f7c00b2d0019530039960083dc012f7802bfd0066c200f1f4023f380565500d1ae0204040508780cc7a021186057a7c0ee66829d03079cea172e949d672cd00b93ca84e910fbe00df1750af851200002e106f50024)) Kq
private theorem b1g:aj0 3 18 7 71234000000000000 1 2714029 3056352 132178 175499 ⟨10000,37746939108,14921,37788606015,1974342786,14937⟩:=
 buy b1q (bH1 0x2856baf0043053a26e8f5325d8699c00000000000000000001196538f60bf15250c054f8f1013bf085ea790070031ab33cb9e076ccc7cc18 (bG0 0x2ff400d0f0038fc00f9800445c012d500530c0170100664001c85007fc4023f300a28c02e2600d30403ca10118a4051c0018054071db0221340a4eb0328080faff04f2e4196f50857242ccf80f799458417209decc892950059a0a5e9d006ae019bce10beec6e00002c1074b4024)) Kq
theorem b1y:aj0 3 18 7 71234000000000000 1 2375316 3056352 132178 175499 ⟨10000,37746939108,14921,37788606015,1974342786,14937⟩:=
 (aj0.bHP b1e (aj0.bHP b1f b1g))
private theorem b1u:bGP.af2.Valid 18 3 ⟨15,7143,1825,0,0,0,1032,14921,1994952401⟩:=⟨bY4,by decide,by decide,by decide⟩
private theorem b1B:(bGY 3 18 7 71234000000000000 2375316 3056352 3 ⟨15,7143,1825,0,0,0,1032,14921,1994952401⟩):=b1A.step (m:=175499) Kq b1u b1y
private theorem b1r:Info 3 18 7 71234000000000000 71202012301446800 71101869168 ⟨7,32,4,1,2,88627⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,718,12159285,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem b1h:aj0 3 18 7 71234000000000000 1 2375316 2546616 132178 174164 ⟨10000,41157932664,15486,40271220000,1994952401,14921⟩:=
 buy b1r (bH1 0x1f8eb2fe01d23704e208e4d590195c05c95a5423b1c7ed4e000273d5effccf47e2c051f3c0ce0b79e37f50219db35f7b45507e61cf06a400 (bG0 0x9c00158002b0005a000bc00178003100066000cc001c8003900072000f4001f80041000860011c00248004d0009a0014c002a80059000ba0017c003380067000de001cc003c8007d001060023000488009700142002a40057800bb037d2bdb5c0dae81cbb03c6e07f3410bc8234904a7209d2c14c182beb05cf60c5041a2083777075ee0faec216a847410982e145442b8385d430c81a1add439c507c8510c9e244244e6e8a9dd1706231ff46cb68eca7203c646544999194f992ddca644ecdb659dfb9418328efa53781aa5295bbb6c61c5aa01b8f6b792bb001061949c5e9b905cf2784e00141080a957f4400026102480062)) Kq
private theorem b1i:aj0 3 18 7 71234000000000000 1 2546617 2630322 132178 174164 ⟨10000,41157932664,15486,40271220000,1994952401,14921⟩:=
 buy b1r (bH1 0x1f939cac01da09931edaf4aa08db2c042b0fe05747732ea080005b7eda7584b456c04dce3df6e40a03fd931992234623c5507e61cf06828b (bG0 0x4430009f80017a40038900088f0014fa0034302e0d18b0a3e065ec61081fc2baf30766231493c03ad6ecacb0ea0414460116b114f4a01f954d8adf48900002e10a5f8014)) Kq
private theorem b1j:aj0 3 18 7 71234000000000000 1 2630323 2714028 132178 174164 ⟨10000,41157932664,15486,40271220000,1994952401,14921⟩:=
 buy b1r (bH1 0x1fff3ada01e6b46fbddfb8892eb9a80442f0f6ffe5185456000000000000000000004f8752da3a67c367b719922343f2c5507e631e266c88 (bG0 0x443000a060017bc0038d00089900150e00346c1a2950d7d83065d5a10804c2bb1a8767aa149eb63b0a6cada33a0865a613daf15d7f60203f580aef04980002e10a830014)) Kq
private theorem b1k:aj0 3 18 7 71234000000000000 1 2714029 2797734 132178 174164 ⟨10000,41157932664,15486,40271220000,1994952401,14921⟩:=
 buy b1r (bH1 0x227dc288028cddc1f761b2d86b6c1c038d306b3ff0a76a2900000ce7c5385d196c80615a53aebc9967a8ab119db3586f4637e26ae506a400 b1a) Kq
private theorem b1l:aj0 3 18 7 71234000000000000 1 2797735 2881440 132178 174164 ⟨10000,41157932664,15486,40271220000,1994952401,14921⟩:=
 buy b1r (bH1 0x227dc288028cddc1f761b2d86b6c1c03941101530b91841c000000000000000000006310ebc8edece62ee8119db35e814637e26ae506a400 b1a) Kq
private theorem b1n:aj0 3 18 7 71234000000000000 1 2881441 2968896 132178 174164 ⟨10000,41157932664,15486,40271220000,1994952401,14921⟩:=
 buy b1r (bH1 0x38c0190a1134a5fbedfce4bf2564900c4cb2281ca187ce378001a70cfc31d47f65829d4e4caf9b4a7de0d80a88b5490eda76f8b09f0a8628 (bG0 0x1ea400258c002e94003ad8004bbc0063b40b221c7846802391ec3352a44d5d647ac934ce47a16c23b683fbd605fd12e9122886c00030116e50010)) Kq
private theorem b1o:aj0 3 18 7 71234000000000000 1 2968897 3056352 132178 174164 ⟨10000,41157932664,15486,40271220000,1994952401,14921⟩:=
 buy b1r (bH1 0x3db419b217f931e17ba9774057bdcc10eae480fd02bbfaac0000000000000000000399a5c2984f7acdbcde0abf25b955732698bf68cb4777 (bG0 0x2db40037ec00456c0057a80070bc009484056ecc9fadc82c4ccc3f85cc5ee05c9474a4f3d3a19f37c6b99f5606152af13efc43000030118cfc010)) Kq
private theorem b1m:aj0 3 18 7 71234000000000000 1 2881441 3056352 132178 174164 ⟨10000,41157932664,15486,40271220000,1994952401,14921⟩:=
 (aj0.bHP b1n b1o)
theorem b1z:aj0 3 18 7 71234000000000000 1 2375316 3056352 132178 174164 ⟨10000,41157932664,15486,40271220000,1994952401,14921⟩:=
 (aj0.bHP b1h (aj0.bHP b1i (aj0.bHP b1j (aj0.bHP b1k (aj0.bHP b1l b1m)))))
private theorem b1v:bGP.af2.Valid 18 3 ⟨15,3993,4963,522,0,0,0,15486,2160460000⟩:=⟨(bYR.bH2 (by decide)),by decide,by decide,by decide⟩
private theorem b1C:(bGY 3 18 7 71234000000000000 2375316 3056352 3 ⟨15,3993,4963,522,0,0,0,15486,2160460000⟩):=b1B.step (m:=174164) Kq b1v b1z
private theorem b1s:bGX 3 18 7 71234000000000000 2375316 3056352 3:=b1C.done (by decide) Kq
theorem b1w:bGX 3 18 7 71234000000000000 (131962*18) 3056352 3:=b1s
end aaa.adI.bGP
end
section
open aaa.aap.bF8 (bG0 bH1)
namespace aaa.adI.bGP
open aap bF8 bF1
private theorem b0A:Info 2 18 7 71234000000000000 71234000000000000 71133856866 ⟨7,34,9,2,2,88375⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,340,5741885,147600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem b0q:aj0 2 18 7 71234000000000000 0 2375316 2714028 0 0 ⟨10000,38642655624,14722,39135541076,0,0⟩:=
 buy b0A (bH1 0x1ced96580a00d638a1bfb3398f0fd800000000000000000003140eb72e277888f6c1352389352aa2b36bb000e0c476b5b291689a2deafc80 (bG0 0x12994015a1a01957801df10023b2e02af940345240407be050890066208083af20ace080e780613c4d01b8de02704fa5f914ca2caa43e2ef6100a932d9320b8ac000302105a0014)) Kq
theorem b0V:aj0 2 18 7 71234000000000000 0 2375316 2714028 0 0 ⟨10000,38642655624,14722,39135541076,0,0⟩:=
 b0q
private theorem b0L:bGP.af2.Valid 18 4 ⟨14,3858,1202,757,972,818,0,14722,2046412934⟩:=⟨bY0,by decide,by decide,by decide⟩
private theorem b04:(bGY 2 18 7 71234000000000000 2375316 2714028 4 ⟨14,3858,1202,757,972,818,0,14722,2046412934⟩):=bGZ b0L b0V
private theorem b0B:Info 2 18 7 71234000000000000 71234000000000000 71133856866 ⟨7,34,9,2,2,88375⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,340,5741885,147600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem b0r:aj0 2 18 7 71234000000000000 1 2375316 2714028 132178 171237 ⟨10000,43816638816,16344,40732200000,2046412934,14722⟩:=
 buy b0B (bH1 0x11fe088202668460a01aad7bba62660e93073f71ae0db46580000000000000000000712bef5869761c973641b6b3b84c34dae26723c6bcf1 (bG0 0x1679883400000078544000)) Kq
theorem b0W:aj0 2 18 7 71234000000000000 1 2375316 2714028 132178 171237 ⟨10000,43816638816,16344,40732200000,2046412934,14722⟩:=
 b0r
private theorem b0M:bGP.af2.Valid 18 4 ⟨14,1992,1714,1531,1213,673,0,16344,2160460000⟩:=⟨(bY1.bH2 Dp),by decide,by decide,by decide⟩
private theorem b05:(bGY 2 18 7 71234000000000000 2375316 2714028 4 ⟨14,1992,1714,1531,1213,673,0,16344,2160460000⟩):=b04.step (m:=171237) Kq b0M b0W
private theorem b0G:bGX 2 18 7 71234000000000000 2375316 2714028 4:=b05.done Dp Kq
private theorem b0C:Info 2 18 7 71234000000000000 71234000000000000 71133856866 ⟨7,34,9,2,2,88375⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,340,5741885,147600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem b0s:aj0 2 18 7 71234000000000000 0 2714029 2797734 0 0 ⟨10000,38836984356,14489,40732200000,0,0⟩:=
 buy b0C (bH1 0x11870e6401d7ba8f868a47039709a0000000000000000000000028bfdc6d5195b6404eb6f1675b6958cacf0190332c252c8d7865e826828b (bG0 0x15022368fd97e06f584d0fa1e0b00003012f8e4003)) Kq
private theorem b0t:aj0 2 18 7 71234000000000000 0 2797735 2881440 0 0 ⟨10000,38836984356,14489,40732200000,0,0⟩:=
 buy b0C (bH1 0x1210db34022f2e7e82838b4320c7460000000000000000000000000000000000000055f68bacc9326a35cc0190333204ac8d78695826828b (bG0 0x110657621222370400002151ef0001)) Kq
private theorem b0u:aj0 2 18 7 71234000000000000 0 2881441 3056352 0 0 ⟨10000,38836984356,14489,40732200000,0,0⟩:=
 buy b0C (bH1 0x125435f601fcf009af5395bfe9380c0000000000000000000001a127fd40c4d970c05b68c32b98a82e95c6018d533cba2c8d786ad6e6828b (bG0 0xdc1b02358cc5c1f50f35fb2897dc6cc5512133eaed3fa738ff21016fe968ede63580002e214c6000a)) Kq
theorem b0X:aj0 2 18 7 71234000000000000 0 2714029 3056352 0 0 ⟨10000,38836984356,14489,40732200000,0,0⟩:=
 (aj0.bHP b0s (aj0.bHP b0t b0u))
private theorem b0N:bGP.af2.Valid 18 4 ⟨14,1201,1306,2056,0,1127,0,14489,2160460000⟩:=⟨(bY2.bH2 Dp),by decide,by decide,by decide⟩
private theorem b06:(bGY 2 18 7 71234000000000000 2714029 3056352 4 ⟨14,1201,1306,2056,0,1127,0,14489,2160460000⟩):=bGZ b0N b0X
private theorem b0H:bGX 2 18 7 71234000000000000 2714029 3056352 4:=b06.done Dp Kq
theorem b0R:bGX 2 18 7 71234000000000000 (131962*18) 3056352 4:=(bGX.join b0G b0H)
private theorem b0D:Info 2 18 7 71234000000000000 71234000000000000 71133856866 ⟨7,34,9,2,2,88375⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,340,5741885,147600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem b0v:aj0 2 18 7 71234000000000000 0 2375316 3056352 0 0 ⟨10000,45232216416,16344,41193180000,0,0⟩:=
 buy b0D (bH1 0x1922b46e0508d9e6b9b3f59f274ece00000000000000000000cf165ec4a8396d6b00702ed65a9d918feca500d8a3539a4e74e67939e7cc18 (bG0 0x2157c75f9b90b5ac0000215e494001)) Kq
theorem b0Y:aj0 2 18 7 71234000000000000 0 2375316 3056352 0 0 ⟨10000,45232216416,16344,41193180000,0,0⟩:=
 b0v
private theorem b0O:bGP.af2.Valid 18 5 ⟨13,3118,3250,1390,852,0,0,16344,2160460000⟩:=⟨(bYU.bH2 Dp),by decide,by decide,by decide⟩
private theorem b07:(bGY 2 18 7 71234000000000000 2375316 3056352 5 ⟨13,3118,3250,1390,852,0,0,16344,2160460000⟩):=bGZ b0O b0Y
private theorem b0I:bGX 2 18 7 71234000000000000 2375316 3056352 5:=b07.done Dp Kq
theorem b0S:bGX 2 18 7 71234000000000000 (131962*18) 3056352 5:=b0I
private theorem b0E:Info 2 18 7 71234000000000000 71234000000000000 71133856866 ⟨7,34,9,2,2,88375⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,340,5741885,147600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem b0w:aj0 2 18 7 71234000000000000 0 2375316 2714028 0 0 ⟨10000,45465786720,16344,41654160000,0,0⟩:=
 buy b0E (bH1 0x16607bf8045fa2a995e0d50e06eb1000000000000000000000a9436180fedeae9dc069754763edf5d0060b00f343537bbcb9e0754547cc18 (bG0 0x1b09b71000000088d0c000)) Kq
private theorem b0x:aj0 2 18 7 71234000000000000 0 2714029 2881440 0 0 ⟨10000,45465786720,16344,41654160000,0,0⟩:=
 buy b0E (bH1 0x17339f800456da92a3cb4dc964d43400000000000000000000dc9383cbefc90bf2807b8160dc7c0b339ccd00f2e35a6e2f00a27f3d07cc18 (bG0 0xd017d2acea42109dfd28922358f40003423b608003)) Kq
private theorem b0y:aj0 2 18 7 71234000000000000 0 2881441 3056352 0 0 ⟨10000,45465786720,16344,41654160000,0,0⟩:=
 buy b0E (bH1 0x130ed74e022cbf7fe82da60e25f0f80000000000000000000000a292a2c44c572d005982f1d540d016dbae018c33340640a3726ae5066c88 (bG0 0x233d5cb0dd337f2951cdcd5acbcdcc90d8fc77eba29dcb233e012f05691d554d00002c114c8c00a)) Kq
theorem b0Z:aj0 2 18 7 71234000000000000 0 2375316 3056352 0 0 ⟨10000,45465786720,16344,41654160000,0,0⟩:=
 (aj0.bHP b0w (aj0.bHP b0x b0y))
private theorem b0P:bGP.af2.Valid 18 6 ⟨12,1916,3044,833,0,957,503,16344,2160460000⟩:=⟨(bYV.bH2 Dp),by decide,by decide,by decide⟩
private theorem b08:(bGY 2 18 7 71234000000000000 2375316 3056352 6 ⟨12,1916,3044,833,0,957,503,16344,2160460000⟩):=bGZ b0P b0Z
private theorem b0J:bGX 2 18 7 71234000000000000 2375316 3056352 6:=b08.done Dp Kq
theorem b0T:bGX 2 18 7 71234000000000000 (131962*18) 3056352 6:=b0J
private theorem b0F:Info 2 18 7 71234000000000000 71234000000000000 71133856866 ⟨7,34,9,2,2,88375⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,340,5741885,147600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem b0z:aj0 2 18 7 71234000000000000 0 2375316 3056352 0 0 ⟨10000,48712269952,16928,42962681024,0,0⟩:=
 buy b0F (bH1 0x1c5209be068862f3770db66439fdc40000000000000000000126939b02b9f08975408afa356590b89db6a100d6f352af4e74e68934e7cc18 (bG0 0x9ec420d33b01200721937de245fbc36042a520d2a7d1530b771de9028fdd0190ec4180003021aad800a)) Kq
theorem b01:aj0 2 18 7 71234000000000000 0 2375316 3056352 0 0 ⟨10000,48712269952,16928,42962681024,0,0⟩:=
 b0z
private theorem b0Q:bGP.af2.Valid 18 7 ⟨11,1,0,1575,1842,1669,0,16928,2237509184⟩:=⟨bYW,by decide,by decide,by decide⟩
private theorem b09:(bGY 2 18 7 71234000000000000 2375316 3056352 7 ⟨11,1,0,1575,1842,1669,0,16928,2237509184⟩):=bGZ b0Q b01
private theorem b0K:bGX 2 18 7 71234000000000000 2375316 3056352 7:=b09.done Dp Kq
theorem b0U:bGX 2 18 7 71234000000000000 (131962*18) 3056352 7:=b0K
end aaa.adI.bGP
end
section
open aaa.aap.bF8 (bG0 bH1)
namespace aaa.adI.bGP
open aap bF8 bF1
private theorem b1S:Info 3 18 7 71234000000000000 71202012301446800 71101869168 ⟨7,32,4,1,2,88627⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,718,12159285,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem b1E:aj0 3 18 7 71234000000000000 0 2375316 2714028 0 0 ⟨10000,38632972864,14736,39084115198,0,0⟩:=
 buy b1S (bH1 0x33d70fb60cba8f0107db49aaeb7d540000000000000000000361bf2e1606d1877c41223fd8fb4aa516a35a00b2a46064d330ec9a2deafc80 (bG0 0xa13c00bc5400ddd40107b8013cfc01816401daec02526802f54c03d924052184070bf40a08880ef21417928c280ce44b1808a01996f60c6e0479d9c8f2497f4000301105a0014)) Kq
theorem b2q:aj0 3 18 7 71234000000000000 0 2375316 2714028 0 0 ⟨10000,38632972864,14736,39084115198,0,0⟩:=
 b1E
private theorem b2g:bGP.af2.Valid 18 4 ⟨14,3982,1114,712,1050,810,0,14736,2042739657⟩:=⟨bY5,by decide,by decide,by decide⟩
private theorem b2w:(bGY 3 18 7 71234000000000000 2375316 2714028 4 ⟨14,3982,1114,712,1050,810,0,14736,2042739657⟩):=bGZ b2g b2q
private theorem b1T:Info 3 18 7 71234000000000000 71202012301446800 71101869168 ⟨7,32,4,1,2,88627⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,718,12159285,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem b1F:aj0 3 18 7 71234000000000000 1 2375316 2714028 132178 171449 ⟨10000,43816638816,16344,40732200000,2042739657,14736⟩:=
 buy b1T (bH1 0x214c554003b701a8559aec63263ba80ec5987a1db9d1a6a28000b775b4620a4b1c4073a3dff05988abd1d041b6b3c1354bb2826723c6d408 (bG0 0x2257f7d800000078544000)) Kq
theorem b2r:aj0 3 18 7 71234000000000000 1 2375316 2714028 132178 171449 ⟨10000,43816638816,16344,40732200000,2042739657,14736⟩:=
 b1F
private theorem b2h:bGP.af2.Valid 18 4 ⟨14,1992,1714,1531,1213,673,0,16344,2160460000⟩:=⟨(bY1.bH2 Dp),by decide,by decide,by decide⟩
private theorem b2x:(bGY 3 18 7 71234000000000000 2375316 2714028 4 ⟨14,1992,1714,1531,1213,673,0,16344,2160460000⟩):=b2w.step (m:=171449) Kq b2h b2r
private theorem b1Y:bGX 3 18 7 71234000000000000 2375316 2714028 4:=b2x.done Dp Kq
private theorem b1U:Info 3 18 7 71234000000000000 71202012301446800 71101869168 ⟨7,32,4,1,2,88627⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,718,12159285,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem b1G:aj0 3 18 7 71234000000000000 0 2714029 2797734 0 0 ⟨10000,38836984356,14489,40732200000,0,0⟩:=
 buy b1U (bH1 0x20e8cae2020d4bd9948a184c95ca8a000000000000000000000028bfdc6d5195b6404eb6f1675b6958cacf0190332c2546298c65e826828b (bG0 0x155000b900065400376001ea0010e8009580052e002e9001a0000ea400844004b5002b28018c8718f268f88089ad84fc9c2e8c01b5c51033e09adac5d4ae38b9622d4e9596e0d82be885335671236e5862a86158e19d08c6f8fe2a00b3ca30aeb8b280002a10641c024)) Kq
private theorem b1H:aj0 3 18 7 71234000000000000 0 2797735 2881440 0 0 ⟨10000,38836984356,14489,40732200000,0,0⟩:=
 buy b1U (bH1 0x20e8cae20245d34f012c480982487000000000000000000000000000000000000000502c65f8e3bbbbe6700190333204c6298c65e826828b (bG0 0x1fd20e045e690234e0f574b83240bc663b0d5b07200002e01db90006)) Kq
private theorem b1J:aj0 3 18 7 71234000000000000 0 2881441 2968896 0 0 ⟨10000,38836984356,14489,40732200000,0,0⟩:=
 buy b1U (bH1 0x4d1ca6f03afd91304819f28f92c81c0000000000000000000004b2c25d4a111a0348b95d609d56764065c30375f72017f868ecf01a6e6846 (bG0 0x27b0003094003c50004c2c00620800812c16cf48987d982f7e244492f0677c44a48569152de5eb74fb6af73c0834f979715ec2c0003011f1fc010)) Kq
private theorem b1K:aj0 3 18 7 71234000000000000 0 2968897 3056352 0 0 ⟨10000,38836984356,14489,40732200000,0,0⟩:=
 buy b1U (bH1 0x3ba7fd1415b0b32eb0f4ddfabea9cc0000000000000000000000000000000000000337cbd06ff81ef9221602b4d59cfe75b5a2b8e3cb4406 (bG0 0x3008003acc0048f8005c2800768c009c301eb8ac89ed202d0c38406e745fde3095282cf2c9a197c4b2a0598c05bae7493c912cc00030117f78010)) Kq
private theorem b1I:aj0 3 18 7 71234000000000000 0 2881441 3056352 0 0 ⟨10000,38836984356,14489,40732200000,0,0⟩:=
 (aj0.bHP b1J b1K)
theorem b2s:aj0 3 18 7 71234000000000000 0 2714029 3056352 0 0 ⟨10000,38836984356,14489,40732200000,0,0⟩:=
 (aj0.bHP b1G (aj0.bHP b1H b1I))
private theorem b2i:bGP.af2.Valid 18 4 ⟨14,1201,1306,2056,0,1127,0,14489,2160460000⟩:=⟨(bY2.bH2 Dp),by decide,by decide,by decide⟩
private theorem b2y:(bGY 3 18 7 71234000000000000 2714029 3056352 4 ⟨14,1201,1306,2056,0,1127,0,14489,2160460000⟩):=bGZ b2i b2s
private theorem b1Z:bGX 3 18 7 71234000000000000 2714029 3056352 4:=b2y.done Dp Kq
theorem b2m:bGX 3 18 7 71234000000000000 (131962*18) 3056352 4:=(bGX.join b1Y b1Z)
private theorem b1V:Info 3 18 7 71234000000000000 71202012301446800 71101869168 ⟨7,32,4,1,2,88627⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,718,12159285,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem b1L:aj0 3 18 7 71234000000000000 0 2375316 3056352 0 0 ⟨10000,45232216416,16344,41193180000,0,0⟩:=
 buy b1V (bH1 0x2828d604051b3c03d0ed778aa36f4c00000000000000000000cf165ec4a8396d6b00702ed65a9d918feca500d8a3539a4e74e67939e7cc18 (bG0 0x2fa4fe160b61e03f25939b35740002a138924003)) Kq
theorem b2t:aj0 3 18 7 71234000000000000 0 2375316 3056352 0 0 ⟨10000,45232216416,16344,41193180000,0,0⟩:=
 b1L
private theorem b2j:bGP.af2.Valid 18 5 ⟨13,3118,3250,1390,852,0,0,16344,2160460000⟩:=⟨(bYU.bH2 Dp),by decide,by decide,by decide⟩
private theorem b2z:(bGY 3 18 7 71234000000000000 2375316 3056352 5 ⟨13,3118,3250,1390,852,0,0,16344,2160460000⟩):=bGZ b2j b2t
private theorem b2a:bGX 3 18 7 71234000000000000 2375316 3056352 5:=b2z.done Dp Kq
theorem b2n:bGX 3 18 7 71234000000000000 (131962*18) 3056352 5:=b2a
private theorem b1W:Info 3 18 7 71234000000000000 71202012301446800 71101869168 ⟨7,32,4,1,2,88627⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,718,12159285,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem b1M:aj0 3 18 7 71234000000000000 0 2375316 2714028 0 0 ⟨10000,45465786720,16344,41654160000,0,0⟩:=
 buy b1W (bH1 0x2696a27e04913827e14d0f83f8cd9a00000000000000000000a9436180fedeae9dc069754763edf5d0060b00f343537bcbcf6e754547cc18 (bG0 0x8d91f81fb621bf023712f4ec1c0002e136b9c003)) Kq
private theorem b1N:aj0 3 18 7 71234000000000000 0 2714029 2881440 0 0 ⟨10000,45465786720,16344,41654160000,0,0⟩:=
 buy b1W (bH1 0x29bb2dda04b538896de10a25485d6400000000000000000000dc6936fa7c425e45407b8c2df07a7d3044cd00f3135a86c692e07f3d07cc18 (bG0 0x528002b80016a000c280064800358001c2000ee0007e40042c002340012c0009fc0054c002d000182000ce0006e6003ae001fa0011000092a004ee002ab00172000c88006d5003b9002088011d0009d000569802fd001a8c00ecc00847804a58029f4017c600d91007c74047c4029b20186a00e6a40895c052aa8545c2935f07388a436e0277701721d0d8eb67ec4849bb92a872183c28d96d577684400d98005474c8c22cb140002a104a3803e)) Kq
private theorem b1P:aj0 3 18 7 71234000000000000 0 2881441 2968896 0 0 ⟨10000,45465786720,16344,41654160000,0,0⟩:=
 buy b1W (bH1 0x497942ca31591f4126f5738325dca00000000000000000000003ec9e368d0a7e03c75bd9c777ebca08c1c1035256de11f6fce4e4a4ede7e4 (bG0 0x2838003140003d2c004d300063700082f42004b88d0a382ec814437398659420a0fab50dc741da50ab41f84c07b2748965bcb6c0003011da38010)) Kq
private theorem b1Q:aj0 3 18 7 71234000000000000 0 2968897 3056352 0 0 ⟨10000,45465786720,16344,41654160000,0,0⟩:=
 buy b1W (bH1 0x40290b9c1c611d1ad857fbb36a7b6000000000000000000000000000000000000004256bd851d0aa2bd11c02df45ecc07a0c28c6f70bde34 (bG0 0x30fc003bf4004a70005de40078e4009f3c0d7720a1809c2edf944326d0642c6c9c7145002a25b2200ad4b0860644cf014eac5fc00030119ca8010)) Kq
private theorem b1O:aj0 3 18 7 71234000000000000 0 2881441 3056352 0 0 ⟨10000,45465786720,16344,41654160000,0,0⟩:=
 (aj0.bHP b1P b1Q)
theorem b2u:aj0 3 18 7 71234000000000000 0 2375316 3056352 0 0 ⟨10000,45465786720,16344,41654160000,0,0⟩:=
 (aj0.bHP b1M (aj0.bHP b1N b1O))
private theorem b2k:bGP.af2.Valid 18 6 ⟨12,1916,3044,833,0,957,503,16344,2160460000⟩:=⟨(bYV.bH2 Dp),by decide,by decide,by decide⟩
private theorem b2A:(bGY 3 18 7 71234000000000000 2375316 3056352 6 ⟨12,1916,3044,833,0,957,503,16344,2160460000⟩):=bGZ b2k b2u
private theorem b2b:bGX 3 18 7 71234000000000000 2375316 3056352 6:=b2A.done Dp Kq
theorem b2o:bGX 3 18 7 71234000000000000 (131962*18) 3056352 6:=b2b
private theorem b1X:Info 3 18 7 71234000000000000 71202012301446800 71101869168 ⟨7,32,4,1,2,88627⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,718,12159285,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem b1R:aj0 3 18 7 71234000000000000 0 2375316 3056352 0 0 ⟨10000,48712269952,16928,42962681024,0,0⟩:=
 buy b1X (bH1 0x2d7113760774442a38473fdd17fd900000000000000000000126939b02b9f08975408afa356590b89db6a100d6f352af4e74e68934e7cc18 (bG0 0x346c86ab64c21fdac596273b0c0002a140078003)) Kq
theorem b2v:aj0 3 18 7 71234000000000000 0 2375316 3056352 0 0 ⟨10000,48712269952,16928,42962681024,0,0⟩:=
 b1R
private theorem b2l:bGP.af2.Valid 18 7 ⟨11,1,0,1575,1842,1669,0,16928,2237509184⟩:=⟨bYW,by decide,by decide,by decide⟩
private theorem b2B:(bGY 3 18 7 71234000000000000 2375316 3056352 7 ⟨11,1,0,1575,1842,1669,0,16928,2237509184⟩):=bGZ b2l b2v
private theorem b2c:bGX 3 18 7 71234000000000000 2375316 3056352 7:=b2B.done Dp Kq
theorem b2p:bGX 3 18 7 71234000000000000 (131962*18) 3056352 7:=b2c
private theorem b2d:Low 0 18 7 71234000000000000 (131962*18) 3056352:=by
 apply pack Dp Dp
 intro t hl hu
 change 3≤t at hl
 interval_cases t
 · exact bZY
 · exact bZ0
 · exact bZ1
 · exact bZ2
 · exact bZ3
private theorem b2e:Low 2 18 7 71234000000000000 (131962*18) 3056352:=by
 apply pack Dp Dp
 intro t hl hu
 change 3≤t at hl
 interval_cases t
 · exact bZZ
 · exact b0R
 · exact b0S
 · exact b0T
 · exact b0U
private theorem b2f:Low 3 18 7 71234000000000000 (131962*18) 3056352:=by
 apply pack Dp Dp
 intro t hl hu
 change 3≤t at hl
 interval_cases t
 · exact b1w
 · exact b2m
 · exact b2n
 · exact b2o
 · exact b2p
theorem b1D:bGc 18 7 71234:=by
 refine bIM (j:=3056352) Dp Dp Dp ?_ ?_
 · exact⟨by decide,by decide+kernel,[⟨7260,4260,7299,110,3066182,191385373891207⟩,⟨3845,2253,3865,58,3084058,15018636492498⟩,⟨2265,1327,2280,34,3131505,1814435299778⟩,⟨884,522,889,13,3193556,42767170317⟩,⟨836,512,842,12,3359614,37627811720⟩,⟨380,236,383,5,3786523,1706699572⟩,⟨3955,2750,4259,57,4240924,29530058981172⟩,⟨2630,1890,2820,36,4456900,6346660519734⟩],by decide+kernel⟩
 exact⟨b2d,fun _=>b2e,fun _=>b2f⟩
end aaa.adI.bGP
end
section
namespace aaa.adI.bGP
open aap bF8 bF1
theorem caD:bGQ.Net 132178 17 2717 1922 2100 1161 0 0 16344 2160360000:=bGQ.bGW 0x3443c279d0ce917bcd2f43636670ce9154bd090092c16c19bc4a8d21c1f45020860136bf1dc1b7842086010faf02c0237d600a581d3301c015e55c073413241040b569a43d70caa105803370400c94540d028016c89404dc2747004001e7c0000004e2014007883800001fec00c0044bc40000143f00c00375241900189c008001edc0302c1068004000a1f8000012d1 (by decide+kernel)
theorem caE:bGQ.Net 132178 16 3118 3250 1390 852 0 0 16344 2160360000:=bGQ.bGW 0x2f434cb6e86e01620404c04ce7d00a6c27c9024021e9e8044014641dc1ac6d9838c11a8c0b408ea6780f107b6805403d140803b03f701040b0fe280380d3140040024fa8000003e801400aa7a800001574004001e650000004e202c011ade02e003f5400c004b79814a8104a02400b86e0bb0034d40040010d10200c056e004000aba00000119c (by decide+kernel)
end aaa.adI.bGP
end
section
namespace aaa.adI.bGP
open aap bF8 bF1
theorem caF:bGQ.Net 132178 15 1488 2820 0 0 1694 610 16344 2160360000:=bGQ.bGW 0x98095748403d451ef06c067ed2002203b8e00400384880000027101c015cd10000013880040030cb0000002dc00c0082a50000009c40040024e00000003e801400b49f000001404004001e680000004e201400763f000001fec0040016b880038069e00c003ab78326013da00400103901acc069e004000a0200000130c (by decide+kernel)
theorem caG:bGQ.Net 132178 14 1310 0 822 1904 1714 0 16344 2160360000:=bGQ.bGW 0x1441200b881040c3780040038e880040026801c015ea7800001388204185fee953a16d1805403c289831403e4c06c04325b846a05ee002c01b1498235025ac02401205e81b4027b00040019de8000005c800c0045678000013880040010940000009c4004000e9400ee009e80040009c4000001388 (by decide+kernel)
end aaa.adI.bGP
end
section
namespace aaa.adI.bGP
open aap bF8 bF1
theorem caC:bGQ.Net 132178 18 4502 4652 0 846 0 0 16344 2160360000:=bGQ.bGW 0x1cc22ec2704348c3040dc0fab9001dc063f22f434218206c216246098097cfac146c4fa1048042d1a0084428e301c018dd20034010a20b408cbde00e687b8005403c2e2003503f9a1040aebf700260d33e00400249d8000003e801400c62701374109d004001e450000004e202c011b2902e783f4200c004ca0817580fa402400b8890bb6034c2014005acf0bb600db2004000abd000001196 (by decide+kernel)
end aaa.adI.bGP
end
section
namespace aaa.adI.bGP
open aap bF8 bF1
theorem caH:bGQ.Net 132178 18 5325 4675 0 0 0 0 15885 2099741517:=bGQ.bGW 0x2c03058f40000138802c03058f400001388004004054c000001f4024020daf000001388024020daf00000138800400347100000027101c0159ff00000124301c01455dc0000138800c0079a7c000009c40040024ae0000003a70040022858000003e8004001ca98000004e200c00478880000124300c00436840000138800c0038b082d5014cd00400113281b3004ab0040009c4000001388 (by decide+kernel)
end aaa.adI.bGP
end
section
namespace aaa.adI.bGP
open aap bF8 bF1
theorem caI:bGQ.Net 132178 17 3400 1989 1715 1181 0 0 16066 2123609835:=bGQ.bGW 0x2c0312b700af013fb17c1a521606908ac3f02402252dc0000138806c0637f681c903c4b1dc1aa58b88b010efb0d00a3c240330c89cc01400fae6805ac0d241040b0ae284130ca15008004c5180154073c058031d1d40e2453d1004001d86c000004e2014007608000001f6100c00442a00000138800c0039d503110141900400102e818c406b30040009c4000001388 (by decide+kernel)
end aaa.adI.bGP
end
section
namespace aaa.adI.bGP
open aap bF8 bF1
theorem caJ:bGQ.Net 132178 18 7398 2602 0 0 0 0 14982 1980290796:=bGQ.bGW 0xc00ca500000004e202c02ac7080000138802c02ac708000013880040038f08000001f402401d1a900000138802401d1a9000001388004002e9600000027101c01217b00000138800c006c278000009c100c006c050000009c4004001edc8000003e8004001edc8000003e80040019bc0000004e200c003d5580000138800c002c8b002201ce60140049d7006602fa20040009c4000001388 (by decide+kernel)
end aaa.adI.bGP
end
section
open aaa.aap.bF8 (bG0 bH1)
private def caM:=bG0 0x37fb831ef557b93c0fa240002c03e5b8002
private def caN:=bG0 0x1040d0294d206a29311385c2cf44c7539dd2de432f44807118b41015c3f710ebbbd40002e2159f800a
private def caO:=bG0 0x882b44ba4113a6a3d265855ca9edcf6718e751ea9543c3ad56011f5aa12b6b8600002c114c8c00a
namespace aaa.adI.bGP
open aap bF8 bF1
private theorem cbg:Info 0 21 7 73933000000000000 73933000000000000 73812667309 ⟨6,20,5,1,1,88428⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,419,7092916,82000,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem caP:aj0 0 21 7 73933000000000000 0 2771202 2994333 0 0 ⟨10000,49690465008,16344,46752600000,0,0⟩:=
 buy cbg (bH1 0x200693f201eee5bd1748ab1c28e93a000000000000000000000000000000000000005164dbd9b349afa6ed018fc341da4aed506443469847 (bG0 0x2e49e058e150c9dd1648a1100e16cb90dbe3c90000301216c0005)) Kq
private theorem caQ:aj0 0 21 7 73933000000000000 0 2994334 3220429 0 0 ⟨10000,49690465008,16344,46752600000,0,0⟩:=
 buy cbg (bH1 0x1ffa24540203ac3d53883386199ede000000000000000000000000000000000000004807ae986a9c0076050168e30686431a9064434608c6 (bG0 0x1a39eb21d0a76d92865fc80002e13a7d0002)) Kq
theorem cb5:aj0 0 21 7 73933000000000000 0 2771202 3220429 0 0 ⟨10000,49690465008,16344,46752600000,0,0⟩:=
 (aj0.bHP caP caQ)
private theorem cbG:bGP.af2.Valid 21 3 ⟨18,4502,4652,0,846,0,0,16344,2160460000⟩:=⟨(caC.bH2 Dp),by decide,by decide,by decide⟩
private theorem ccj:(bGY 0 21 7 73933000000000000 2771202 3220429 3 ⟨18,4502,4652,0,846,0,0,16344,2160460000⟩):=bGZ cbG cb5
private theorem cbu:bGX 0 21 7 73933000000000000 2771202 3220429 3:=ccj.done Dp Kq
theorem cbU:bGX 0 21 7 73933000000000000 (131962*21) 3220429 3:=cbu
private theorem cbl:Info 0 21 7 73933000000000000 73933000000000000 73812667309 ⟨6,20,5,1,1,88428⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,419,7092916,82000,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem caZ:aj0 0 21 7 73933000000000000 0 2771202 2994333 0 0 ⟨10000,50297590512,16344,47213580000,0,0⟩:=
 buy cbl (bH1 0x20b655d4021339ecefbb40f0d0855a00000000000000000000000000000000000000565949f6c8a577384e0195234969ccfcec666866a50e (bG0 0x2f6ed05b1104cec1825657940e6165e0e0d171c00030122230005)) Kq
private theorem ca0:aj0 0 21 7 73933000000000000 0 2994334 3220429 0 0 ⟨10000,50297590512,16344,47213580000,0,0⟩:=
 buy cbl (bH1 0x2217ba920299565590281fd46aec6e000000000000000000000000000000000000005cccb39c46177b5e09017fa33838c7a7046ae5066c88 caM) Kq
theorem cca:aj0 0 21 7 73933000000000000 0 2771202 3220429 0 0 ⟨10000,50297590512,16344,47213580000,0,0⟩:=
 (aj0.bHP caZ ca0)
private theorem cbL:bGP.af2.Valid 21 4 ⟨17,2717,1922,2100,1161,0,0,16344,2160460000⟩:=⟨(caD.bH2 Dp),by decide,by decide,by decide⟩
private theorem cco:(bGY 0 21 7 73933000000000000 2771202 3220429 4 ⟨17,2717,1922,2100,1161,0,0,16344,2160460000⟩):=bGZ cbL cca
private theorem cby:bGX 0 21 7 73933000000000000 2771202 3220429 4:=cco.done Dp Kq
theorem cbX:bGX 0 21 7 73933000000000000 (131962*21) 3220429 4:=cby
private theorem cbo:Info 0 21 7 73933000000000000 73933000000000000 73812667309 ⟨6,20,5,1,1,88428⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,419,7092916,82000,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem ca5:aj0 0 21 7 73933000000000000 0 2771202 3220429 0 0 ⟨10000,51713168112,16344,47674560000,0,0⟩:=
 buy cbo (bH1 0x22429504023bf1fd609027fa5aa09c000000000000000000004709a4d576b80bffc048926e068becad37ec0108f2f44247a7046ae5066c88 (bG0 0x1cd978333ad0c240fc86beb0f61b078e25d8000002e023a20005)) Kq
theorem ccd:aj0 0 21 7 73933000000000000 0 2771202 3220429 0 0 ⟨10000,51713168112,16344,47674560000,0,0⟩:=
 ca5
private theorem cbO:bGP.af2.Valid 21 5 ⟨16,3118,3250,1390,852,0,0,16344,2160460000⟩:=⟨(caE.bH2 Dp),by decide,by decide,by decide⟩
private theorem ccr:(bGY 0 21 7 73933000000000000 2771202 3220429 5 ⟨16,3118,3250,1390,852,0,0,16344,2160460000⟩):=bGZ cbO ccd
private theorem cbA:bGX 0 21 7 73933000000000000 2771202 3220429 5:=ccr.done Dp Kq
theorem cbZ:bGX 0 21 7 73933000000000000 (131962*21) 3220429 5:=cbA
private theorem cbq:Info 0 21 7 73933000000000000 73933000000000000 73812667309 ⟨6,20,5,1,1,88428⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,419,7092916,82000,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem ca8:aj0 0 21 7 73933000000000000 0 2771202 2994333 0 0 ⟨10000,51947524848,16344,48135540000,0,0⟩:=
 buy cbq (bH1 0x22926e74028ce2fb9e128df0ba841a000000000000000000000226f30bf22c89998069cfbf7264f8a944a901a8c372524bf89a6c5346f851 (bG0 0x2eef185a5a48ce66665f79a80f6c15b8e90dca4000301241c0005)) Kq
private theorem ca9:aj0 0 21 7 73933000000000000 0 2994334 3220429 0 0 ⟨10000,51947524848,16344,48135540000,0,0⟩:=
 buy cbq (bH1 0x2217ba920299565590281fd46aec6e000000000000000000000000000000000000005cccb39c46177b5e09017fa33838c7a7046ae5066c88 caM) Kq
theorem ccf:aj0 0 21 7 73933000000000000 0 2771202 3220429 0 0 ⟨10000,51947524848,16344,48135540000,0,0⟩:=
 (aj0.bHP ca8 ca9)
private theorem cbQ:bGP.af2.Valid 21 6 ⟨15,1488,2820,0,0,1694,610,16344,2160460000⟩:=⟨(caF.bH2 Dp),by decide,by decide,by decide⟩
private theorem cct:(bGY 0 21 7 73933000000000000 2771202 3220429 6 ⟨15,1488,2820,0,0,1694,610,16344,2160460000⟩):=bGZ cbQ ccf
private theorem cbC:bGX 0 21 7 73933000000000000 2771202 3220429 6:=cct.done Dp Kq
theorem cb1:bGX 0 21 7 73933000000000000 (131962*21) 3220429 6:=cbC
private theorem cbs:Info 0 21 7 73933000000000000 73933000000000000 73812667309 ⟨6,20,5,1,1,88428⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,419,7092916,82000,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem cbe:aj0 0 21 7 73933000000000000 0 2771202 3220429 0 0 ⟨10000,52799492848,16344,48596520000,0,0⟩:=
 buy cbs (bH1 0x291622420606c4e4f6ea94094a961800000000000000000000e262cf29aa7de4bcc08054399d2e5808584f00dd335c7156f8547f3d07cc18 (bG0 0x33ef0561d79408c00000062f74001)) Kq
theorem cch:aj0 0 21 7 73933000000000000 0 2771202 3220429 0 0 ⟨10000,52799492848,16344,48596520000,0,0⟩:=
 cbe
private theorem cbS:bGP.af2.Valid 21 7 ⟨14,1310,0,822,1904,1714,0,16344,2160460000⟩:=⟨(caG.bH2 Dp),by decide,by decide,by decide⟩
private theorem ccv:(bGY 0 21 7 73933000000000000 2771202 3220429 7 ⟨14,1310,0,822,1904,1714,0,16344,2160460000⟩):=bGZ cbS cch
private theorem cbE:bGX 0 21 7 73933000000000000 2771202 3220429 7:=ccv.done Dp Kq
theorem cb3:bGX 0 21 7 73933000000000000 (131962*21) 3220429 7:=cbE
private theorem cbh:Info 2 21 7 73933000000000000 73933000000000000 73812667309 ⟨7,40,9,2,2,88459⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,466,7881018,147600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem caR:aj0 2 21 7 73933000000000000 0 2771202 2885035 0 0 ⟨10000,47769167730,15885,45659667306,0,0⟩:=
 buy cbh (bH1 0x135541e602c06e7f1e0be52b1cc4d6000000000000000000000000000000000000007503391bca16f8397701b73387e1b0a8106f34e73480 caN) Kq
private theorem caS:aj0 2 21 7 73933000000000000 0 2885036 2994333 0 0 ⟨10000,47769167730,15885,45659667306,0,0⟩:=
 buy cbh (bH1 0x13f5edb2037bf2af91861ee1104f8800000000000000000000000812a560fbdf178083bc0c5211b9a7775401b41397b4b0a8107307674d30 (bG0 0x1115d9bb14a6047c00002159778001)) Kq
private theorem caT:aj0 2 21 7 73933000000000000 0 2994334 3220429 0 0 ⟨10000,47769167730,15885,45659667306,0,0⟩:=
 buy cbh (bH1 0x1362cb3602663dc5820f0268c9174e000000000000000000000000000000000000005cccb39c46177b5e09017fa33838bee8786ae5066c88 caO) Kq
theorem cb6:aj0 2 21 7 73933000000000000 0 2771202 3220429 0 0 ⟨10000,47769167730,15885,45659667306,0,0⟩:=
 (aj0.bHP caR (aj0.bHP caS caT))
private theorem cbH:bGP.af2.Valid 21 3 ⟨18,5325,4675,0,0,0,0,15885,2099741517⟩:=⟨caH,by decide,by decide,by decide⟩
private theorem cck:(bGY 2 21 7 73933000000000000 2771202 3220429 3 ⟨18,5325,4675,0,0,0,0,15885,2099741517⟩):=bGZ cbH cb6
private theorem cbi:Info 2 21 7 73933000000000000 73933000000000000 73812667309 ⟨7,40,9,2,2,88459⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,466,7881018,147600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem caU:aj0 2 21 7 73933000000000000 1 2771202 3220429 132178 165020 ⟨10000,49690465008,16344,46752600000,2099741517,15885⟩:=
 buy cbi (bH1 0x12b4ec1802bdbfe790939a675280b81cc23dd85bfb389a27000000000000000000009021a1bf2876737dbd799593e750af634e6b74c647f8 (bG0 0x172847600000007d5dc000)) Kq
theorem cb7:aj0 2 21 7 73933000000000000 1 2771202 3220429 132178 165020 ⟨10000,49690465008,16344,46752600000,2099741517,15885⟩:=
 caU
private theorem cbI:bGP.af2.Valid 21 3 ⟨18,4502,4652,0,846,0,0,16344,2160460000⟩:=⟨(caC.bH2 Dp),by decide,by decide,by decide⟩
private theorem ccl:(bGY 2 21 7 73933000000000000 2771202 3220429 3 ⟨18,4502,4652,0,846,0,0,16344,2160460000⟩):=cck.step (m:=165020) Kq cbI cb7
private theorem cbw:bGX 2 21 7 73933000000000000 2771202 3220429 3:=ccl.done Dp Kq
theorem cbV:bGX 2 21 7 73933000000000000 (131962*21) 3220429 3:=cbw
private theorem cbm:Info 2 21 7 73933000000000000 73933000000000000 73812667309 ⟨7,40,9,2,2,88459⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,466,7881018,147600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem ca1:aj0 2 21 7 73933000000000000 0 2771202 2885035 0 0 ⟨10000,49195896052,16066,46587127195,0,0⟩:=
 buy cbm (bH1 0x135541e602c06e7f1e0be52b1cc4d6000000000000000000000000000000000000007503391bca16f8397701b73387e1b0a8106f34e73480 caN) Kq
private theorem ca2:aj0 2 21 7 73933000000000000 0 2885036 2994333 0 0 ⟨10000,49195896052,16066,46587127195,0,0⟩:=
 buy cbm (bH1 0x1482fb7603db33d77386a15280ae680000000000000000000000d97048bee21fc9809085b33441419f0b9101bd13aa4c31f58276266772b7 (bG0 0x211d7e199532b2a00000215be4c001)) Kq
private theorem ca3:aj0 2 21 7 73933000000000000 0 2994334 3220429 0 0 ⟨10000,49195896052,16066,46587127195,0,0⟩:=
 buy cbm (bH1 0x1362cb3602663dc5820f0268c9174e000000000000000000000000000000000000005cccb39c46177b5e09017fa33838bee8786ae5066c88 caO) Kq
theorem ccb:aj0 2 21 7 73933000000000000 0 2771202 3220429 0 0 ⟨10000,49195896052,16066,46587127195,0,0⟩:=
 (aj0.bHP ca1 (aj0.bHP ca2 ca3))
private theorem cbM:bGP.af2.Valid 21 4 ⟨17,3400,1989,1715,1181,0,0,16066,2123609835⟩:=⟨caI,by decide,by decide,by decide⟩
private theorem ccp:(bGY 2 21 7 73933000000000000 2771202 3220429 4 ⟨17,3400,1989,1715,1181,0,0,16066,2123609835⟩):=bGZ cbM ccb
private theorem cbn:Info 2 21 7 73933000000000000 73933000000000000 73812667309 ⟨7,40,9,2,2,88459⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,466,7881018,147600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem ca4:aj0 2 21 7 73933000000000000 1 2771202 3220429 132178 163164 ⟨10000,50297590512,16344,47213580000,2123609835,16066⟩:=
 buy cbn (bH1 0x12429f0e0276267cf91264b44322301f42d5c6952edd0166000000000000000000008a35c60b0a7cfeb685918ad3e9282f634e689e061380 (bG0 0x16af3c400000007a0dc000)) Kq
theorem ccc:aj0 2 21 7 73933000000000000 1 2771202 3220429 132178 163164 ⟨10000,50297590512,16344,47213580000,2123609835,16066⟩:=
 ca4
private theorem cbN:bGP.af2.Valid 21 4 ⟨17,2717,1922,2100,1161,0,0,16344,2160460000⟩:=⟨(caD.bH2 Dp),by decide,by decide,by decide⟩
private theorem ccq:(bGY 2 21 7 73933000000000000 2771202 3220429 4 ⟨17,2717,1922,2100,1161,0,0,16344,2160460000⟩):=ccp.step (m:=163164) Kq cbN ccc
private theorem cbz:bGX 2 21 7 73933000000000000 2771202 3220429 4:=ccq.done Dp Kq
theorem cbY:bGX 2 21 7 73933000000000000 (131962*21) 3220429 4:=cbz
private theorem cbp:Info 2 21 7 73933000000000000 73933000000000000 73812667309 ⟨7,40,9,2,2,88459⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,466,7881018,147600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem ca6:aj0 2 21 7 73933000000000000 0 2771202 2994333 0 0 ⟨10000,51713168112,16344,47674560000,0,0⟩:=
 buy cbp (bH1 0x12647d72020ee9a70bd4c42af69e64000000000000000000003b789873d70266a5403ba3d891dbcc0cced500fa72e2072f634e631e266c88 (bG0 0x2101691c92935c140000214d174001)) Kq
private theorem ca7:aj0 2 21 7 73933000000000000 0 2994334 3220429 0 0 ⟨10000,51713168112,16344,47674560000,0,0⟩:=
 buy cbp (bH1 0x13a5120202855000e051672f689ef800000000000000000000029ab8b6a317e81540611d8c0fce3f8afd5a017fa340503ee8786c5346828b (bG0 0x54769c2edd3075bbf9290182ed4f8755645211f32b4cfa63aa821012550e12d6f8400002e21510000a)) Kq
theorem cce:aj0 2 21 7 73933000000000000 0 2771202 3220429 0 0 ⟨10000,51713168112,16344,47674560000,0,0⟩:=
 (aj0.bHP ca6 ca7)
private theorem cbP:bGP.af2.Valid 21 5 ⟨16,3118,3250,1390,852,0,0,16344,2160460000⟩:=⟨(caE.bH2 Dp),by decide,by decide,by decide⟩
private theorem ccs:(bGY 2 21 7 73933000000000000 2771202 3220429 5 ⟨16,3118,3250,1390,852,0,0,16344,2160460000⟩):=bGZ cbP cce
private theorem cbB:bGX 2 21 7 73933000000000000 2771202 3220429 5:=ccs.done Dp Kq
theorem cb0:bGX 2 21 7 73933000000000000 (131962*21) 3220429 5:=cbB
private theorem cbr:Info 2 21 7 73933000000000000 73933000000000000 73812667309 ⟨7,40,9,2,2,88459⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,466,7881018,147600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem cbb:aj0 2 21 7 73933000000000000 0 2771202 2884920 0 0 ⟨10000,51947524848,16344,48135540000,0,0⟩:=
 buy cbr (bH1 0x2ba9e67c4795bae2e1f7aea3274e1600000000000000000000040b022ca18f0cec4c3b709633e7da19cce003e77815236dec80fb157087b6 (bG0 0x37f3a0825eb1315bc2cf10c6a5760fcc2525abdc5a03d4d700a1ffe914b9e4cb099b59538038ca4b7bc89490150ef9a5ffee2c0002e2208c0010)) Kq
private theorem cbc:aj0 2 21 7 73933000000000000 0 2884921 2994333 0 0 ⟨10000,51947524848,16344,48135540000,0,0⟩:=
 buy cbr (bH1 0x2fe442ee663d7046ffe5227c4a3ee2000000000000000000000000000000000000118f588e2a57b7b2f93d0443e8d410791ae5135a31d4eb (bG0 0xf5c3811e48414f44418ab181d2f5422ae1a2957ec3162443af864462f2852ede460d0aa6f0bf87c788c87a38c1017116ea9b5e4c800030223b18010)) Kq
private theorem cba:aj0 2 21 7 73933000000000000 0 2771202 2994333 0 0 ⟨10000,51947524848,16344,48135540000,0,0⟩:=
 (aj0.bHP cbb cbc)
private theorem cbd:aj0 2 21 7 73933000000000000 0 2994334 3220429 0 0 ⟨10000,51947524848,16344,48135540000,0,0⟩:=
 buy cbr (bH1 0x1362cb3602663dc5820f0268c9174e000000000000000000000000000000000000005cccb39c46177b5e09017fa33838bee8786ae5066c88 caO) Kq
theorem ccg:aj0 2 21 7 73933000000000000 0 2771202 3220429 0 0 ⟨10000,51947524848,16344,48135540000,0,0⟩:=
 (aj0.bHP cba cbd)
private theorem cbR:bGP.af2.Valid 21 6 ⟨15,1488,2820,0,0,1694,610,16344,2160460000⟩:=⟨(caF.bH2 Dp),by decide,by decide,by decide⟩
private theorem ccu:(bGY 2 21 7 73933000000000000 2771202 3220429 6 ⟨15,1488,2820,0,0,1694,610,16344,2160460000⟩):=bGZ cbR ccg
private theorem cbD:bGX 2 21 7 73933000000000000 2771202 3220429 6:=ccu.done Dp Kq
theorem cb2:bGX 2 21 7 73933000000000000 (131962*21) 3220429 6:=cbD
private theorem cbt:Info 2 21 7 73933000000000000 73933000000000000 73812667309 ⟨7,40,9,2,2,88459⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,466,7881018,147600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem cbf:aj0 2 21 7 73933000000000000 0 2771202 3220429 0 0 ⟨10000,52799492848,16344,48596520000,0,0⟩:=
 buy cbt (bH1 0x149ff51e02c74c8c442f9e2661b68e000000000000000000004709a4d576b80bffc048926e068becad37ec0108f2f4423ee8786ae5066c88 (bG0 0x211dae8d957e98240000215323c001)) Kq
theorem cci:aj0 2 21 7 73933000000000000 0 2771202 3220429 0 0 ⟨10000,52799492848,16344,48596520000,0,0⟩:=
 cbf
private theorem cbT:bGP.af2.Valid 21 7 ⟨14,1310,0,822,1904,1714,0,16344,2160460000⟩:=⟨(caG.bH2 Dp),by decide,by decide,by decide⟩
private theorem ccw:(bGY 2 21 7 73933000000000000 2771202 3220429 7 ⟨14,1310,0,822,1904,1714,0,16344,2160460000⟩):=bGZ cbT cci
private theorem cbF:bGX 2 21 7 73933000000000000 2771202 3220429 7:=ccw.done Dp Kq
theorem cb4:bGX 2 21 7 73933000000000000 (131962*21) 3220429 7:=cbF
private theorem cbj:Info 3 21 7 73933000000000000 73894742252726800 73774409562 ⟨7,38,4,1,2,88811⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,995,16845675,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem caV:aj0 3 21 7 73933000000000000 0 2771202 2994333 0 0 ⟨10000,43632402780,14982,43509554328,0,0⟩:=
 buy cbj (bH1 0x274b89b00432d83859c57996b936a400000000000000000000ae29e454d1dd0fe500715c15710d2888b80200fb6363c3cc5b3a76d727cc18 (bG0 0x1588005e10019a000708001ee4008840025a000a73002e8000cfe003a7401076004aa80154b00618001c240082d40264600b4e0035e90103d004f380187b407ae60274380cce550c971c342228ef44ce24840e48944a5563d971de17a897e5400ca07a8d2bef700002c1074c0024)) Kq
private theorem caW:aj0 3 21 7 73933000000000000 0 2994334 3220429 0 0 ⟨10000,43632402780,14982,43509554328,0,0⟩:=
 buy cbj (bH1 0x29ec2a96056177db16a308ae8b26f800000000000000000000d5a39ac4040600be40838325a50a408f019900ea5363f543feea7f1807cc18 (bG0 0x1317c01a6a402601003981405cf440a4a0c14d721a8f5a76847c608176818e3b5b4000030118b6400a)) Kq
theorem cb8:aj0 3 21 7 73933000000000000 0 2771202 3220429 0 0 ⟨10000,43632402780,14982,43509554328,0,0⟩:=
 (aj0.bHP caV caW)
private theorem cbJ:bGP.af2.Valid 21 3 ⟨18,7398,2602,0,0,0,0,14982,1980290796⟩:=⟨caJ,by decide,by decide,by decide⟩
private theorem ccm:(bGY 3 21 7 73933000000000000 2771202 3220429 3 ⟨18,7398,2602,0,0,0,0,14982,1980290796⟩):=bGZ cbJ cb8
private theorem cbk:Info 3 21 7 73933000000000000 73894742252726800 73774409562 ⟨7,38,4,1,2,88811⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,995,16845675,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem caX:aj0 3 21 7 73933000000000000 1 2771202 2994333 132178 174972 ⟨10000,49690465008,16344,46752600000,1980290796,14982⟩:=
 buy cbk (bH1 0x208b337a02191f940277f8823b061a047f17dfb314c816910000000000000000000056ac617d0061902f65198ad35308424f6c648ae66aa9 (bG0 0x556000c7e001da80046c800ab8001a4200415000a528db88c0fa73611d2f02f13987f32216070a3ea298b6789a1ba54631a7f15b9ba01f95350b7d8b500002e10aa9c014)) Kq
private theorem caY:aj0 3 21 7 73933000000000000 1 2994334 3220429 132178 174972 ⟨10000,49690465008,16344,46752600000,1980290796,14982⟩:=
 buy cbk (bH1 0x20fab140022da505569dfeab71a2f20160abe3b2cd781af6800000000000000000004e1be92897f0854636096e3318173d75b065e82611bc (bG0 0x987400e8b4017cacaf2dfc8c1fa4f4dba64093ce08649be8c75dfe400030117c70008)) Kq
theorem cb9:aj0 3 21 7 73933000000000000 1 2771202 3220429 132178 174972 ⟨10000,49690465008,16344,46752600000,1980290796,14982⟩:=
 (aj0.bHP caX caY)
private theorem cbK:bGP.af2.Valid 21 3 ⟨18,4502,4652,0,846,0,0,16344,2160460000⟩:=⟨(caC.bH2 Dp),by decide,by decide,by decide⟩
private theorem ccn:(bGY 3 21 7 73933000000000000 2771202 3220429 3 ⟨18,4502,4652,0,846,0,0,16344,2160460000⟩):=ccm.step (m:=174972) Kq cbK cb9
private theorem cbx:bGX 3 21 7 73933000000000000 2771202 3220429 3:=ccn.done Dp Kq
theorem cbW:bGX 3 21 7 73933000000000000 (131962*21) 3220429 3:=cbx
end aaa.adI.bGP
end
section
namespace aaa.adI.bGP
open aap bF8 bF1
theorem caK:bGQ.Net 132178 17 6042 218 1133 1474 0 0 15079 1993112507:=bGQ.bGW 0x2c02c70d00000138800c00b48f0000005c2004003b298000001f402401e3248000013880040034eac00000235004003058c0000027101c012c95c000013881340bda6947820e9220d808025305f2ca82a004001f8ac000003e801400850ac040017ca06c02caed41c007f7600c003dfcc0000138802400898c814505415004000f078041009010040009c4000001388 (by decide+kernel)
theorem caL:bGQ.Net 132178 15 2155 2224 833 208 1076 519 16108 2129123224:=bGQ.bGW 0x2402284b400001388028023016401fc17ef01c01844d4018010e10d009df8e0016490e40b4088b0f401647d5c00c007f24c000009c40040024d44000003cc0040023d84000003e8004001daac000004e2014007662c00001f7600c0044a8c000013880040012af40c500775008001f9b02e1c0eea0040009c4000001388 (by decide+kernel)
end aaa.adI.bGP
end
section
open aaa.aap.bF8 (bG0 bH1)
private def ccy:=bG0 0x621c00889400c634012f3c8da2886505ec8789950940362a3f260689ec98c901aec00030114c8c00a
namespace aaa.adI.bGP
open aap bF8 bF1
private theorem ccK:Info 3 21 7 73933000000000000 73894742252726800 73774409562 ⟨7,38,4,1,2,88811⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,995,16845675,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem ccz:aj0 3 21 7 73933000000000000 0 2771202 2994333 0 0 ⟨10000,44760433110,15079,44368672619,0,0⟩:=
 buy ccK (bH1 0x273e4202042bdece69bbf06e8ec75c00000000000000000000b0e7278e56955c5c0070a0d497a1ee65551400f7d361ddc9307a76d727cc18 (bG0 0x14580058b001838006a0001d3c00806002388009db002be800c4400372c00f8800468001417005c0801a90007b840242200aac0032e700f55004ad0017204074200251d00c1c13e7099f6af4283494cb612405d2943f41644921e34148bbd0400ceb548ce637900002c1074c0024)) Kq
private theorem ccA:aj0 3 21 7 73933000000000000 0 2994334 3220429 0 0 ⟨10000,44760433110,15079,44368672619,0,0⟩:=
 buy ccK (bH1 0x22b55ed802b8357b424e1f13f06f8a0000000000000000000051c2f947eea5214b4042bd6d5631d08d6feb00e442df403ee8786976c66c88 (bG0 0x473600910b81740bfa1a8280f3171a0e80532400030123278005)) Kq
theorem cc7:aj0 3 21 7 73933000000000000 0 2771202 3220429 0 0 ⟨10000,44760433110,15079,44368672619,0,0⟩:=
 (aj0.bHP ccz ccA)
private theorem ccX:bGP.af2.Valid 21 4 ⟨17,6042,218,1133,1474,0,0,15079,1993112507⟩:=⟨caK,by decide,by decide,by decide⟩
private theorem cdd:(bGY 3 21 7 73933000000000000 2771202 3220429 4 ⟨17,6042,218,1133,1474,0,0,15079,1993112507⟩):=bGZ ccX cc7
private theorem ccL:Info 3 21 7 73933000000000000 73894742252726800 73774409562 ⟨7,38,4,1,2,88811⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,995,16845675,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem ccB:aj0 3 21 7 73933000000000000 1 2771202 2994333 132178 173847 ⟨10000,50297590512,16344,47213580000,1993112507,15079⟩:=
 buy ccL (bH1 0x208d629c022f7d5e750fae8a24c114060b1d3bf52f2e48b1000031280fff3ac9850059a8507fd5e6bcc715218ad35f1ac2f6e6648ae66c88 (bG0 0xc120021a80061c437b498ebec813658244792506e3d425c0805eff480c523ef80002e0138cc00a)) Kq
private theorem ccC:aj0 3 21 7 73933000000000000 1 2994334 3220429 132178 173847 ⟨10000,50297590512,16344,47213580000,1993112507,15079⟩:=
 buy ccL (bH1 0x20844f460203c6fbfea9e79c0a5a9802a632cdac7283301a000000000000000000004bfa02ea7976cb195c116e331892bbf8fa648ae5f4e3 (bG0 0xae8001e66005838010e09224f6140fb63f1074f782d40f7e7062e6470bbed37c0002e0138cc00a)) Kq
theorem cc8:aj0 3 21 7 73933000000000000 1 2771202 3220429 132178 173847 ⟨10000,50297590512,16344,47213580000,1993112507,15079⟩:=
 (aj0.bHP ccB ccC)
private theorem ccY:bGP.af2.Valid 21 4 ⟨17,2717,1922,2100,1161,0,0,16344,2160460000⟩:=⟨(caD.bH2 Dp),by decide,by decide,by decide⟩
private theorem cde:(bGY 3 21 7 73933000000000000 2771202 3220429 4 ⟨17,2717,1922,2100,1161,0,0,16344,2160460000⟩):=cdd.step (m:=173847) Kq ccY cc8
private theorem ccQ:bGX 3 21 7 73933000000000000 2771202 3220429 4:=cde.done Dp Kq
theorem cc3:bGX 3 21 7 73933000000000000 (131962*21) 3220429 4:=ccQ
private theorem ccM:Info 3 21 7 73933000000000000 73894742252726800 73774409562 ⟨7,38,4,1,2,88811⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,995,16845675,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem ccD:aj0 3 21 7 73933000000000000 0 2771202 2994333 0 0 ⟨10000,51713168112,16344,47674560000,0,0⟩:=
 buy ccM (bH1 0x2080f966023dcd92ca57450d7b5758000000000000000000003b789873d70266a5403ba3d891dbcc0cced500fa72e2073ee878631e266c88 (bG0 0xe77603b2a490685707c4a0db58660de70dd40002e0210a0005)) Kq
private theorem ccE:aj0 3 21 7 73933000000000000 0 2994334 3220429 0 0 ⟨10000,51713168112,16344,47674560000,0,0⟩:=
 buy ccM (bH1 0x2298fc58029cd470de3b9a368e7f02000000000000000000000000000000000000005cccb39c46177b5e09017fa33838c0a3726ae5066c88 ccy) Kq
theorem cc9:aj0 3 21 7 73933000000000000 0 2771202 3220429 0 0 ⟨10000,51713168112,16344,47674560000,0,0⟩:=
 (aj0.bHP ccD ccE)
private theorem ccZ:bGP.af2.Valid 21 5 ⟨16,3118,3250,1390,852,0,0,16344,2160460000⟩:=⟨(caE.bH2 Dp),by decide,by decide,by decide⟩
private theorem cdg:(bGY 3 21 7 73933000000000000 2771202 3220429 5 ⟨16,3118,3250,1390,852,0,0,16344,2160460000⟩):=bGZ ccZ cc9
private theorem ccR:bGX 3 21 7 73933000000000000 2771202 3220429 5:=cdg.done Dp Kq
theorem cc4:bGX 3 21 7 73933000000000000 (131962*21) 3220429 5:=ccR
private theorem ccN:Info 3 21 7 73933000000000000 73894742252726800 73774409562 ⟨7,38,4,1,2,88811⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,995,16845675,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem ccF:aj0 3 21 7 73933000000000000 0 2771202 2885035 0 0 ⟨10000,50916798328,16108,47665488360,0,0⟩:=
 buy ccN (bH1 0x3d52c98e1a43239d93cc3672e2acf40000000000000000000122817d17ec859f3403a911ebe6f44da70258029655eb1af963bebcfc6c7bc1 (bG0 0x6fc003c0001fd00110800918004de0029900168000c0c0067e00382001e580107c008f0004e1002a980175000cca0070f003e50022840133600abc0060380363106446a1b1f0c91b0711843fd5e242ea149a58bc8546c4f43e8b5244849525b8c62ce7487d44c2928af0d816a2e3e74863eece71f6d48319b4d7e4670fb8c7200a5c7f94dbfc880002a1087ac032)) Kq
private theorem ccG:aj0 3 21 7 73933000000000000 0 2885036 2994333 0 0 ⟨10000,50916798328,16108,47665488360,0,0⟩:=
 buy ccN (bH1 0x20bf93e0025cd7f39356e77a242a36000000000000000000000000000000000000004ebf3b194a190bdc89017fa32904421478651ba66c88 (bG0 0x1e808a7ea8d31e8e270d02c0de76bc0e4c95fc00030121b3c005)) Kq
private theorem ccH:aj0 3 21 7 73933000000000000 0 2994334 3220429 0 0 ⟨10000,50916798328,16108,47665488360,0,0⟩:=
 buy ccN (bH1 0x2298fc58029cd470de3b9a368e7f02000000000000000000000000000000000000005cccb39c46177b5e09017fa33838c0a3726ae5066c88 ccy) Kq
theorem cda:aj0 3 21 7 73933000000000000 0 2771202 3220429 0 0 ⟨10000,50916798328,16108,47665488360,0,0⟩:=
 (aj0.bHP ccF (aj0.bHP ccG ccH))
private theorem cc0:bGP.af2.Valid 21 6 ⟨15,2155,2224,833,208,1076,519,16108,2129123224⟩:=⟨caL,by decide,by decide,by decide⟩
private theorem cdh:(bGY 3 21 7 73933000000000000 2771202 3220429 6 ⟨15,2155,2224,833,208,1076,519,16108,2129123224⟩):=bGZ cc0 cda
private theorem ccO:Info 3 21 7 73933000000000000 73894742252726800 73774409562 ⟨7,38,4,1,2,88811⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,995,16845675,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem ccI:aj0 3 21 7 73933000000000000 1 2771202 3220429 132178 162741 ⟨10000,51947524848,16344,48135540000,2129123224,16108⟩:=
 buy ccO (bH1 0x252ef13e055eb754e8165955bc8a64305795c1c50856a85f00000000000000000000cde200406592d2847899b22454d4c17b02733586a400 (bG0 0x261cc27400000086690000)) Kq
theorem cdb:aj0 3 21 7 73933000000000000 1 2771202 3220429 132178 162741 ⟨10000,51947524848,16344,48135540000,2129123224,16108⟩:=
 ccI
private theorem cc1:bGP.af2.Valid 21 6 ⟨15,1488,2820,0,0,1694,610,16344,2160460000⟩:=⟨(caF.bH2 Dp),by decide,by decide,by decide⟩
private theorem cdi:(bGY 3 21 7 73933000000000000 2771202 3220429 6 ⟨15,1488,2820,0,0,1694,610,16344,2160460000⟩):=cdh.step (m:=162741) Kq cc1 cdb
private theorem ccS:bGX 3 21 7 73933000000000000 2771202 3220429 6:=cdi.done Dp Kq
theorem cc5:bGX 3 21 7 73933000000000000 (131962*21) 3220429 6:=ccS
private theorem ccP:Info 3 21 7 73933000000000000 73894742252726800 73774409562 ⟨7,38,4,1,2,88811⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,995,16845675,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem ccJ:aj0 3 21 7 73933000000000000 0 2771202 3220429 0 0 ⟨10000,52799492848,16344,48596520000,0,0⟩:=
 buy ccP (bH1 0x2a54b3780588b6ecac5d1430e4c09000000000000000000000e262cf29aa7de4bcc08054399d2e5808584f00dd335c714c5b3a7f3d07cc18 (bG0 0x1ac480127fe00d4a600a09180816800721460729741e6750c590a0a07cc8e08eeb036400032118bd800a)) Kq
theorem cdc:aj0 3 21 7 73933000000000000 0 2771202 3220429 0 0 ⟨10000,52799492848,16344,48596520000,0,0⟩:=
 ccJ
private theorem cc2:bGP.af2.Valid 21 7 ⟨14,1310,0,822,1904,1714,0,16344,2160460000⟩:=⟨(caG.bH2 Dp),by decide,by decide,by decide⟩
private theorem cdj:(bGY 3 21 7 73933000000000000 2771202 3220429 7 ⟨14,1310,0,822,1904,1714,0,16344,2160460000⟩):=bGZ cc2 cdc
private theorem ccT:bGX 3 21 7 73933000000000000 2771202 3220429 7:=cdj.done Dp Kq
theorem cc6:bGX 3 21 7 73933000000000000 (131962*21) 3220429 7:=ccT
private theorem ccU:Low 0 21 7 73933000000000000 (131962*21) 3220429:=by
 apply pack Dp Dp
 intro t hl hu
 change 3≤t at hl
 interval_cases t
 · exact cbU
 · exact cbX
 · exact cbZ
 · exact cb1
 · exact cb3
private theorem ccV:Low 2 21 7 73933000000000000 (131962*21) 3220429:=by
 apply pack Dp Dp
 intro t hl hu
 change 3≤t at hl
 interval_cases t
 · exact cbV
 · exact cbY
 · exact cb0
 · exact cb2
 · exact cb4
private theorem ccW:Low 3 21 7 73933000000000000 (131962*21) 3220429:=by
 apply pack Dp Dp
 intro t hl hu
 change 3≤t at hl
 interval_cases t
 · exact cbW
 · exact cc3
 · exact cc4
 · exact cc5
 · exact cc6
theorem ccx:bGc 21 7 73933:=by
 refine bIM (j:=3220429) Dp Dp Dp ?_ ?_
 · exact⟨by decide,by decide+kernel,[⟨7855,4581,7915,114,3232999,268529106748152⟩,⟨3880,2255,3908,56,3254505,15872341566803⟩,⟨1753,1016,1764,25,3297285,657370550200⟩,⟨922,546,929,13,3373972,52738379152⟩,⟨1007,617,1024,14,3612732,83465664900⟩,⟨1227,789,1286,17,4080210,221119129653⟩,⟨1606,1113,1721,21,4708497,841635278131⟩,⟨2067,1503,2230,26,4991728,2689006108220⟩],by decide+kernel⟩
 exact⟨ccU,fun _=>ccV,fun _=>ccW⟩
end aaa.adI.bGP
end
end
section
set_option backward.isDefEq.respectTransparency false
namespace aaa.adI.c2Q
open Finset
def c7y:ℕ→ℕ→ℕ→Tri→ℕ→ℤ
-- The local moment method adapts the order-four19 certificates of the Harvest18 contributors.
 | 4,0,2,(0,2,0),t=>if t=0 then 8 else if t=1 then 8 else if t=2 then 4 else 0
 | 4,0,2,(1,0,1),t=>if t=0 then 16 else if t=1 then 4 else if t=8 then 4 else 0
 | 4,0,2,(2,1,0),t=>if t=0 then 16 else if t=1 then 4 else 0
 | 4,0,2,(4,0,0),t=>if t=0 then 4 else 0
 | 4,1,2,(0,2,0),t=>if t=0 then -8 else if t=8 then -4 else if t=2 then 4 else if t=32 then -4 else if t=3 then 4 else 0
 | 4,1,2,(1,0,1),t=>if t=0 then -16 else if t=1 then -12 else if t=8 then -8 else if t=2 then -8 else if t=32 then -8 else if t=9 then -4 else if t=3 then -4 else 0
 | 4,1,2,(2,1,0),t=>if t=0 then -32 else if t=1 then -12 else if t=8 then -12 else if t=32 then -12 else if t=3 then 4 else 0
 | 4,1,2,(4,0,0),t=>if t=0 then -12 else if t=1 then -4 else if t=8 then -4 else if t=32 then -4 else 0
 | 4,4,2,(0,2,0),t=>if t=16 then 4 else 0
 | 4,4,2,(1,0,1),t=>if t=33 then 4 else 0
 | 4,4,2,(2,1,0),t=>if t=10 then -4 else 0
 | 4,4,2,(4,0,0),t=>if t=4 then 4 else 0
 | 4,0,3,(2,1,0),t=>if t=0 then 16 else if t=1 then 4 else 0
 | 4,0,3,(4,0,0),t=>if t=0 then 4 else 0
 | 4,2,3,(2,1,0),t=>if t=0 then 16 else if t=1 then 12 else if t=8 then 12 else if t=2 then 8 else if t=32 then 12 else if t=9 then 8 else if t=3 then 4 else 0
 | 4,2,3,(4,0,0),t=>if t=0 then 12 else if t=1 then 8 else if t=8 then 8 else if t=2 then 4 else if t=32 then 8 else if t=9 then 4 else 0
 | 4,0,4,(4,0,0),t=>if t=0 then 4 else 0
 | 4,1,4,(4,0,0),t=>if t=1 then 2 else if t=2 then 2 else 0
 | 4,3,4,(4,0,0),t=>if t=0 then -4 else if t=1 then -4 else if t=8 then -4 else if t=2 then -4 else if t=32 then -4 else if t=9 then -4 else if t=3 then -4 else 0
 | _,_,_,_,_=>0
def c7i(u k n ajE:ℕ):Bool:=
 c7z.all fun v=>if wt v=u∧n≤size v then
  c7z.all fun x=>if wt x≤u∧u≤wt x+k∧(wt x=u→n≤size x) then
   decide (moment x (restrict (u-ajE) (c7y u k n v))=(if x=v then 4 else 0))
   else true
  else true
theorem c7p:c7i 4 0 2 2=true :=Kq
theorem c7s:c7i 4 1 2 1=true :=Kq
theorem c7w:c7i 4 4 2 0=true :=Kq
theorem c7q:c7i 4 0 3 3=true :=Kq
theorem c7u:c7i 4 2 3 1=true :=Kq
theorem c7r:c7i 4 0 4 4=true :=Kq
theorem c7t:c7i 4 1 4 2=true :=Kq
theorem c7v:c7i 4 3 4 1=true :=Kq
theorem c7o{u k n r:ℕ}(hu:u=4)
  {v:Tri}(hv:wt v=u)(hn:n≤size v)(hr:c7i u k n r=true):
  ∃f:Tri→ℤ,(∀x,u-r<wt x→f x=0) ∧
   (∀x,wt x≤u→u≤wt x+k→(wt x=u→n≤size x) →
    moment x f=if x=v then 4 else 0):=by
 refine⟨restrict (u-r) (c7y u k n v),fun _ he=>if_neg (not_le.mpr he),?_⟩
 intro x hx hk hm
 have h₀:=List.all_eq_true.mp hr v (c7n (by omega))
 simp only[if_pos (And.intro hv hn)] at h₀
 have h₁:=List.all_eq_true.mp h₀ x (c7n (by omega))
 simpa only[if_pos (And.intro hx (And.intro hk hm)),decide_eq_true_eq] using h₁
end aaa.adI.c2Q
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.c2Q
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{u m t j i b:ℕ}{x y ν:Shape}{α β:k}{G H:ahI k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "Poly" => ce2.ce0.Biv k
variable{n r:ℕ}
theorem c7x[CharP k 2130706433]{h:Poly}
  {l:ℕ}(hu:u=4)(hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hm:ajj α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0)
  (hmin:∀x∈H.support,ord x=u→n≤size (pos x))
  (hr:c7i u l n r=true)(hr':r≤u)
  (hz:Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)≤l∨u≤l):
  m+r≤ν.degree+Polynomial.rootMultiplicity α
   ((Polynomial.taylor (Polynomial.C β) h).coeff j)+j:=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have h₀:wt (pos ν)=u:=(c6p ν).trans hw
 obtain⟨G,hg,hG⟩:=aHN α (aF7.mpr ⟨le_rfl,hH.le⟩)
 have hh:aGg α^(m+u)∣aHn α β (aH2 α 0 G):=by
  rw[hG,map_mul,map_pow,aGg,aHo,add_comm,pow_add]
  exact mul_dvd_mul dvd_rfl hm.divides
 have he' (r:ℕ):h.coeff r=G.coeff (ν+Finsupp.single 0 r):=by
  rw[asp hg hG _ (by rw[c6m,h₀]),c6m,h₀,Nat.sub_self,pow_zero,one_mul,he]
 have hne:h≠0:=fun ha=>hj (by rw[ha,map_zero,Polynomial.coeff_zero])
 have hn:n≤size (pos ν):=by
  have hq:=Polynomial.leadingCoeff_ne_zero.mpr hne
  rw[←Polynomial.coeff_natDegree,he] at hq
  have hw':ord (ν+Finsupp.single 0 h.natDegree)=u:=by
   rw[←c6p,c6m,h₀]
  simpa only[c6m] using hmin _ (MvPolynomial.mem_support_iff.mpr hq) hw'
 obtain⟨f,hf,hf'⟩:=c7o hu h₀ hn hr
 have h₁:=c6r (b:=z) hν h₀ he' hg hG (fun x he hk=>hf' x he (by unfold z at hk;omega)) hmin β j
 have h₂:m+u<(size (pos ν)+j)+(u-r)+(z+1):=by
  by_contra! hneg
  have hh':=c6q hf (aIZ hh) hneg
  have hp:=dvd_sub hh' h₁
  rw[sub_sub_cancel] at hp
  obtain⟨x,hx⟩:=isUnit_iff_exists_inv.mp (c6u (k:=k) (pos ν))
  have hp':=dvd_mul_of_dvd_left hp x
  rw[mul_assoc,hx,mul_one] at hp'
  exact Polynomial.pow_rootMultiplicity_not_dvd hj α hp'
 have h₃:=c6o ν
 change m+r≤ν.degree+z+j
 omega
end aaa.adI.c2Q
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.c2Q
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{u m t j i b:ℕ}{x y ν:Shape}{α β:k}{G H:ahI k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "Poly" => ce2.ce0.Biv k
variable{n r:ℕ}
open ce2.ce0 bF1.c5K
theorem c7m[CharP k 2130706433]{h:Poly}
  (hν:ν 0=0)(hw:ord ν=4)(hH:Raw.index H=4)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hm:ajj α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0)
  (hn:2≤n)(hn':n≤4)
  (hmin:∀x∈H.support,ord x=4→n≤size (pos x)):
  let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
  m≤ν.degree+z+j∧m+c7h n≤ν.degree+2*z+j∧2*m+n≤2*(ν.degree+j)+3*z:=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have liftRow {p l r:ℕ} (ht:c7i 4 l p r=true) (hp:p≤n) (hr:r≤4)
   (hx:z≤l∨4≤l):m+r≤ν.degree+z+j:=
  c7x rfl hν hw hH he hm hj (fun x h h'=>hp.trans (hmin x h h')) ht hr hx
 change m≤ν.degree+z+j∧m+c7h n≤ν.degree+2*z+j∧2*m+n≤2*(ν.degree+j)+3*z
 have hb:=liftRow c7w hn Dp (by omega)
 have hd:c7h n=2∨(c7h n=3∧n=4):=by unfold c7h;split<;>omega
 by_cases hz:z=0
 · by_cases h4:n=4
   · have h:=liftRow c7r (by omega) Dp (by omega)
     omega
   by_cases h3:n=3
   · have h:=liftRow c7q (by omega) Dp (by omega)
     omega
   have h:=liftRow c7p hn Dp (by omega)
   omega
 by_cases h4:n=4
 · by_cases h1:z=1
   · have h:=liftRow c7t (by omega) Dp (by omega)
     omega
   by_cases hz:z≤3
   · have h:=liftRow c7v (by omega) Dp (by omega)
     omega
   omega
 by_cases h3:n=3∧z≤2
 · have h:=liftRow c7u (by omega) Dp (by omega)
   omega
 by_cases h1:z=1
 · have h:=liftRow c7s hn Dp (by omega)
   omega
 omega
theorem c7l[CharP k 2130706433]{h:Poly}
  (hν:ν 0=0)(hw:ord ν=4)(hH:Raw.index H=4)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))(hne:h≠0)
  (hm:ajj α β H m)
  (hn:2≤n)(hn':n≤4)
  (hmin:∀x∈H.support,ord x=4→n≤size (pos x)):
  m≤ν.degree+level α β 1 h∧m+c7h n≤ν.degree+level α β 2 h ∧
  2*m+n≤2*ν.degree+mid α β h:=by
 refine⟨?_,?_,?_⟩
 · obtain⟨j,hj,h⟩:=c5L hne α β 1
   rw[h,one_mul,←add_assoc]
   exact(c7m hν hw hH he hm hj hn hn' hmin).1
 · obtain⟨j,hj,h⟩:=c5L hne α β 2
   rw[h,←add_assoc ν.degree]
   exact(c7m hν hw hH he hm hj hn hn' hmin).2.1
 obtain⟨j,hj,hh⟩:=c5O hne α β
 rw[hh]
 have hz:=(c7m hν hw hH he hm hj hn hn' hmin).2.2
 omega
end aaa.adI.c2Q
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.c2Q
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{u m t j i b:ℕ}{x y ν:Shape}{α β:k}{G H:ahI k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "Poly" => ce2.ce0.Biv k
variable{n r:ℕ}
open ce2.ce0 bF1.c5K
open bF1.bGQ
theorem c7j[CharP k 2130706433]{h:Poly}
  (hν:ν 0=0)(hw:ord ν=4)(hH:Raw.index H=4)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hm:ajj α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0)
  (hn:2≤n)(hn':n≤4)
  (hmin:∀x∈H.support,ord x=4→n≤size (pos x)):
  let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
  m+min n 4≤ν.degree+3*z+j∧3*m+n≤3*(ν.degree+j)+4*z ∧
  m+n≤ν.degree+4*z+j:=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have liftRow {p l r:ℕ} (ht:c7i 4 l p r=true) (hp:p≤n) (hr:r≤4)
   (hx:z≤l∨4≤l):m+r≤ν.degree+z+j:=
  c7x rfl hν hw hH he hm hj (fun x h h'=>hp.trans (hmin x h h')) ht hr hx
 change m+min n 4≤ν.degree+3*z+j∧3*m+n≤3*(ν.degree+j)+4*z∧m+n≤ν.degree+4*z+j
 have hb:=liftRow c7w hn Dp (by omega)
 by_cases hz:z=0
 · by_cases h4:n=4
   · have h:=liftRow c7r (by omega) Dp (by omega)
     omega
   by_cases h3:n=3
   · have h:=liftRow c7q (by omega) Dp (by omega)
     omega
   have h:=liftRow c7p hn Dp (by omega)
   omega
 by_cases h1:z=1
 · by_cases h4:4≤n
   · have h:=liftRow c7t (by omega) Dp (by omega)
     omega
   have h:=liftRow c7s hn Dp (by omega)
   omega
 by_cases h4:n=4∧z≤3
 · have h:=liftRow c7v (by omega) Dp (by omega)
   omega
 by_cases h3:n=3∧z≤2
 · have h:=liftRow c7u (by omega) Dp (by omega)
   omega
 omega
theorem c7k[CharP k 2130706433]{h:Poly}
  (hν:ν 0=0)(hw:ord ν=4)(hH:Raw.index H=4)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))(hne:h≠0)
  (hm:ajj α β H m)
  (hn:2≤n)(hn':n≤4)
  (hmin:∀x∈H.support,ord x=4→n≤size (pos x)):
  m+min n 4≤ν.degree+level α β 3 h∧3*m+n≤3*ν.degree+narrow α β h ∧
  m+n≤ν.degree+level α β 4 h:=by
 refine⟨?_,?_,?_⟩
 · obtain⟨j,hj,hh⟩:=c5L hne α β 3
   rw[hh,←add_assoc ν.degree]
   exact(c7j hν hw hH he hm hj hn hn' hmin).1
 · obtain⟨j,hj,hh⟩:=c5P hne α β
   rw[hh]
   have hz:=(c7j hν hw hH he hm hj hn hn' hmin).2.1
   omega
 obtain⟨j,hj,hh⟩:=c5L hne α β 4
 rw[hh,←add_assoc ν.degree]
 exact(c7j hν hw hH he hm hj hn hn' hmin).2.2
end aaa.adI.c2Q
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.cdm
open MvPolynomial Finset abk.Geometry abk.agR aae abk.Protocol
open abk.a5m abk.a5m.Orbit Raw aeP aaq
open ProximityPrize.Benchmark bF1 bF4 abk.asb
open scoped Classical Pointwise
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{H:ahI k}{ν:Shape}{μ:I→ℕ}
 {b j q n d a r p w c:ℕ}
def minOrder(H:ahI k)(n:ℕ):=
 ∀x∈H.support,ord x=4→n≤c2Q.size (c2Q.pos x)
theorem exists_minimal(hH:H≠0)(hu:Raw.index H=4):
  ∃ν:Shape,ν 0=0∧ord ν=4∧fiber H ν≠0 ∧
   2≤ν.degree∧ν.degree≤4∧minOrder H ν.degree:=by
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (MvPolynomial.support_nonempty.mpr hH) ord
 have hw:ord x=4:=he.symm.trans hu
 let T:=H.support.filter (fun y=>ord y=4)
 obtain⟨y,hy,hmin⟩:=exists_min_image T (fun y=>c2Q.size (c2Q.pos y))
  ⟨x,mem_filter.mpr ⟨hx,hw⟩⟩
 obtain⟨hy,hv⟩:=mem_filter.mp hy
 have ht:(y.erase 0).degree=c2Q.size (c2Q.pos y):=by
  simp[adW,c2Q.size,c2Q.pos]
 refine⟨y.erase 0,Finsupp.erase_same ..,by simpa[ad8] using hv,erase_ne hy,?_⟩
 rw[ht]
 have hr:minOrder H (c2Q.size (c2Q.pos y)):=
  fun z hz ht=>hmin z (mem_filter.mpr ⟨hz,ht⟩)
 rw[ad8] at hv
 refine⟨?_,?_,hr⟩<;>simp only[c2Q.size,c2Q.pos]<;>omega
def c7C(n:ℕ):=3*c2Q.c7h (min n 4)
def c7D(n:ℕ):=min n 4
theorem ae1(hν:ν 0=0)(hw:ord ν=4)(hf:fiber H ν≠0)
  (hu:Raw.index H=4)(hn:2≤ν.degree)
  (hmin:minOrder H ν.degree)
  (hm:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i)):
  c2R (aSW ρ) (word ρ fam) μ H ν (c7C ν.degree) ∧
  ∀i,2*μ i+c7D ν.degree≤2*ν.degree+c5K.mid (aSW ρ i) (word ρ fam i) (fiber H ν):=by
 have h (i:I):=c2Q.c7l hν hw hu (c2W H ν) hf (hm i)
  (show 2≤min ν.degree 4 by omega) (min_le_right ..)
  (fun x hx hz=>(min_le_left ..).trans (hmin x hx hz))
 have he:(c7C ν.degree+2)/3=c2Q.c7h (min ν.degree 4):=by unfold c7C;omega
 refine⟨fun i=>⟨(h i).1,?_⟩,fun i=>(h i).2.2⟩
 rw[he]
 exact(h i).2.1
include E in
theorem pay{a r p o f t w c d:ℕ}
  (hν:ν 0=0)(hw:ord ν=4)(hf:fiber H ν≠0)
  (hu:Raw.index H=4)(hn:2≤ν.degree)(hn':ν.degree≤4)
  (hmin:minOrder H ν.degree)
  (hm:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))
  (h:bGQ.Net 132178 d a r p o f t w c)(hd:H.totalDegree≤d+ν.degree)
  (hl:bGQ.Line (aSW ρ) (word ρ fam) 132178 a r p o f t w c (fiber H ν))
  (hc:w*132178≤c):
  (c7B.bar H.totalDegree ν.degree a r p o f t w c).cfM (altitude 132178 H) (∑i,μ i):=by
 obtain⟨h₁,h₂⟩:=ae1 hν hw hf hu hn hmin hm
 have hx (i:I):=c2Q.c7k hν hw hu (c2W H ν) hf (hm i) hn hn' hmin
 have ht:=bGQ.c2U E (aTl ρ) IRSProfile.card_index h hf hd hl hc h₁ h₂
  (fun i=>(hx i).1) (fun i=>(hx i).2.1) (fun i=>(hx i).2.2)
 simp only[c7B.bar,cfI.cfM,add_assoc]
 simpa only[add_assoc,c7C,c7D,c7A.c7C,c7A.c7D] using ht
end aaa.adI.cdm
end
noncomputable section
namespace aaa.adI
open MvPolynomial Finset abk.Geometry abk.agR aae abk.Protocol
open abk.a5m abk.a5m.Orbit Raw aeP aaq
open ProximityPrize.Benchmark bF1 bF4 bFY abk.asb
open aap aap.bF8 aab Plane aaf
open scoped Classical Pointwise
namespace cdm
open bGP
open ce2.ce0 bF2 cdo
variable{k:Type} [Field k][CharP k 2130706433]{ρ:K →+* k}{fam:Family}{H:ahI k}
 {b u W d i j n a r p o f g w c L h t m s:ℕ}
variable{v v':bGP.af2}
def cfJ(ρ:K →+* k)(fam:Family)(P:ce2.ce0.Biv k)
  (b u n L h s:ℕ):Prop:=
 ∀v:bGP.af2,v.Valid b n→v.Cap ρ fam P→v.bGG b 5 n L h s
def bGY(d b u W i j n:ℕ)(v:bGP.af2):Prop:=
 ∀(k:Type) [Field k] [CharP k 2130706433] (ρ:K →+* k) (fam:Family)
  (P:ce2.ce0.Biv k)(L h s:ℕ),ajh fam 132167 →
  891≤h→h≤1096→i≤L→ L≤j→(131071+h)*b≤L →
  cfJ ρ fam P b u n L h s→v.Cap ρ fam P→cfs ρ fam d b u W L h s
theorem bGZ(hv:v.Valid b n)
  (hw:bGP.aj0 d b u W 0 i j 0 0 (v.rule b 5 n 0 0)):
  bGY d b u W i j n v:=by
 intro k _ _ ρ fam P L h s fit hf hh hi hj hd hq hc
 exact⟨0,0,fun _=>0,fun _=>le_rfl,cfy ρ fam,
  hw _ _ _ _ _ hf hh hi hj le_rfl le_rfl hd ⟨hq v hv hc,by simp[bGP.af2.rule]⟩⟩
theorem bGY.step(hprev:bGY d b u W i j n v)
  (hb:10000*262144+v.w*132178≤v.c+v.w*(m+1))
  (hv:v'.Valid b n)
  (hw:bGP.aj0 d b u W 1 i j 132178 m (v'.rule b 5 n v.c v.w)):
  bGY d b u W i j n v':=by
 intro k _ _ ρ fam P L h s fit hf hh hi hj hd hq hc
 by_cases hcap:v.Cap ρ fam P
 · exact hprev k ρ fam P L h s fit hf hh hi hj hd hq hcap
 obtain⟨Q,hQ,hg,hr⟩:=cfY hcap
 rw[Nat.zero_add] at hr
 have ho:132178≤height 132178 Q:=by
  simpa only[hg,mul_one] using cfV hQ.ne_zero 132178
 have hu:=cfP IRSProfile.card_index hQ hg (aSW ρ) (word ρ fam)
 have hn:height 132178 Q≤m:=by
  by_contra! h
  have hy:=Nat.mul_le_mul_left v.w (show m+1≤height 132178 Q from h)
  omega
 exact⟨1,_,_,cfO hQ hg _ _,cfX hQ hg (fun z hz=>(fit z hz).trans (by decide:132167≤132178)) ρ,
  hw _ _ _ _ _ hf hh hi hj ho hn hd ⟨hq v' hv hc,(Nat.add_comm ..).le.trans hr.le⟩⟩
def bGX(d b u W i j n:ℕ):Prop:=
 ∀(k:Type) [Field k] [CharP k 2130706433] (ρ:K →+* k) (fam:Family)
  (P:ce2.ce0.Biv k)(L h s:ℕ),ajh fam 132167 →
  891≤h→h≤1096→i≤L→ L≤j→(131071+h)*b≤L →
  cfJ ρ fam P b u n L h s→cfs ρ fam d b u W L h s
theorem bGY.done(hprev:bGY d b u W i j n v)
  (hw:10000≤v.w)(hc:10000*(262144-178276+132178)≤v.c):
  bGX d b u W i j n:=by
 intro k _ _ ρ fam P L h s fit hf hh hi hj hd hq
 exact hprev k ρ fam P L h s fit hf hh hi hj hd hq
  ((bFY.ce4 ρ fit).ce5 (aTl ρ) IRSProfile.card_index (by rwa[zero_add]) (by rwa[zero_add]) P)
theorem bGX.join(h₁:bGX d b u W i t n)(h₂:bGX d b u W (t+1) j n):bGX d b u W i j n:=by
 intro k _ _ ρ fam P L h s fit hf hh hi hj hd hq
 by_cases h:L≤t
 · exact h₁ k ρ fam P L _ s fit hf hh hi h hd hq
 exact h₂ k ρ fam P L _ s fit hf hh (by omega) hj hd hq
theorem pack(hu:u=4)
  (hp:∀n,2≤n→n≤4→ bGX d b u W i j n):Low d b u W i j:=by
 subst u
 intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hu hm hs ht hi hj
 obtain⟨ν,hν,hw,hf,hn,hn',hmin⟩:=exists_minimal ha.prime.ne_zero hu
 have hh:cfK ρ fam H μ 5 ν:=fun h hd hl hc=>
  pay (E:=E) hν hw hf hu hn hn' hmin hm h hd hl hc
 subst b
 exact hp ν.degree hn hn' k ρ fam (fiber H ν) _ _ _ fit hs ht hi hj
  (aFu _ ha.prime.ne_zero) (fun _ hv hc=>bGP.af2.cfQ hh ht hv hc)
end cdm
end aaa.adI
end
end
section
section
namespace aaa.adI.cdm.cds
open aap bF8 bF1
open bGP (aj0 Low buy bIM cfv)
theorem c0L:bGQ.Net 132178 6 4514 5486 0 0 0 0 15486 2160385925:=bGQ.bGW 0x2c01305c041a438b200c004c6d816c80fbc02400b8530baa034e6014005abd0baa00dd6004000ab70000011a2 (by decide+kernel)
theorem c0M:bGQ.Net 132178 5 70 182 1596 1555 1667 0 16555 2188236651:=bGQ.bGW 0xc0049098000013880040011d5c000009c4008001a5101b24197e0040009c4000001388 (by decide+kernel)
theorem c0N:bGQ.Net 132178 4 0 4832 2584 0 0 0 17416 2302055000:=bGQ.bGW 0x40013880000009c4004000e98024e00a18004000e7c000000a18 (by decide+kernel)
end aaa.adI.cdm.cds
end
section
open aaa.aap.bF8 (bG0 bH1)
namespace aaa.adI.cdm.cds
open aap bF8 bF1
open bGP (aj0 Low buy bIM cfv)
theorem c0O:Info 0 8 4 13200000000000000 13200000000000000 13196154365 ⟨4,7,2,1,1,88241⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,140,2364306,32800,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem c0W:aj0 0 8 4 13200000000000000 0 1055696 1813756 0 0 ⟨10000,19251512032,15486,18205640000,0,0⟩:=
 (buy c0O (bH1 0x187cfe940292cae84715691f40eb920000000000000000000191c619ed19597e6c802c6b23c19a7385d4510044c2f434668f927f3d07cc18 (bG0 0x1a2908f000000054d44000)) Kq)
theorem c0Q:bGP.af2.Valid 8 2 ⟨6,4514,5486,0,0,0,0,15486,2160460000⟩:=
 ⟨(c0L.bH2 Dp),by decide,by decide,by decide⟩
theorem c0T:bGX 0 8 4 13200000000000000 (131962*8) 1813756 2:=
 ((bGZ c0Q c0W).done Dp Kq)
theorem c0X:aj0 0 8 4 13200000000000000 0 1055696 1813756 0 0 ⟨10000,21390104112,16555,18805503255,0,0⟩:=
 (buy c0O (bH1 0x19416904028ff2a0c489464aeba3a80000000000000000000185f45de79683afe080415562568bbb8eb5b900e03326e2edfae88934e7cc18 (bG0 0x21ea6e5e12e81e240000213cfb8001)) Kq)
theorem c0R:bGP.af2.Valid 8 3 ⟨5,70,182,1596,1555,1667,0,16555,2188236651⟩:=
 ⟨c0M,by decide,by decide,by decide⟩
theorem c0U:bGX 0 8 4 13200000000000000 (131962*8) 1813756 3:=
 ((bGZ c0R c0X).done Dp Kq)
theorem c0Y:aj0 0 8 4 13200000000000000 0 1055696 1813756 0 0 ⟨10000,24925656192,17416,19693980000,0,0⟩:=
 (buy c0O (bH1 0x2d4df076168520d867c15ba04ada2a0000000000000000000bdf22a889375427c400ffae51bf39125244b400285424e954e610e615eb2225 (bG0 0x317e2da40000009964c000)) Kq)
theorem c0S:bGP.af2.Valid 8 4 ⟨4,0,4832,2584,0,0,0,17416,2302055000⟩:=
 ⟨c0N,by decide,by decide,by decide⟩
theorem c0V:bGX 0 8 4 13200000000000000 (131962*8) 1813756 4:=
 ((bGZ c0S c0Y).done Dp Kq)
theorem c0P:Low 0 8 4 13200000000000000 (131962*8) 1813756:=
 by
 apply pack Dp
 intro t hl hu
 change 2≤t at hl
 interval_cases t
 · exact c0T
 · exact c0U
 · exact c0V
theorem ceM:bGc 8 4 13200:=
 by
 refine bIM (j:=1813756) Dp Dp Dp ?_ ?_
 · exact⟨by decide,by decide+kernel,[⟨13505,8717,13886,371,1816402,1647654998446277⟩,⟨6397,4154,6585,176,1823338,84127457084167⟩,⟨2729,1777,2813,75,1838284,2812070534514⟩,⟨1247,808,1287,34,1868383,122200363454⟩,⟨1401,934,1465,39,1929275,210380149721⟩,⟨881,597,916,23,2053003,35032928166⟩,⟨2659,1856,2736,64,2139312,3205697682490⟩],by decide+kernel⟩
 exact⟨c0P,by omega,by omega⟩
end aaa.adI.cdm.cds
end
section
namespace aaa.adI.cdm.cds
open aap bF8 bF1
open bGP (aj0 Low buy bIM cfv)
theorem c0Z:bGQ.Net 132178 7 4514 5486 0 0 0 0 15486 2160385925:=bGQ.bGW 0x4001e3f0000004e202c01305c041a438b200c004c6d816c80fbc02400b8530baa034e6014005abd0baa00dd6004000ab70000011a2 (by decide+kernel)
theorem c00:bGQ.Net 132178 6 2310 0 3012 1666 0 0 16344 2160360000:=bGQ.bGW 0xc004bc280000124600c00475b8000013880040011468000009c4004000da600d040bc40040009c4000001388 (by decide+kernel)
theorem c01:bGQ.Net 132178 5 0 6814 1593 0 0 0 18407 2433011502:=bGQ.bGW 0x14008635c587c1f1d004001dba831c8000000400106b8353c063900400106b800000639 (by decide+kernel)
end aaa.adI.cdm.cds
end
section
open aaa.aap.bF8 (bG0 bH1)
namespace aaa.adI.cdm.cds
open aap bF8 bF1
open bGP (aj0 Low buy bIM cfv)
theorem c02:Info 0 9 4 13200000000000000 13200000000000000 13195541293 ⟨4,8,2,1,1,88268⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,180,3039822,32800,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem c1a:aj0 0 9 4 13200000000000000 0 1187658 1877546 0 0 ⟨10000,21298420540,15486,20366100000,0,0⟩:=
 (buy c02 (bH1 0x17bcff9802510f77d5113ecf0f5330000000000000000000015c2c1b49e807a0710027472e1b95aef658a00044c2dc38de86ae7af24788c4 (bG0 0x1970d4f400000051f7c000)) Kq)
theorem c04:bGP.af2.Valid 9 2 ⟨7,4514,5486,0,0,0,0,15486,2160460000⟩:=
 ⟨(c0Z.bH2 Dp),by decide,by decide,by decide⟩
theorem c07:bGX 0 9 4 13200000000000000 (131962*9) 1877546 2:=
 ((bGZ c04 c1a).done Dp Kq)
theorem c1b:aj0 0 9 4 13200000000000000 0 1187658 1877546 0 0 ⟨10000,23121783984,16344,20827080000,0,0⟩:=
 (buy c02 (bH1 0x1b8507d003e4171a8e7d2d5cc4a414000000000000000000021440a68799fef116403dc75156ef28a8e124007293046c61f1f2927667cc18 (bG0 0x1cb3e34000000061a54000)) Kq)
theorem c05:bGP.af2.Valid 9 3 ⟨6,2310,0,3012,1666,0,0,16344,2160460000⟩:=
 ⟨(c00.bH2 Dp),by decide,by decide,by decide⟩
theorem c08:bGX 0 9 4 13200000000000000 (131962*9) 1877546 3:=
 ((bGZ c05 c1b).done Dp Kq)
theorem c1c:aj0 0 9 4 13200000000000000 0 1187658 1877546 0 0 ⟨10000,28926133230,18407,22650817510,0,0⟩:=
 (buy c02 (bH1 0x15473734018fcc34b949dcce17afc8000000000000000000008b2b3d8bd8c150784028ae3ab881f01690280136b2c55356540673fb066c88 (bG0 0x16629ad00000004d530000)) Kq)
theorem c06:bGP.af2.Valid 9 4 ⟨5,0,6814,1593,0,0,0,18407,2433011502⟩:=
 ⟨c01,by decide,by decide,by decide⟩
theorem c09:bGX 0 9 4 13200000000000000 (131962*9) 1877546 4:=
 ((bGZ c06 c1c).done Dp Kq)
theorem c03:Low 0 9 4 13200000000000000 (131962*9) 1877546:=
 by
 apply pack Dp
 intro t hl hu
 change 2≤t at hl
 interval_cases t
 · exact c07
 · exact c08
 · exact c09
theorem ceR:bGc 9 4 13200:=
 by
 refine bIM (j:=1877546) Dp Dp Dp ?_ ?_
 · exact⟨by decide,by decide+kernel,[⟨19107,12323,19822,524,1878645,6759492510822456⟩,⟨15805,10228,16406,434,1880704,3188949942370499⟩,⟨10025,6477,10408,275,1884838,514940517265496⟩,⟨5410,3481,5616,148,1890247,43352624412103⟩,⟨4973,3190,5169,136,1902511,30855239448183⟩,⟨3102,2017,3233,85,1920785,4830306872898⟩,⟨1367,897,1404,35,1972603,187460785723⟩,⟨664,443,691,17,2099541,11121736283⟩,⟨835,587,887,21,2317588,33098103707⟩],by decide+kernel⟩
 exact⟨c03,by omega,by omega⟩
end aaa.adI.cdm.cds
end
section
namespace aaa.adI.cdm.cds
open aap bF8 bF1
open bGP (aj0 Low buy bIM cfv)
theorem cgb:bGQ.Net 132178 8 4514 5486 0 0 0 0 15486 2160385925:=bGQ.bGW 0x1400c59d012fc10af004001e3f0000004e202c01305c041a438b200c004c6d816c80fbc02400b8530baa034e6014005abd0baa00dd6004000ab70000011a2 (by decide+kernel)
theorem cgc:bGQ.Net 132178 7 2306 0 3028 1638 0 0 16304 2160360000:=bGQ.bGW 0x6c03547d830807c4200c004bef80000123a00c00475e8000013880040011478000009c4004000d9e00ccc0bd40040009c4000001388 (by decide+kernel)
theorem cgd:bGQ.Net 132178 6 0 5096 2264 376 0 0 18112 2394058330:=bGQ.bGW 0xc00562400000138800400164c0000008d800400164c00ec00700004000f1c02ac008d8004000f1c0000008d8 (by decide+kernel)
end aaa.adI.cdm.cds
end
section
open aaa.aap.bF8 (bG0 bH1)
namespace aaa.adI.cdm.cds
open aap bF8 bF1
open bGP (aj0 Low buy bIM cfv)
theorem cge:Info 0 10 4 13200000000000000 13200000000000000 13194928222 ⟨4,9,2,1,1,88298⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,225,3799777,32800,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem cgn:aj0 0 10 4 13200000000000000 0 1319620 1940998 0 0 ⟨10000,23345329048,15486,22526560000,0,0⟩:=
 (buy cge (bH1 0x18c6144602100108f8ddc078a8db14000000000000000000018f434fa794497817802d4f7e0970101e826f0044c2f5bc5e86ae7f3d07cc18 (bG0 0x83f8f02bdc119497e8d795fc40002a021ee8003)) Kq)
theorem cgh:bGP.af2.Valid 10 2 ⟨8,4514,5486,0,0,0,0,15486,2160460000⟩:=
 ⟨(cgb.bH2 Dp),by decide,by decide,by decide⟩
theorem cgk:bGX 0 10 4 13200000000000000 (131962*10) 1940998 2:=
 ((bGZ cgh cgn).done Dp Kq)
theorem cgo:aj0 0 10 4 13200000000000000 0 1319620 1940998 0 0 ⟨10000,25219792832,16304,22987540000,0,0⟩:=
 (buy cge (bH1 0x1b2bfaf802d743f453f156fc64333200000000000000000001f989566456312a7a403d251fec0c4472b5a1006eb304585e86ae8fd907cc18 (bG0 0xeea86b00b2211ef2498e5fd688000301265c4003)) Kq)
theorem cgi:bGP.af2.Valid 10 3 ⟨7,2306,0,3028,1638,0,0,16304,2160460000⟩:=
 ⟨(cgc.bH2 Dp),by decide,by decide,by decide⟩
theorem cgl:bGX 0 10 4 13200000000000000 (131962*10) 1940998 3:=
 ((bGZ cgi cgo).done Dp Kq)
theorem cgp:aj0 0 10 4 13200000000000000 0 1319620 1940998 0 0 ⟨10000,30715977472,18112,24850109980,0,0⟩:=
 (buy cge (bH1 0x1603891c01d370ae7787ca0a3b28220000000000000000000097b167e388d6165c402c0acabb2ae0fd92770138a2c9745382e877e4866c88 (bG0 0x173572a00000004fee8000)) Kq)
theorem cgj:bGP.af2.Valid 10 4 ⟨6,0,5096,2264,376,0,0,18112,2394058330⟩:=
 ⟨cgd,by decide,by decide,by decide⟩
theorem cgm:bGX 0 10 4 13200000000000000 (131962*10) 1940998 4:=
 ((bGZ cgj cgp).done Dp Kq)
theorem cgg:Low 0 10 4 13200000000000000 (131962*10) 1940998:=
 by
 apply pack Dp
 intro t hl hu
 change 2≤t at hl
 interval_cases t
 · exact cgk
 · exact cgl
 · exact cgm
theorem cdt:bGc 10 4 13200:=
 by
 refine bIM (j:=1940998) Dp Dp Dp ?_ ?_
 · exact⟨by decide,by decide+kernel,[⟨9697,6192,9933,246,1944469,449981125826159⟩,⟨5509,3543,5651,140,1955395,47684564451132⟩,⟨1933,1252,1986,49,1981546,736899306407⟩,⟨993,641,1024,25,2040817,51550546792⟩,⟨675,439,704,17,2144306,11470886876⟩,⟨625,421,656,15,2347087,9532503678⟩,⟨772,538,820,18,2495864,25111164410⟩],by decide+kernel⟩
 exact⟨cgg,by omega,by omega⟩
end aaa.adI.cdm.cds
end
section
namespace aaa.adI.cdm.cds
open aap bF8 bF1
open bGP (aj0 Low buy bIM cfv)
theorem chP:bGQ.Net 132178 9 4942 5058 0 0 0 0 15058 2127301175:=bGQ.bGW 0x20012c8c400001d6901400b263002441331004001d690000004e202c01265402a3c3a5e00400171b800e8065c02400b0cd09fe039ea01400583b09fe012da0040009e100000134e Kq
theorem chQ:bGQ.Net 132178 9 4514 5486 0 0 0 0 15486 2160385925:=bGQ.bGW 0x20012e6dc00001e3f01400c59d012fc10af004001e3f0000004e202c01305c041a438b200c004c6d816c80fbc02400b8530baa034e6014005abd0baa00dd6004000ab70000011a2 Kq
theorem chR:bGQ.Net 132178 9 4800 5200 0 0 0 0 15200 2138310223:=bGQ.bGW 0x40025a58000003b60040024f40019003ac004001db00000004e202c0129a80320039d000c0047ae0096011f80040013ec012c006400040011d0021c00370004000a280000012c0 Kq
theorem chS:bGQ.Net 132178 8 1671 0 1936 1703 918 0 16261 2149346458:=bGQ.bGW 0x7c04a060c42546f25024011a84412e028ff0040019884000005ef00c00468a400001388004001100c000009c4008001bea01a9c164c0040009c4000001388 Kq
theorem chT:bGQ.Net 132178 8 2382 0 2964 1690 0 0 16344 2160360000:=bGQ.bGW 0x7c04a2d1038b8709606c03567c837007b3e00c004be080000122e00c0047258000013880040011348000009c4004000dbe00d340b940040009c4000001388 Kq
theorem chU:bGQ.Net 132178 7 1084 3544 357 728 1310 0 16667 2203010726:=bGQ.bGW 0x4001f98c000004e200c0049dcc0000138800c00471a80ea8138900c003d57834101389004001046821600683004000b99800000fdd Kq
end aaa.adI.cdm.cds
end
section
open aaa.aap.bF8 (bG0 bH1)
namespace aaa.adI.cdm.cds
open aap bF8 bF1
open bGP (aj0 Low buy bIM cfv)
theorem chX:Info 0 11 4 13200000000000000 13200000000000000 13194315150 ⟨4,10,2,1,1,88331⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,275,4644172,32800,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem ch8:aj0 0 11 4 13200000000000000 0 1451582 1723288 0 0 ⟨10000,24545548268,15058,24388590575,0,0⟩:=
 (buy chX (bH1 0x20287708065fffd5cf3c740923f75400000000000000000004fc0f9aee1f97777e409529483d2519bf10c8004a24230ce636c4a38a2afc80 (bG0 0xd202bc96cf61660d8d1222182c0002c12b9c8003)) Kq)
theorem chZ:bGP.af2.Valid 11 2 ⟨9,4942,5058,0,0,0,0,15058,2127301175⟩:=
 ⟨chP,by decide,by decide,by decide⟩
theorem ch9:aj0 0 11 4 13200000000000000 1 1451582 1723288 132178 164993 ⟨10000,25392237556,15486,24687020000,2127301175,15058⟩:=
 (buy chX (bH1 0x11d19c1200e3130a9af09c6e38d54e0ebbb3b0dd1da7d7de800cfe7e26816cc2c6803bcda9a07b42d642ef626523b4a64b56da609285cc60 (bG0 0x13061a1c00000040628000)) Kq)
theorem ch0:bGP.af2.Valid 11 2 ⟨9,4514,5486,0,0,0,0,15486,2160460000⟩:=
 ⟨(chQ.bH2 Dp),by decide,by decide,by decide⟩
theorem cia:aj0 0 11 4 13200000000000000 0 1723289 1992618 0 0 ⟨10000,24826459200,15200,24487672007,0,0⟩:=
 (buy chX (bH1 0x1a54b89a024fd101e015138d22f7a200000000000000000001d396e6b95cb2b230002fd60536a2aeee519e0031c2ef9143826c865a67cc18 (bG0 0x73790328831922a0f5259d6382a0ac855e0b81dfd40002c116648006)) Kq)
theorem ch1:bGP.af2.Valid 11 2 ⟨9,4800,5200,0,0,0,0,15200,2138310223⟩:=
 ⟨chR,by decide,by decide,by decide⟩
theorem cib:aj0 0 11 4 13200000000000000 1 1723289 1992618 132178 163962 ⟨10000,25392237556,15486,24687020000,2138310223,15200⟩:=
 (buy chX (bH1 0x130a120c0105d54f3a5dcb256d7d9410b5875caf0985f20f0002ad538f574473e98044c902c79e30ad6ad5626053a6adc42390679b45646e (bG0 0x141dc47c00000045130000)) Kq)
theorem ch5:bGX 0 11 4 13200000000000000 (131962*11) 1992618 2:=
 (bGX.join (((bGZ chZ ch8).step (m:=164993) Kq ch0 ch9).done Dp Kq) (((bGZ ch1 cia).step (m:=163962) Kq ch0 cib).done Dp Kq))
private theorem chV:aj0 0 11 4 13200000000000000 0 1824288 1841120 0 0 ⟨10000,27226581662,16261,25059091664,0,0⟩:=
 buy chX (bH1 0x1f43659004b7c85e878dfe615c6ea0000000000000000000021a8bf779c307d64b00babd84ababd0da595801f193fdcdeea63aaa27491bc9 (bG0 0x19cf0072a401ff1808ef60282780b5440336440ea360431a01355e059bb01a33c07b570249500af1cc34db4101d884f6ce18b9907c6de2782f8ca3b340e1d14bf2668b192020ac971da800e3eb78cab2fdc0002c10790001c)) Kq
private theorem chW:aj0 0 11 4 13200000000000000 0 1841121 1857953 0 0 ⟨10000,27226581662,16261,25059091664,0,0⟩:=
 buy chX (bH1 0x1b51b9de027b706e1d5b135df131e800000000000000000001f05f3c193d627bb200423085f400771c4185008d930d09dcaa7091a827cc18 (bG0 0x38000e8003a00100003c00108004200110004600118004a00138004c00140005200158005600168005c00180006400188006a001b0006e001d00074001f0007e00208008800228009200250009c0028000a6002b000b2002e800c50031800d00036000e0003a800f4003f0010a004480120004b8013800518015a00598017800628019e006d001c60078801f80084802340093802707e1faa0000a4b82b260b5102f7a0c76834600dc2839e80f3c0402c10e78474e12d084f7f14fa058ae1773063421a4606f5a1d8207d2c213308cf8256b09efc2a390b3782fad8caa835d48e4ba3cb7901c24457121ae4ca91442c5590968b05edc98e4868451b3a2716d1d71679e21f6ca8128a10d286c9a23708a61000078d00a9fead0000241018dc07b)) Kq
theorem cic:aj0 0 11 4 13200000000000000 0 1451582 1992618 0 0 ⟨10000,27226581662,16261,25059091664,0,0⟩:=
 (aj0.bHP (k:=1723288) (buy chX (bH1 0x19a1ae18025574e04c0b446106ebec00000000000000000001b5232cb640dd5ac0c030863cf4416ce2a3470049b2f4a3d392f0849427cc18 (bG0 0x395cd71f8cc1271b6f8d927dec0002a1235b0003)) Kq) (aj0.bHP (k:=1790621) (buy chX (bH1 0x1adc696e02640f82bc876114ba706400000000000000000001e44f42f1f0f4b2dbc03b8b30dc8c80b33b3800703301e85ad1be8dd5a7cc18 (bG0 0x354400f970049b8015ff006a1c0206400a08c03281010318054eb01c91409ea654020dbf0c73a89b9482537358067d87ed1a32e0164e510a9abb340002c108988014)) Kq) (aj0.bHP (k:=1824287) (buy chX (bH1 0x1b507a320267f017d3ecf6a6bcaf3400000000000000000001fc1872c22bca511c403bdd4218a7d99b7ab60065d2ff2b58499c8fbba7cc18 (bG0 0x25c004d000a10014c002b40057000b900178003140064000d1001b40037c0075000f1001f00041400870011700248004b4009c0014b002a40059400b900181003280069400dd001cb003c0007e401080022b0048c009940140002a70058c00bbc018c00343006e400ea401ed0041d008ac0128402768053c00b36017e00333806da00eb601f9804438092c013da02af005d480cae01b9e03c68084481226028075b782940a8a8ba16b6e30ed0698c8e3a61ebbe425888f68935b029d625a4c8c2fa9a42e389427990104eba2e0c4a73a9e3514f39ac2685cadec15119155b3b446a01ed7ae2000da990a502bbc00026101ea8062)) Kq) (aj0.bHP (k:=1857953) ((aj0.bHP chV chW)) (aj0.bHP (k:=1891620) (buy chX (bH1 0x1b583c2202d4fb496e03e57526daf0000000000000000000014775e8e21233d098406659a2b46dec3e499801929366895f99e094de87cc18 (bG0 0xc21dc20cb605b7d51090c2323e48a112aa263c97ce255cdbbfe048fc878bb064980002e1108a800a)) Kq) (aj0.bHP (k:=1925286) (buy chX (bH1 0x1bb22318034de496860a939bef5af0000000000000000000015535f83d9b12345c0069804e9e86fba463ab01929368e95e524a96dca7cc18 (bG0 0xbcbc564798de11e8e5c8f41b234000301283b0003)) Kq) (buy chX (bH1 0x1c046e1202e29a59ac24dea000afc000000000000000000001cbc229697525eebd005868baae28ff50366300efa3336dddbc8097d4a7cc18 (bG0 0x7680045c002962119786151c18dfc0f1420940585c0903a1502543d18591103994b09847a8c656674bd3e8eabba1c614201869c08b1b47e80002a00933c014)) Kq)))))))
theorem ch2:bGP.af2.Valid 11 3 ⟨8,1671,0,1936,1703,918,0,16261,2149346458⟩:=
 ⟨chS,by decide,by decide,by decide⟩
theorem cid:aj0 0 11 4 13200000000000000 1 1451582 1992618 132178 161210 ⟨10000,27423544080,16344,25148000000,2149346458,16261⟩:=
 (buy chX (bH1 0x11cf19a600dfff7823d4d5271de67413d41ae1c2ca915c5a000fa37922828505554046a94d3313570ce0b6824ee3f9d9c9b3d8609285b882 (bG0 0x12fc9e9800000040628000)) Kq)
theorem ch3:bGP.af2.Valid 11 3 ⟨8,2382,0,2964,1690,0,0,16344,2160460000⟩:=
 ⟨(chT.bH2 Dp),by decide,by decide,by decide⟩
theorem ch6:bGX 0 11 4 13200000000000000 (131962*11) 1992618 3:=
 (((bGZ ch2 cic).step (m:=161210) Kq ch3 cid).done Dp Kq)
theorem cie:aj0 0 11 4 13200000000000000 0 1451582 1992618 0 0 ⟨10000,29531572514,16667,25906835082,0,0⟩:=
 (buy chX (bH1 0x2a0f1a761495e6a3bdab30151ee93200000000000000000009d51835e5c5239b0b40f99d7ae81fd05084be00506426b25b0a50d9e6eafc80 (bG0 0x2d0e988400000091458000)) Kq)
theorem ch4:bGP.af2.Valid 11 4 ⟨7,1084,3544,357,728,1310,0,16667,2203010726⟩:=
 ⟨chU,by decide,by decide,by decide⟩
theorem ch7:bGX 0 11 4 13200000000000000 (131962*11) 1992618 4:=
 ((bGZ ch4 cie).done Dp Kq)
theorem chY:Low 0 11 4 13200000000000000 (131962*11) 1992618:=
 by
 apply pack Dp
 intro t hl hu
 change 2≤t at hl
 interval_cases t
 · exact ch5
 · exact ch6
 · exact ch7
theorem cdy:bGc 11 4 13200:=
 by
 refine bIM (j:=1992618) Dp Dp Dp ?_ ?_
 · exact⟨by decide,by decide+kernel,[⟨11104,7086,11449,281,1997054,788148613144825⟩,⟨4521,2871,4661,114,2007054,21469678323444⟩,⟨1994,1263,2057,50,2030435,811356799028⟩,⟨1083,685,1121,27,2080952,71135171501⟩,⟨969,632,1000,23,2199492,49972384880⟩,⟨679,457,716,16,2427308,13624704386⟩,⟨498,353,530,11,2674140,4698862251⟩],by decide+kernel⟩
 exact⟨chY,by omega,by omega⟩
end aaa.adI.cdm.cds
end
section
namespace aaa.adI.cdm.cds
open aap bF8 bF1
open bGP (aj0 Low buy bIM cfv)
theorem cjO:bGQ.Net 132178 10 6824 3176 0 0 0 0 14850 2013339490:=bGQ.bGW 0x400258080000033900c006f620000009c4004001f980000003e800c005aa8000000c68004001a4b8000004e200c003f04000001388024008fb802a404ff8014004d3402a4028e80040009c4000001388 Kq
theorem cjP:bGQ.Net 132178 10 6123 3877 0 0 0 0 14694 2053764717:=bGQ.bGW 0xc0075c800000099100c00737d8000009c40040020f68000003e800800376700000099100c004f53800000f2500c004111c000013880040011568099007f901400514f8561020b10040009c4000001388 Kq
theorem cjQ:bGQ.Net 132178 10 4514 5486 0 0 0 0 15486 2160385925:=bGQ.bGW 0xc0080c88000009c4020012e6dc00001e3f01400c59d012fc10af004001e3f0000004e202c01305c041a438b200c004c6d816c80fbc02400b8530baa034e6014005abd0baa00dd6004000ab70000011a2 Kq
theorem cjR:bGQ.Net 132178 10 5085 4915 0 0 0 0 14915 2116254874:=bGQ.bGW 0x4802ead2400003a430400257d6c00003a430040022fd8000003e8030015f90000003a430580245f4044d475da00c00441c40000138800c003a188325013dd00400117a81e30041b0040009c4000001388 Kq
theorem cjS:bGQ.Net 132178 9 2925 0 2775 1525 0 0 15825 2127292334:=bGQ.bGW 0x400261600190039d0580333f2429044fc906c033123822607e7700c004f204000010cc00c00458e4000013880040010acc000009c4008001c39017d415ae0040009c4000001388 Kq
theorem cjT:bGQ.Net 132178 9 2382 0 2964 1690 0 0 16344 2160360000:=bGQ.bGW 0x1800e7a680974160507c04a2d1038b8709606c03567c837007b3e00c004be080000122e00c0047258000013880040011348000009c4004000dbe00d340b940040009c4000001388 Kq
theorem cjU:bGQ.Net 132178 8 1424 2399 940 1024 1091 0 16478 2178066683:=bGQ.bGW 0x1400ae2a80000154e004001ef24000004e20140079b600000202f00400166740000071a00c0038b8c1d5017cd008001f210357c0fde004000aa70000011c2 Kq
end aaa.adI.cdm.cds
end
section
open aaa.aap.bF8 (bG0 bH1)
namespace aaa.adI.cdm.cds
open aap bF8 bF1
open bGP (aj0 Low buy bIM cfv)
theorem cjV:Info 0 12 4 13200000000000000 13200000000000000 13193702079 ⟨4,11,2,1,1,88368⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,330,5573006,32800,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem cj7:aj0 0 12 4 13200000000000000 0 1583544 1818645 0 0 ⟨10000,25219258288,14850,25376274900,0,0⟩:=
 (buy cjV (bH1 0x20b551dc070465580cc08eff8a5c6c000000000000000000052253bfbd91698766809b86ce228e007e3ce3004e54270765ebcca5dc4afc80 (bG0 0xe36b4d91f6c169df7b12a4a86c0002c12c3b0003)) Kq)
theorem cjX:bGP.af2.Valid 12 2 ⟨10,6824,3176,0,0,0,0,14850,2013339490⟩:=
 ⟨cjO,by decide,by decide,by decide⟩
theorem cj8:aj0 0 12 4 13200000000000000 1 1583544 1818645 132178 173127 ⟨10000,25339346960,14694,25780527170,2013339490,14850⟩:=
 (buy cjV (bH1 0x168833cc018746cb1b4a4faed11bd40228b342a6682b6617813936071e6f620744c02dc353fb8aca3f612d30643310f6dca484754547cc18 (bG0 0x145380385f80a29201ece6063b48b0ae44bbf736dfc756d5e5403254288aabbc200002e10d07c00a)) Kq)
theorem cjY:bGP.af2.Valid 12 2 ⟨10,6123,3877,0,0,0,0,14694,2053764717⟩:=
 ⟨cjP,by decide,by decide,by decide⟩
theorem cj9:aj0 0 12 4 13200000000000000 1 1583544 1818645 132178 170811 ⟨10000,27439146064,15486,26847480000,2053764717,14694⟩:=
 (aj0.b4F (k:=151494) (buy cjV (bH1 0x138f046c01606dd1d296a8c0a1d52a0c383e0e70f0a4399a801003331135f141cf00484576af0621447a7a3a9ca3be4ad0d18869ce868a1f (bG0 0x14fa9c1c000000468a8000)) Kq) (buy cjV (bH1 0x1208af5a00fe9a5332ee83c44709c6117e7e8cc476231bcc0001beb818ad2b0d4780484d0def86f9d0ef04629403fc1b4bb60461848606f8 (bG0 0x135d0c0000000041040000)) Kq))
theorem cjZ:bGP.af2.Valid 12 2 ⟨10,4514,5486,0,0,0,0,15486,2160460000⟩:=
 ⟨(cjQ.bH2 Dp),by decide,by decide,by decide⟩
theorem cka:aj0 0 12 4 13200000000000000 0 1818646 2055154 0 0 ⟨10000,26234093960,14915,26405428740,0,0⟩:=
 (buy cjV (bH1 0x16ec0446014b7a74cd28fdde750d1600000000000000000000f98c5a02167a0c60401a2079d306d51bd8570032927743bb24ea758866828b (bG0 0x1ccb804f6100e34002aa9a0886201da6b07440c220e9f5e8cc80522e4008b05af00002e10d0f400a)) Kq)
theorem cj0:bGP.af2.Valid 12 2 ⟨10,5085,4915,0,0,0,0,14915,2116254874⟩:=
 ⟨cjR,by decide,by decide,by decide⟩
theorem ckb:aj0 0 12 4 13200000000000000 1 1818646 2055154 132178 166048 ⟨10000,27439146064,15486,26847480000,2116254874,14915⟩:=
 (buy cjV (bH1 0x15f6a71801dad6c0ff949da6f745aa17c80827b03c8927f000011cf0896f8ec9c7006dd5636ac976d4d4c352b363ff20c79cbc7785c606f8 (bG0 0x173456980000004faf8000)) Kq)
theorem cj4:bGX 0 12 4 13200000000000000 (131962*12) 2055154 2:=
 (bGX.join ((((bGZ cjX cj7).step (m:=173127) Kq cjY cj8).step (m:=170811) Kq cjZ cj9).done Dp Kq) (((bGZ cj0 cka).step (m:=166048) Kq cjZ ckb).done Dp Kq))
theorem ckc:aj0 0 12 4 13200000000000000 0 1583544 2055154 0 0 ⟨10000,28482259800,15825,27009951006,0,0⟩:=
 (buy cjV (bH1 0x1a89d128025e0a010a16177b4b197400000000000000000001d508551c71d9f893c03603dc5bbf060b1bf50052e2fc50567dc88934e7cc18 (bG0 0x64c001d77008af80296100c71803ca1012b5005dd501dee809c1203420c11ed6066464261a80f023fed1c4a353ee65b7cc64694014b57a0aada2080002c10850c014)) Kq)
theorem cj1:bGP.af2.Valid 12 3 ⟨9,2925,0,2775,1525,0,0,15825,2127292334⟩:=
 ⟨cjS,by decide,by decide,by decide⟩
theorem ckd:aj0 0 12 4 13200000000000000 1 1583544 2055154 132178 163403 ⟨10000,29583861312,16344,27308460000,2127292334,15825⟩:=
 (buy cjV (bH1 0x1367f0d80140deb8cf4fc52eab5a9c10430156470cf49be5802bccb6c9cfa82dc9c047b1c3ff4054b9e1a76207f3a9734bb60469284606f8 (bG0 0x14ba43d8000000461bc000)) Kq)
theorem cj2:bGP.af2.Valid 12 3 ⟨9,2382,0,2964,1690,0,0,16344,2160460000⟩:=
 ⟨(cjT.bH2 Dp),by decide,by decide,by decide⟩
theorem cj5:bGX 0 12 4 13200000000000000 (131962*12) 2055154 3:=
 (((bGZ cj1 ckc).step (m:=163403) Kq cj2 ckd).done Dp Kq)
theorem cke:aj0 0 12 4 13200000000000000 0 1583544 2055154 0 0 ⟨10000,31226399056,16478,27910293464,0,0⟩:=
 (buy cjV (bH1 0x2a109f5215e4cf02cf089763f4f04200000000000000000009e9f3b52bb22b58858107d0bd736c4d07072e005db43a40622c26d9a10b2225 (bG0 0x2d20aef400000091170000)) Kq)
theorem cj3:bGP.af2.Valid 12 4 ⟨8,1424,2399,940,1024,1091,0,16478,2178066683⟩:=
 ⟨cjU,by decide,by decide,by decide⟩
theorem cj6:bGX 0 12 4 13200000000000000 (131962*12) 2055154 4:=
 ((bGZ cj3 cke).done Dp Kq)
theorem cjW:Low 0 12 4 13200000000000000 (131962*12) 2055154:=
 by
 apply pack Dp
 intro t hl hu
 change 2≤t at hl
 interval_cases t
 · exact cj4
 · exact cj5
 · exact cj6
theorem cdD:bGc 12 4 13200:=
 by
 refine bIM (j:=2055154) Dp Dp Dp ?_ ?_
 · exact⟨by decide,by decide+kernel,[⟨13351,8419,13861,336,2058115,1642983856211690⟩,⟨10156,6440,10555,256,2064084,557510948563137⟩,⟨3542,2246,3682,89,2075303,8264512152882⟩,⟨3146,1992,3276,79,2094133,5151013195083⟩,⟨1360,869,1396,32,2147160,184894314728⟩,⟨606,384,626,14,2278408,7329028143⟩,⟨1172,789,1240,27,2499509,124676636374⟩,⟨7626,5586,8500,180,2825355,300316513188856⟩,⟨12242,9098,9079,0,2852416,2074518747289905⟩],by decide+kernel⟩
 exact⟨cjW,by omega,by omega⟩
end aaa.adI.cdm.cds
end
section
namespace aaa.adI.cdm.cds
open aap bF8 bF1
open bGP (aj0 Low buy bIM cfv)
theorem clG:bGQ.Net 132178 11 7079 2921 0 0 0 0 14907 1998641347:=bGQ.bGW 0x1c0125d780000138801800dd2b80000136900c006de38000009c4004001f2c4000003e8004001f2c4000003e8004001a0bc000004e200c003e44c00001388024008b3c81a5052f5014004bb581a502be50040009c4000001388 Kq
theorem clH:bGQ.Net 132178 11 6824 3176 0 0 0 0 14850 2013339490:=bGQ.bGW 0x1c01295400000138800400258080000033900c006f620000009c4004001f980000003e800c005aa8000000c68004001a4b8000004e200c003f04000001388024008fb802a404ff8014004d3402a4028e80040009c4000001388 Kq
theorem clI:bGQ.Net 132178 11 6633 3367 0 0 0 0 14807 2024357585:=bGQ.bGW 0x1c012bf080000138804802abae8000039d700c0070808000009c4004001ff78000003e800c00574c800000d27004001a7b4000004e200c003f9340000138803800e4ca8544c78e9014004e528363026ab0040009c4000001388 Kq
theorem clJ:bGQ.Net 132178 11 4514 5486 0 0 0 0 15486 2160385925:=bGQ.bGW 0xfc0b6dc781498bbb800c0080c88000009c4020012e6dc00001e3f01400c59d012fc10af004001e3f0000004e202c01305c041a438b200c004c6d816c80fbc02400b8530baa034e6014005abd0baa00dd6004000ab70000011a2 Kq
theorem clK:bGQ.Net 132178 11 5357 4643 0 0 0 0 14643 2097897044:=bGQ.bGW 0x1c0144b5c000013880080052e440000065b040025572c000039330040022758000003e80100075300000013110580239340271477fa00c00435040000138802400a981885f03ec70140055cc885f017b70040009c4000001388 Kq
theorem clL:bGQ.Net 132178 10 3897 0 2384 1335 0 0 15054 2075820067:=bGQ.bGW 0x1880ffadb873d12e1f04802e26f0195437e00580304aa41a2c520304001c3278004c4d5b004001beec000004e200c0042b540000138800c003089407401bf0008001dc0014dc12a00040009c4000001388 Kq
theorem clM:bGQ.Net 132178 10 2415 0 2942 1701 0 0 16344 2160360000:=bGQ.bGW 0x9006995384ad4686503001cfc0813c42be907c04a38683b4c703306c03563d438607b0700c004bee40000122300c00470cc0000138800400112c4000009c4008001b9201a9416fc0040009c4000001388 Kq
theorem clN:bGQ.Net 132178 9 2627 1567 2278 1250 0 0 16345 2160449410:=bGQ.bGW 0x20012f50806041e0a02c019ba4c09c42981004001e7c8000004e2008003034c00000cc500c0045afc000013e70040011d5404a008e6008001e2a02c0411cc0040009f3800001329 Kq
end aaa.adI.cdm.cds
end
section
open aaa.aap.bF8 (bG0 bH1)
namespace aaa.adI.cdm.cds
open aap bF8 bF1
open bGP (aj0 Low buy bIM cfv)
theorem clO:Info 0 13 4 13200000000000000 13200000000000000 13193089007 ⟨4,12,2,1,1,88408⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,389,6586279,32800,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem cl1:aj0 0 13 4 13200000000000000 0 1715506 1915707 0 0 ⟨10000,27146352046,14907,27227934817,0,0⟩:=
 (buy clO (bH1 0x222eb3b60837946b7a95c0cad052c200000000000000000005d6880b2d909a8c38c0ac3b95c6fe4c52fcdd0059742b5c5fd8ceaf10cafc80 (bG0 0xc192f79099181f98912c969ac0002a02eaf8003)) Kq)
theorem clQ:bGP.af2.Valid 13 2 ⟨11,7079,2921,0,0,0,0,14907,1998641347⟩:=
 ⟨clG,by decide,by decide,by decide⟩
theorem cl2:aj0 0 13 4 13200000000000000 1 1715506 1915707 132178 173956 ⟨10000,27182101588,14850,27389614390,1998641347,14907⟩:=
 (buy clO (bH1 0x17f52a4801ebec84e0ebefc3ac3038019483d387e14f194f016dda89d4153c77e7c0315fa5430021d349b8205e930a615200887c9787cc18 (bG0 0x4519c07a7900f876521e046f2e9aa06fecf00b90e62800030114c40006)) Kq)
theorem clR:bGP.af2.Valid 13 2 ⟨11,6824,3176,0,0,0,0,14850,2013339490⟩:=
 ⟨clH,by decide,by decide,by decide⟩
theorem cl3:aj0 0 13 4 13200000000000000 1 1715506 1915707 132178 173127 ⟨10000,27208353094,14807,27510813435,2013339490,14850⟩:=
 (buy clO (bH1 0x176c6ad201b7d448987d97454cd03e03395fcf957691e6e38150e6a800aa010c6e003653fd721e5bb42af130813321bc5fe0687af247cc18 (bG0 0x11bc01340015240171c0198001c1401f24022880269402b2803084036dc03e400471c051bc05e5806dfc080fadd1c5a77bc859009a864b37c4d14d0f51cd1fc5d527118e575d3cb2232967a9c6d723334077894b7cecc20050ea60b07e4d000028104504024)) Kq)
theorem clS:bGP.af2.Valid 13 2 ⟨11,6633,3367,0,0,0,0,14807,2024357585⟩:=
 ⟨clI,by decide,by decide,by decide⟩
theorem cl4:aj0 0 13 4 13200000000000000 1 1715506 1915707 132178 172502 ⟨10000,29486054572,15486,29007940000,2024357585,14807⟩:=
 (aj0.bHP (k:=1817010) (aj0.b4F (k:=152340) (buy clO (bH1 0x10dd284200833a32c52b088de6774604c561d45405d371ee800000000000000000002485d44df74b18a7712a472312d745075a5b0cc58236 (bG0 0x14beb06f5b0267280dbabc5194e1faa70cda9f561bea368a202691f5886714240002c00a1e000a)) Kq) (buy clO (bH1 0x10dd284200c35a3e550f03d44dc6ec092801389115064ede800076be2ef1e21ac5402dfea4c4eccd508b584a472363abc5075a5b0cc58236 (bG0 0x122d3fc00000003cb40000)) Kq)) (aj0.b4F (k:=152340) (buy clO (bH1 0x1165ceec009acfaa9b038eecbe1ff804d792c4f8b67e4d5a0000000000000000000025f4a5300e884445292a2792fcf2bf9ef65e3a655432 (bG0 0x49c9675bccc0aaa9ad0a3d86ac0002c019210003)) Kq) (buy clO (bH1 0x1165ceec00d1f24d46cccdb4533694082987f782045167b0000000000000000000002d6fae3a55af821f1a42279338b9bf9ef65e3a655432 (bG0 0x129afd800000003ed28000)) Kq)))
theorem clT:bGP.af2.Valid 13 2 ⟨11,4514,5486,0,0,0,0,15486,2160460000⟩:=
 ⟨(clJ.bH2 Dp),by decide,by decide,by decide⟩
theorem cl5:aj0 0 13 4 13200000000000000 0 1915708 2117101 0 0 ⟨10000,27595541086,14643,28319747484,0,0⟩:=
 (buy clO (bH1 0x17c246a401b49cf4b5373949a5a3b6000000000000000000011757416d24bbe9ec801e3cdd8ff834314a63003d72883cbeec8a7a4726a400 (bG0 0x3bcddf5747a10efa110cd1557c0002a1209bc003)) Kq)
theorem clU:bGP.af2.Valid 13 2 ⟨11,5357,4643,0,0,0,0,14643,2097897044⟩:=
 ⟨clK,by decide,by decide,by decide⟩
theorem cl6:aj0 0 13 4 13200000000000000 1 1915708 2117101 132178 167931 ⟨10000,29486054572,15486,29007940000,2097897044,14643⟩:=
 (buy clO (bH1 0x15af99f601c78e0def756d2adb0e9c12d92fdd583a971c808000a611b7c6d164f80060413b62e899dc8b9c4a7543b96a436bc875ec25d2ed (bG0 0x16f4e2b40000004e9e4000)) Kq)
theorem clY:bGX 0 13 4 13200000000000000 (131962*13) 2117101 2:=
 (bGX.join (((((bGZ clQ cl1).step (m:=173956) Kq clR cl2).step (m:=173127) Kq clS cl3).step (m:=172502) Kq clT cl4).done Dp Kq) (((bGZ clU cl5).step (m:=167931) Kq clT cl6).done Dp Kq))
theorem cl7:aj0 0 13 4 13200000000000000 0 1715506 2117101 0 0 ⟨10000,28792239564,15054,28622520670,0,0⟩:=
 (buy clO (bH1 0x222f31680837e1f79dea742652fe8c00000000000000000005d785ffe996353dbcc0ac68b8b4f9a6865c7b0059642bcc5fd8ceaf10cafc80 (bG0 0xc1d1f79790181f40e12caade80002a02eaf8003)) Kq)
theorem clV:bGP.af2.Valid 13 3 ⟨10,3897,0,2384,1335,0,0,15054,2075820067⟩:=
 ⟨clL,by decide,by decide,by decide⟩
theorem cl8:aj0 0 13 4 13200000000000000 1 1715506 2117101 132178 168422 ⟨10000,31735527792,16344,29468920000,2075820067,15054⟩:=
 (buy clO (bH1 0x1566743601d8c6fbfc46de198d5d580de2b9fe168175cdf3805b8398c5ce49b12f404f3718f3bdccea7ce049c733821ccc69b273fb066c88 (bG0 0x16d95e200000004d530000)) Kq)
theorem clW:bGP.af2.Valid 13 3 ⟨10,2415,0,2942,1701,0,0,16344,2160460000⟩:=
 ⟨(clM.bH2 Dp),by decide,by decide,by decide⟩
theorem clZ:bGX 0 13 4 13200000000000000 (131962*13) 2117101 3:=
 (((bGZ clV cl7).step (m:=168422) Kq clW cl8).done Dp Kq)
theorem cl9:aj0 0 13 4 13200000000000000 0 1715506 2117101 0 0 ⟨10000,33017557402,16345,29929900000,0,0⟩:=
 (buy clO (bH1 0x2b2eee2217c222f6eec0f5b3e08c0c0000000000000000000a7aaac47538374f2b40fc815b6995d9aaff320037d42ceec34b6cdb768b2225 (bG0 0x2f25c84c00000092500000)) Kq)
theorem clX:bGP.af2.Valid 13 4 ⟨9,2627,1567,2278,1250,0,0,16345,2160460000⟩:=
 ⟨(clN.bH2 Dp),by decide,by decide,by decide⟩
theorem cl0:bGX 0 13 4 13200000000000000 (131962*13) 2117101 4:=
 ((bGZ clX cl9).done Dp Kq)
theorem clP:Low 0 13 4 13200000000000000 (131962*13) 2117101:=
 by
 apply pack Dp
 intro t hl hu
 change 2≤t at hl
 interval_cases t
 · exact clY
 · exact clZ
 · exact cl0
theorem cdI:bGc 13 4 13200:=
 by
 refine bIM (j:=2117101) Dp Dp Dp ?_ ?_
 · exact⟨by decide,by decide+kernel,[⟨9283,5811,9529,218,2121677,386417378653916⟩,⟨4307,2703,4424,101,2136134,18040662341292⟩,⟨1498,954,1542,35,2177703,274027539102⟩,⟨904,574,936,21,2261821,36697279404⟩,⟨503,328,521,11,2469860,3869487746⟩,⟨1720,1218,1880,39,2819851,709694293201⟩,⟨927,669,1005,19,3030692,65643722994⟩],by decide+kernel⟩
 exact⟨clP,by omega,by omega⟩
end aaa.adI.cdm.cds
end
section
namespace aaa.adI.cdm.cds
open aap bF8 bF1
open bGP (aj0 Low buy bIM cfv)
theorem cph:bGQ.Net 132178 12 7079 2921 0 0 0 0 14907 1998641347:=bGQ.bGW 0x4002f3580000027101c0125d780000138801800dd2b80000136900c006de38000009c4004001f2c4000003e8004001f2c4000003e8004001a0bc000004e200c003e44c00001388024008b3c81a5052f5014004bb581a502be50040009c4000001388 Kq
theorem cpi:bGQ.Net 132178 12 6888 3112 0 0 0 0 14864 2009654019:=bGQ.bGW 0x4002f9500000027101c012874000001388024015014000001d0800c006f020000009c4004001f780000003e800c005bc8000000c28004001a3b8000004e200c003ed4000001388004000fd80044008f8014004cd40264029a80040009c4000001388 Kq
theorem cpj:bGQ.Net 132178 12 4514 5486 0 0 0 0 15486 2160385925:=bGQ.bGW 0x2c0226ac000001e3f0fc0b6dc781498bbb800c0080c88000009c4020012e6dc00001e3f01400c59d012fc10af004001e3f0000004e202c01305c041a438b200c004c6d816c80fbc02400b8530baa034e6014005abd0baa00dd6004000ab70000011a2 Kq
theorem cpk:bGQ.Net 132178 11 4654 0 2002 1342 0 0 14686 2042737043:=bGQ.bGW 0x1c0138b80000013880e80965cdc49fcae931040a468205f60c5ae02c01766dc0d5c28f701800a688800001caf004001b318000004e200c00407d80000138801c00733082a043bed004000f9f00a7c07d20040009c4000001388 Kq
theorem cpl:bGQ.Net 132178 11 2544 0 2856 1744 0 0 16344 2160360000:=bGQ.bGW 0x2041811d8121a173f802401a5a38123419f900c007461005c80ada07c04a64c045606eb006c03554603dc07a3000c004c240000011f800c0046ac00000138800400110c0000009c4004000df400da00b280040009c4000001388 Kq
theorem cpm:bGQ.Net 132178 10 2883 2588 1767 995 0 0 16345 2160449410:=bGQ.bGW 0x34023d9340610296f0040024ee4000003e80040022e140000042e004001e7c4000004e2008003034400000cc500c004353c00c414b500c003abcc2dd014b5008002029037fc0dce004000a7300000122a Kq
end aaa.adI.cdm.cds
end
section
open aaa.aap.bF8 (bG0 bH1)
namespace aaa.adI.cdm.cds
open aap bF8 bF1
open bGP (aj0 Low buy bIM cfv)
theorem cpn:Info 0 14 4 13200000000000000 13200000000000000 13192475936 ⟨4,13,2,1,1,88451⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,454,7683993,32800,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem cpy:aj0 0 14 4 13200000000000000 0 1847468 2167617 0 0 ⟨10000,29116729492,14907,29226576164,0,0⟩:=
 (buy cpn (bH1 0x1982ef6e02920cf17dc7b4c2e55a8a00000000000000000001ac267ff34d6c6861c0324c263b65b826aeb1004c72fc7a45ddb68387c7cc18 (bG0 0x7cd5f0d2a912317150db3ba180002a023138003)) Kq)
theorem cpp:bGP.af2.Valid 14 2 ⟨12,7079,2921,0,0,0,0,14907,1998641347⟩:=
 ⟨cph,by decide,by decide,by decide⟩
theorem cpz:aj0 0 14 4 13200000000000000 1 1847468 2167617 132178 173956 ⟨10000,29137297344,14864,29358728228,1998641347,14907⟩:=
 (buy cpn (bH1 0x14b45fa60117657829a8a202ef98c4010194a7d8f472c2eb80bc5b3abe8b6d5728c01ae2cf795d1341445a205b228c25c2a7b86c53466c88 (bG0 0x325180b2f382d9d0cb8bf7fd357a06126b88a13b6bc0002e1120e0006)) Kq)
theorem cpq:bGP.af2.Valid 14 2 ⟨12,6888,3112,0,0,0,0,14864,2009654019⟩:=
 ⟨cpi,by decide,by decide,by decide⟩
theorem cpA:aj0 0 14 4 13200000000000000 1 1847468 2167617 132178 173336 ⟨10000,31532963080,15486,31168400000,2009654019,14864⟩:=
 (aj0.bHP (k:=1928773) (aj0.b4F (k:=152757) (buy cpn (bH1 0x14195fe80100cc5c1f815aa9bfab6c06e548c89c2bc600788000067ff9ea97452d0041c781d9785e52d57d22782369024a92ae6c97a63b03 (bG0 0x2cbec0cee403c3a411a8505380018e89078024248500b3ecc3815811b9445ad991d83f09b7e133b2cd140385b6e55d86599168fa00e6f5c898d3cec0002c10694c014)) Kq) (buy cpn (bH1 0x14a10f1801ac73eaab08078b01641c0da08b1e497157817d000016890c21f5e4b04053abe36dd65f8b1cb23a80b3b087c999d06f94663b03 (bG0 0x1622e53c0000004a63c000)) Kq)) (aj0.bHP (k:=2007054) (aj0.b4F (k:=152757) (buy cpn (bH1 0x14c04bac0171630eed9252ee413592079a84ff270cf8e3e38000000000000000000048a4137648b8d06ca12280b375ae48a0f2704be63b03 (bG0 0x184dc2d905b966400000031e98001)) Kq) (buy cpn (bH1 0x1506649401c78d51676f05c48339e80e8fc5feb2a166b85d8000000000000000000059ac9e3865e43e708d3a8943be39c8a0f271d1e63b03 (bG0 0x168303ac0000004be24000)) Kq)) (aj0.bHP (k:=2085336) (buy cpn (bH1 0x15b6cab0019f162063a7732c867d4c05f49610631c5e27a6800000000000000000004b7762d9a7ca6640131a5e03522f45468a75cb2606f8 (bG0 0x219bb9f990e24b48000021345ac001)) Kq) (buy cpn (bH1 0x15b6cab001ecc649d794922f5c23d403f864d93e0cf19a6a0000000000000000000049499b6f57045ebd27125e034816c5468a75cb2606f8 (bG0 0x1720c85c0000004e884000)) Kq))))
theorem cpr:bGP.af2.Valid 14 2 ⟨12,4514,5486,0,0,0,0,15486,2160460000⟩:=
 ⟨(cpj.bH2 Dp),by decide,by decide,by decide⟩
theorem cpv:bGX 0 14 4 13200000000000000 (131962*14) 2167617 2:=
 ((((bGZ cpp cpy).step (m:=173956) Kq cpq cpz).step (m:=173336) Kq cpr cpA).done Dp Kq)
theorem cpB:aj0 0 14 4 13200000000000000 0 1847468 2167617 0 0 ⟨10000,29806154120,14686,30334427473,0,0⟩:=
 (buy cpn (bH1 0x1979b0de024a24558a00846a5f33dc00000000000000000001ab5204b9023c9959403275e5d51729a5ea13004df2fd0f45ddb68387c7cc18 (bG0 0x1ba1c0262c4036cec0529ec084ba80e88641ccb955418ce64a0ce03e5b9c0ab9bd200003010e9d400a)) Kq)
theorem cps:bGP.af2.Valid 14 3 ⟨11,4654,0,2002,1342,0,0,14686,2042737043⟩:=
 ⟨cpk,by decide,by decide,by decide⟩
theorem cpC:aj0 0 14 4 13200000000000000 1 1847468 2167617 132178 171583 ⟨10000,33862028448,16344,31629380000,2042737043,14686⟩:=
 (aj0.bHP (k:=2007054) (buy cpn (bH1 0x147498c601922d551458e571a659fe08dbf3e47cc1193dac800000000000000000004661453d94d60d84342a6f936eea442ff66ed6e5f251 (bG0 0x15d9d88800000049e58000)) Kq) (buy cpn (bH1 0x156b84a401d2aea7e7f9c27172484c07b26c4ad6ca94f94f000134f85f8e427422c04caf2f4ea0dd74a09f2255c3602bc42ff6743445f251 (bG0 0x16cfdc980000004d790000)) Kq))
theorem cpt:bGP.af2.Valid 14 3 ⟨11,2544,0,2856,1744,0,0,16344,2160460000⟩:=
 ⟨(cpl.bH2 Dp),by decide,by decide,by decide⟩
theorem cpw:bGX 0 14 4 13200000000000000 (131962*14) 2167617 3:=
 (((bGZ cps cpB).step (m:=171583) Kq cpt cpC).done Dp Kq)
theorem cpD:aj0 0 14 4 13200000000000000 0 1847468 2167617 0 0 ⟨10000,35177744668,16345,32090360000,0,0⟩:=
 (buy cpn (bH1 0x291ea08a155a6c42f549b22e76766a00000000000000000008efff6749674d190f80f72be614d19aaeded40059d42cc25b0a50d28d4afc80 (bG0 0x2c91916c0000008c5f0000)) Kq)
theorem cpu:bGP.af2.Valid 14 4 ⟨10,2883,2588,1767,995,0,0,16345,2160460000⟩:=
 ⟨(cpm.bH2 Dp),by decide,by decide,by decide⟩
theorem cpx:bGX 0 14 4 13200000000000000 (131962*14) 2167617 4:=
 ((bGZ cpu cpD).done Dp Kq)
theorem cpo:Low 0 14 4 13200000000000000 (131962*14) 2167617:=
 by
 apply pack Dp
 intro t hl hu
 change 2≤t at hl
 interval_cases t
 · exact cpv
 · exact cpw
 · exact cpx
theorem cdM:bGc 14 4 13200:=
 by
 refine bIM (j:=2167617) Dp Dp Dp ?_ ?_
 · exact⟨by decide,by decide+kernel,[⟨10755,6729,11105,252,2172448,708057623897980⟩,⟨5555,3478,5739,130,2183867,50560327091009⟩,⟨2482,1570,2568,58,2207177,2067629146328⟩,⟨1167,733,1209,27,2255992,100299414568⟩,⟨1131,723,1168,25,2368279,94177796898⟩,⟨350,225,358,7,2633046,903660923⟩,⟨10688,7657,11780,234,2941309,1144366985410641⟩,⟨1119,815,1217,22,3208968,148545684616⟩],by decide+kernel⟩
 exact⟨cpo,by omega,by omega⟩
end aaa.adI.cdm.cds
end
section
namespace aaa.adI.cdm.cds
open aap bF8 bF1
open bGP (aj0 Low buy bIM cfv)
theorem cuI:bGQ.Net 132178 13 6952 3048 0 0 0 0 14878 2005978127:=bGQ.bGW 0x1400f300000000be8004002f7500000027101c012794000001388024014ea3800001d0f00c006ea20000009c4004001f580000003e8004001ef80000003f8004001a2b8000004e200c003ea400000138801c006e0881aa43f5d014004c74022402a680040009c4000001388 Kq
theorem cuJ:bGQ.Net 132178 13 4514 5486 0 0 0 0 15486 2160385925:=bGQ.bGW 0x400379c00000027102c0226ac000001e3f0fc0b6dc781498bbb800c0080c88000009c4020012e6dc00001e3f01400c59d012fc10af004001e3f0000004e202c01305c041a438b200c004c6d816c80fbc02400b8530baa034e6014005abd0baa00dd6004000ab70000011a2 Kq
theorem cuK:bGQ.Net 132178 12 4885 0 1636 1843 0 0 15322 2050099805:=bGQ.bGW 0x14c111e6045880be3101c013b7cc000013881340cd9254bd50df0b01400d31940e900e270cc071e5046ae0b197028011614006782f4d080036d1e819e0983500c0040e44033c12fe02400950b83d304c6b014004efa83d30255b0040009c4000001388 Kq
theorem cuL:bGQ.Net 132178 12 2544 0 2856 1744 0 0 16344 2160360000:=bGQ.bGW 0x1c015e620000013882041811d8121a173f802401a5a38123419f900c007461005c80ada07c04a64c045606eb006c03554603dc07a3000c004c240000011f800c0046ac00000138800400110c0000009c4004000df400da00b280040009c4000001388 Kq
theorem cuM:bGQ.Net 132178 11 2627 1567 2278 1250 0 0 16345 2160449410:=bGQ.bGW 0x5403d9f7c17003e4a03402484bc0fa0280a020012f50806041e0a02c019ba4c09c42981004001e7c8000004e2008003034c00000cc500c0045afc000013e70040011d5404a008e6008001e2a02c0411cc0040009f3800001329 Kq
end aaa.adI.cdm.cds
end
section
open aaa.aap.bF8 (bG0 bH1)
namespace aaa.adI.cdm.cds
open aap bF8 bF1
open bGP (aj0 Low buy bIM cfv)
theorem cuN:Info 0 15 4 13200000000000000 13200000000000000 13191862865 ⟨4,14,2,1,1,88498⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,524,8866145,32800,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem cuX:aj0 0 15 4 13200000000000000 0 1979430 2228111 0 0 ⟨10000,31096194084,14878,31320595651,0,0⟩:=
 (buy cuN (bH1 0x15e30b380169458598c42e36384f8a00000000000000000000d5ca77815929e780801be6d700e4afcdc86a005862809c3d239c726da66c88 (bG0 0x12ca44b43980dffc2c0c28f0380002e01e840003)) Kq)
theorem cuP:bGP.af2.Valid 15 2 ⟨13,6952,3048,0,0,0,0,14878,2005978127⟩:=
 ⟨cuI,by decide,by decide,by decide⟩
theorem cuY:aj0 0 15 4 13200000000000000 1 1979430 2228111 132178 173545 ⟨10000,33579871588,15486,33328860000,2005978127,14878⟩:=
 (aj0.bHP (k:=2103390) (buy cuN (bH1 0x14ca10420122ab65d41a46058994e205649967bb6c18e78c80000000000000000000447df2f7f1694719c11a5ad3516045468a7070c606f8 (bG0 0xc0f64206b0859ba11011022feec095d049eb5db6870db5ec0d6030f76f0a11e2540002e10c7e400a)) Kq) (buy cuN (bH1 0x15c174ae01fc3e7e04db12f863ed7e061950ea04346257fc000000000000000000004ecda78e2177f8fafd1a5ad35e8e43a9ca75e20606f8 (bG0 0x173da5800000004e978000)) Kq))
theorem cuQ:bGP.af2.Valid 15 2 ⟨13,4514,5486,0,0,0,0,15486,2160460000⟩:=
 ⟨(cuJ.bH2 Dp),by decide,by decide,by decide⟩
theorem cuU:bGX 0 15 4 13200000000000000 (131962*15) 2228111 2:=
 (((bGZ cuP cuX).step (m:=173545) Kq cuQ cuY).done Dp Kq)
theorem cuZ:aj0 0 15 4 13200000000000000 0 1979430 2228111 0 0 ⟨10000,33114466668,15322,32465517660,0,0⟩:=
 (buy cuN (bH1 0x15e4b21a016a55611926231c79c64400000000000000000000d4f0a2751c9ff92a801c126d503d55b6bdf9005aa28181bf0078726da66c88 (bG0 0x130b5d0b95f0dd39a18c42bcac0002e01e840003)) Kq)
theorem cuR:bGP.af2.Valid 15 3 ⟨12,4885,0,1636,1843,0,0,15322,2050099805⟩:=
 ⟨cuK,by decide,by decide,by decide⟩
theorem cu0:aj0 0 15 4 13200000000000000 1 1979430 2228111 132178 169466 ⟨10000,36022345680,16344,33789840000,2050099805,15322⟩:=
 (buy cuN (bH1 0x157a333601e76f9e7075496f1c6a8e0c93e7a7fe2eca02b880000000000000000000594333c266531f8201326e839e57c2f05a745d8606f8 (bG0 0x16f2b7500000004d948000)) Kq)
theorem cuS:bGP.af2.Valid 15 3 ⟨12,2544,0,2856,1744,0,0,16344,2160460000⟩:=
 ⟨(cuL.bH2 Dp),by decide,by decide,by decide⟩
theorem cuV:bGX 0 15 4 13200000000000000 (131962*15) 2228111 3:=
 (((bGZ cuR cuZ).step (m:=169466) Kq cuS cu0).done Dp Kq)
theorem cu1:aj0 0 15 4 13200000000000000 0 1979430 2228111 0 0 ⟨10000,37338456222,16345,34250820000,0,0⟩:=
 (buy cuN (bH1 0x1b3e9a6c04a9e9fa1406370bce41fa00000000000000000001d726bbaf428cda10c0468240b28f0069e9d9008a6314f35181e48fbba7cc18 (bG0 0x1cab51dc0000005fd34000)) Kq)
theorem cuT:bGP.af2.Valid 15 4 ⟨11,2627,1567,2278,1250,0,0,16345,2160460000⟩:=
 ⟨(cuM.bH2 Dp),by decide,by decide,by decide⟩
theorem cuW:bGX 0 15 4 13200000000000000 (131962*15) 2228111 4:=
 ((bGZ cuT cu1).done Dp Kq)
theorem cuO:Low 0 15 4 13200000000000000 (131962*15) 2228111:=
 by
 apply pack Dp
 intro t hl hu
 change 2≤t at hl
 interval_cases t
 · exact cuU
 · exact cuV
 · exact cuW
theorem cdQ:bGc 15 4 13200:=
 by
 refine bIM (j:=2228111) Dp Dp Dp ?_ ?_
 · exact⟨by decide,by decide+kernel,[⟨10914,6811,11348,255,2233753,762689315652433⟩,⟨5013,3139,5217,117,2247678,34280722910199⟩,⟨1946,1210,2024,45,2271331,769270067326⟩,⟨974,604,997,21,2333180,48303965681⟩,⟨513,326,533,11,2528906,4060440812⟩,⟨352,232,369,7,2899034,1043297965⟩,⟨1059,772,1170,21,3387244,123492802275⟩],by decide+kernel⟩
 exact⟨cuO,by omega,by omega⟩
end aaa.adI.cdm.cds
end
end
section
section
namespace aaa.adI.bGP.cds
open aap bF8 bF1
theorem cgq:bGQ.Net 132178 8 4657 5343 0 0 0 0 15343 2149337898:=bGQ.bGW 0x28017e6101acc230b004001df78000004e2058025a04073a472820040018af4055c059e02400b5cf8b1b036930140059e68b1b00f83004000a6f800001231 Kq
theorem cgr:bGQ.Net 132178 8 4514 5486 0 0 0 0 15486 2160385925:=bGQ.bGW 0x1400c59d012fc10af004001e3f0000004e202c01305c041a438b200c004c6d816c80fbc02400b8530baa034e6014005abd0baa00dd6004000ab70000011a2 Kq
theorem cgs:bGQ.Net 132178 7 1622 0 1555 1704 1188 0 16151 2134806878:=bGQ.bGW 0x6c03477cc38c07af800c004d7400000115f00c0045e48000013880040010c98000009c4004000e2c80d500ab70040009c4000001388 Kq
theorem cgt:bGQ.Net 132178 7 1150 0 1832 1670 1172 0 16344 2160360082:=bGQ.bGW 0x24011cfa81180293600400194280000061600c0047528000013880040011438000009c4004000daa00d0c0bbc0040009c4000001388 Kq
theorem cgu:bGQ.Net 132178 7 794 0 1921 0 1788 0 13709 2160360000:=bGQ.bGW 0x30018881c0000358d004001dbe0000004e200c0046ea80000138801800702500000358d01000358d00000358d0040009c4000001388 Kq
theorem cgv:bGQ.Net 132178 6 1 4449 1561 496 644 0 17646 2332412988:=bGQ.bGW 0xc005288c00001388014006ca0000182b1100c003c294127019d7008001e7304d44113a004000df7000000b22 Kq
theorem cgw:bGQ.Net 132178 5 0 3274 0 726 2000 0 16726 2210857600:=bGQ.bGW 0x400157c0000007d000c003a9801f401770004000fa001f4007d0004000bb8000000fa0 Kq
end aaa.adI.bGP.cds
end
section
open aaa.aap.bF8 (bG0 bH1)
namespace aaa.adI.bGP.cds
open aap bF8 bF1
theorem cgx:Info 0 10 5 17500000000000000 17500000000000000 17486405213 ⟨5,9,3,1,1,88248⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,150,2533185,49200,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem cgK:aj0 0 10 5 17500000000000000 0 1319620 2169314 0 0 ⟨10000,23081341324,15343,22437583184,0,0⟩:=
 (aj0.bHP (k:=1741797) (buy cgx (bH1 0x19c8842a018a680641705bdce42c5600000000000000000000df0c5b190c237197002227c9db1577c54f16003962b6a6bd49a26a668730b8 (bG0 0x3cf47f7ac5a1277d640dc95f7c0002a12377c003)) Kq) (buy cgx (bH1 0x485c393847eb818785c9a4a075cc0000000000000000000031fc388d1827adf859c6c40b2e9061f3ab4b43005ae717c26f4e1727cb52eb5d (bG0 0x518002a58015f800b72005ee003188019c000d6e006fc003a5801e6800fe60084a0045600244c01304009f300537002bdc016f800c150065a00357c01c2800edb007d40042380230201288009d180535002c3e0178a00c86806ac80390601e7a01051808be804b240286d015c900bc24065c00372901df30104dc08e5004dd902aaf0177940cf180729103f9102366013ca60b19e06417838a08203321264a0a90e861a0838bba212a61385c8b91006e770426af2834f1882c4f06349403b5b3fa38216623ae548b65c02856c4c840085adc1712c3740002a106030050)) Kq))
theorem cgz:bGP.af2.Valid 10 2 ⟨8,4657,5343,0,0,0,0,15343,2149337898⟩:=
 ⟨cgq,by decide,by decide,by decide⟩
theorem cgL:aj0 0 10 5 17500000000000000 1 1319620 2169314 132178 162947 ⟨10000,23345329048,15486,22526560000,2149337898,15343⟩:=
 (buy cgx (bH1 0x19ab058e02410d7f3ebd1353bd8192226cc431f4e6bf33fe80454140e75ceddf7c8085b6f6df19b4408af38a0f945d4f4d59f26fe826f928 (bG0 0x1b046b600000005d428000)) Kq)
theorem cgA:bGP.af2.Valid 10 2 ⟨8,4514,5486,0,0,0,0,15486,2160460000⟩:=
 ⟨(cgr.bH2 Dp),by decide,by decide,by decide⟩
theorem cgG:bGX 0 10 5 17500000000000000 (131962*10) 2169314 2:=
 (((bGZ cgz cgK).step (m:=162947) Kq cgA cgL).done Dp Kq)
theorem cgM:aj0 0 10 5 17500000000000000 0 1319620 1741797 0 0 ⟨10000,24845331884,16151,22807968146,0,0⟩:=
 (buy cgx (bH1 0x1d6ee8840291c1bad0f133a78e3580000000000000000000016bae6ca4fe3837f24037d9fa04c148447b7d0047430cde4e74e67939e80f6c (bG0 0x936812104b14fe2a68fdc7a4c0002a028690003)) Kq)
theorem cgB:bGP.af2.Valid 10 3 ⟨7,1622,0,1555,1704,1188,0,16151,2134806878⟩:=
 ⟨cgs,by decide,by decide,by decide⟩
theorem cgN:aj0 0 10 5 17500000000000000 1 1319620 1741797 132178 162308 ⟨10000,25278955488,16344,22987540000,2134806878,16151⟩:=
 (buy cgx (bH1 0x14aa684a010489c422261fc9e4ed4e0d8e1fab39f84e3c9180049d83bb3249d80e403b20bf49a13f198bd9623423a8a145468a59e0c606f8 (bG0 0x15e3fa040000004ae70000)) Kq)
theorem cgC:bGP.af2.Valid 10 3 ⟨7,1150,0,1832,1670,1172,0,16344,2160460000⟩:=
 ⟨(cgt.bH2 Dp),by decide,by decide,by decide⟩
theorem cgO:aj0 0 10 5 17500000000000000 0 1741798 2169314 0 0 ⟨10000,21037158308,13709,22987540000,0,0⟩:=
 (buy cgx (bH1 0x29228fd00cda92167e9f161e6937e60000000000000000000540ec023e7313365800b844b5bb09f05ca7d2002de41bbac0f20ea5dc4afc80 (bG0 0x2d478cd80000008a388000)) Kq)
theorem cgD:bGP.af2.Valid 10 3 ⟨7,794,0,1921,0,1788,0,13709,2160460000⟩:=
 ⟨(cgu.bH2 Dp),by decide,by decide,by decide⟩
theorem cgH:bGX 0 10 5 17500000000000000 (131962*10) 2169314 3:=
 (bGX.join (((bGZ cgB cgM).step (m:=162308) Kq cgC cgN).done Dp Kq) ((bGZ cgD cgO).done Dp Kq))
theorem cgP:aj0 0 10 5 17500000000000000 0 1319620 2169314 0 0 ⟨10000,29655169624,17646,24480237928,0,0⟩:=
 (aj0.bHP (k:=1741797) (buy cgx (bH1 0x1e7d314403f36f83f74655be95cf18000000000000000000018dd0fdc58690de7c003a7d531ccdd45296e50044c30c154e74e67d50a80f6c (bG0 0x20f018b4000000686ec000)) Kq) (aj0.bHP (k:=1951806) (buy cgx (bH1 0x1a077e4a020a78eb1b85e2847454ec00000000000000000000bb3e8cda37ac3871401f6de484458a68233d0062627f01c2d1986e80066c88 (bG0 0x1b3a81c40000005c164000)) Kq) (aj0.bHP (k:=2004308) (buy cgx (bH1 0x1ac51b5601a790c929f814b200c2f6000000000000000000009f40bb2fe0511b61c02c3ec090394d40fc1400de72ac81c44f10747fe66c88 (bG0 0x5e2ab7e6b44611dc0108dfd4e740002e126d58003)) Kq) (aj0.bHP (k:=2030559) (buy cgx (bH1 0x1ac6f352018bfe1cb07510b4abf7a6000000000000000000000064580edafae22e004a308aa2e12e5876bd0249f331dd447ce0751e466c88 (bG0 0x1d3000316f805cebe8c9c3de0adae009643208b6ba5f800030118668006)) Kq) (aj0.bHP (k:=2056810) (buy cgx (bH1 0x1b21fa9601894be149079c129b60ae0000000000000000000000a7107753dd3be5c04ce2a311af44b4e7bb024e83363e444f1076b5066c88 (bG0 0x962381978d8477400d0b3e280ab082d2c1cd4d76e9319bebafc050338f0a65e9cc0002e1107cc00a)) Kq) (aj0.bHP (k:=2109312) (buy cgx (bH1 0x1b843c6001ab87218cfd1bb95aee64000000000000000000000055ff85503b456500509bd94a2d5d65dac80256733ead43cbb2786de66c88 (bG0 0x1ccd9c30d9705c0da4c8ecc60f45c209c31988b92339400030119170006)) Kq) (buy cgx (bH1 0x1bdf0a50019d6592d4e27cb318d3c6000000000000000000000169f9f027e13c6fc050d9d4099acae5a924023033298b41fb167a10264a55 (bG0 0x900dc18758844b300c906226add47eec79c2e806d98e7c59ae6054926b8a6077380002e110f4000a)) Kq)))))))
theorem cgE:bGP.af2.Valid 10 4 ⟨6,1,4449,1561,496,644,0,17646,2332412988⟩:=
 ⟨cgv,by decide,by decide,by decide⟩
theorem cgI:bGX 0 10 5 17500000000000000 (131962*10) 2169314 4:=
 ((bGZ cgE cgP).done Dp Kq)
theorem cgQ:aj0 0 10 5 17500000000000000 0 1319620 2169314 0 0 ⟨10000,28065576824,16726,24161488000,0,0⟩:=
 (buy cgx (bH1 0x239715a20632a48fcba815d31ec07c0000000000000000000228c63e6a1a3df03d804dd807f87f634c5db40054d2febace74e694de87cc18 (bG0 0x25c879e40000007c0fc000)) Kq)
theorem cgF:bGP.af2.Valid 10 5 ⟨5,0,3274,0,726,2000,0,16726,2210857600⟩:=
 ⟨cgw,by decide,by decide,by decide⟩
theorem cgJ:bGX 0 10 5 17500000000000000 (131962*10) 2169314 5:=
 ((bGZ cgF cgQ).done Dp Kq)
theorem cgy:Low 0 10 5 17500000000000000 (131962*10) 2169314:=
 by
 apply pack Dp Dp
 intro t hl hu
 change 2≤t at hl
 interval_cases t
 · exact cgG
 · exact cgH
 · exact cgI
 · exact cgJ
theorem cdu:bGc 10 5 17500:=
 by
 refine bIM (j:=2169314) Dp Dp Dp ?_ ?_
 · exact⟨by decide,by decide+kernel,[⟨4899,3090,4989,109,2177289,32883270930710⟩,⟨2670,1669,2718,59,2194134,2854007820159⟩,⟨1312,834,1340,29,2227881,173215847033⟩,⟨821,527,842,18,2295416,27441003113⟩,⟨673,433,687,14,2425918,12716814534⟩,⟨638,428,663,13,2674140,11864056902⟩],by decide+kernel⟩
 exact⟨cgy,by omega,by omega⟩
end aaa.adI.bGP.cds
end
section
namespace aaa.adI.bGP.cds
open aap bF8 bF1
theorem cif:bGQ.Net 132178 9 4942 5058 0 0 0 0 15058 2127301175:=bGQ.bGW 0x20012c8c400001d6901400b263002441331004001d690000004e202c01265402a3c3a5e00400171b800e8065c02400b0cd09fe039ea01400583b09fe012da0040009e100000134e Kq
theorem cig:bGQ.Net 132178 9 4514 5486 0 0 0 0 15486 2160385925:=bGQ.bGW 0x20012e6dc00001e3f01400c59d012fc10af004001e3f0000004e202c01305c041a438b200c004c6d816c80fbc02400b8530baa034e6014005abd0baa00dd6004000ab70000011a2 Kq
theorem cih:bGQ.Net 132178 8 1452 0 2034 1690 930 0 16344 2160360000:=bGQ.bGW 0x7c04a2d3038b8709606c03567c837007b3e00c004be080000122e00c0047258000013880040011348000009c4004000dbe00d340b940040009c4000001388 Kq
theorem cii:bGQ.Net 132178 8 2969 0 2837 1357 0 0 15551 2123626893:=bGQ.bGW 0x5803246b41be451c106c031f3d00d6081bf004001ad0c0000057600c00456d4000013880040010a1c000009c4008001bfb01534162a0040009c4000001388 Kq
theorem cij:bGQ.Net 132178 8 1210 0 2108 1403 1057 0 15971 2160449999:=bGQ.bGW 0x7c04842bc1298764e00c005c61802200e5100c004d63c000011d800c00477bc000013880040011514000009c4008001ab3015ec18ba0040009c4000001388 Kq
theorem cik:bGQ.Net 132178 8 2582 0 3709 0 0 0 13709 2160360000:=bGQ.bGW 0x3802026a80000358d0300180f100000358d004001d378000004e200c00468f80000138801800702500000358d01000358d00000358d0040009c4000001388 Kq
theorem cil:bGQ.Net 132178 7 1040 1496 1232 1250 1250 0 16478 2178029084:=bGQ.bGW 0x4001ef20000004e20140079b4c0000202f00c0045a280000146c00400115d8006009b2004000eaf0157409b2004000a360000012a4 Kq
theorem cim:bGQ.Net 132178 6 0 3980 0 0 1883 371 16976 2243853728:=bGQ.bGW 0x1c00af88000002e6b0040016834030c075b00c003c4ec26901611008001fb5043fc0eb6004000c2d000000eb6 Kq
end aaa.adI.bGP.cds
end
section
open aaa.aap.bF8 (bG0 bH1)
namespace aaa.adI.bGP.cds
open aap bF8 bF1
theorem cio:Info 0 11 5 17500000000000000 17500000000000000 17484663533 ⟨5,10,3,1,1,88270⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,183,3096115,49200,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem ciC:aj0 0 11 5 17500000000000000 0 1451582 1839123 0 0 ⟨10000,24545548268,15058,24388590575,0,0⟩:=
 (buy cio (bH1 0x259bd63e06707b1b27fd0a344b31d800000000000000000004236e88d655e91cb600aae3b6a4ffeaee481c00515424d757416099cb2afc80 (bG0 0x333a008d248193ce04bbd60f1d283477c8ccee03b91dfcbd60208c6ab90e5a80240002e1155c400a)) Kq)
theorem ciq:bGP.af2.Valid 11 2 ⟨9,4942,5058,0,0,0,0,15058,2127301175⟩:=
 ⟨cif,by decide,by decide,by decide⟩
theorem ciD:aj0 0 11 5 17500000000000000 1 1451582 1839123 132178 164993 ⟨10000,25392237556,15486,24687020000,2127301175,15058⟩:=
 (buy cio (bH1 0x14b140900100c5e8e50823a83bf6b60dfc0377f0585789d900056a42666767f112403ae51894c040565a1f6a19839fd0433a3259e0c5d2ed (bG0 0x15fe03040000004ae70000)) Kq)
theorem cir:bGP.af2.Valid 11 2 ⟨9,4514,5486,0,0,0,0,15486,2160460000⟩:=
 ⟨(cig.bH2 Dp),by decide,by decide,by decide⟩
theorem ciE:aj0 0 11 5 17500000000000000 0 1839124 2226288 0 0 ⟨10000,24545548268,15058,24388590575,0,0⟩:=
 (buy cio (bH1 0x1d55c6660212fd64148bfcac93b2660000000000000000000154a3ecb6f32a3afcc0315029a1e63e616efe003072f115bb19b476d727cc18 (bG0 0xaf080331500f05804759015668067e501fee009f65032938105f5056c501d8cf0a65f83cf2d1771e899459434821fe163fc33f202a1f8e0abd2ba80002c10900c014)) Kq)
theorem ciF:aj0 0 11 5 17500000000000000 1 1839124 2226288 132178 164993 ⟨10000,25392237556,15486,24687020000,2127301175,15058⟩:=
 (buy cio (bH1 0x16671410015141b2e9ce0e040f7e741387229074cbaa3dfe00148337a9972887c80050698fd6538f37232479f8f3db6b4253d661848606f8 (bG0 0x17ad53800000005144c000)) Kq)
theorem ciy:bGX 0 11 5 17500000000000000 (131962*11) 2226288 2:=
 (bGX.join (((bGZ ciq ciC).step (m:=164993) Kq cir ciD).done Dp Kq) (((bGZ ciq ciE).step (m:=164993) Kq cir ciF).done Dp Kq))
theorem ciG:aj0 0 11 5 17500000000000000 0 1451582 1646540 0 0 ⟨10000,27423544080,16344,25148000000,0,0⟩:=
 (buy cio (bH1 0x253d699c072289f179c458823dc40a00000000000000000004030e8d21e4ff8d20c0a8eac862f839643ae200575423e05b0a50989daafc80 (bG0 0xd18d6cb86f41a4bef49472b51c0002c132df8003)) Kq)
theorem cis:bGP.af2.Valid 11 3 ⟨8,1452,0,2034,1690,930,0,16344,2160460000⟩:=
 ⟨(cih.bH2 Dp),by decide,by decide,by decide⟩
theorem ciH:aj0 0 11 5 17500000000000000 0 1646541 1839123 0 0 ⟨10000,25908796666,15551,24853335144,0,0⟩:=
 (buy cio (bH1 0x28d2296609678d7bdb529a6202e0320000000000000000000524871255cb58785200cd074c41de187775190069a42ce05fa16ea95a4afc80 (bG0 0xaa78952dd51d85e22956749b00002a03873c003)) Kq)
theorem cit:bGP.af2.Valid 11 3 ⟨8,2969,0,2837,1357,0,0,15551,2123626893⟩:=
 ⟨cii,by decide,by decide,by decide⟩
theorem ciI:aj0 0 11 5 17500000000000000 1 1646541 1839123 132178 164189 ⟨10000,26813584594,15971,25148000000,2123626893,15551⟩:=
 (buy cio (bH1 0x129c7ba800ad8ba1aecf99e833a32809cca3374b2f6455a000074c4f3c6491cde4c028713673f0ef00a53d71cfd35165bc7c3850d3056939 (bG0 0x13ca05a4000000435b8000)) Kq)
theorem ciu:bGP.af2.Valid 11 3 ⟨8,1210,0,2108,1403,1057,0,15971,2160460000⟩:=
 ⟨(cij.bH2 Dp),by decide,by decide,by decide⟩
theorem ciJ:aj0 0 11 5 17500000000000000 0 1839124 2031705 0 0 ⟨10000,22849186510,13709,25148000000,0,0⟩:=
 (buy cio (bH1 0x1e24029a02691a285171911ef819b00000000000000000000186cc5674fc10b04940392a9bc7943ea487210038030aef3b19b47ba3480f6c (bG0 0x25c840680e0129ab037d0a0b234826b038976692c45150f7f9e07802910b0c01b40002e1112c000a)) Kq)
theorem civ:bGP.af2.Valid 11 3 ⟨8,2582,0,3709,0,0,0,13709,2160460000⟩:=
 ⟨(cik.bH2 Dp),by decide,by decide,by decide⟩
theorem ciK:aj0 0 11 5 17500000000000000 0 2031706 2226288 0 0 ⟨10000,22849186510,13709,25148000000,0,0⟩:=
 (buy cio (bH1 0x226e9dc60583920a481d23c85f13fa00000000000000000001fd156f03380fa775c040292bf819aacdd12f003072f115bb19b48befa7cc18 (bG0 0x259c1890000000749e0000)) Kq)
theorem ciz:bGX 0 11 5 17500000000000000 (131962*11) 2226288 3:=
 (bGX.join ((bGZ cis ciG).done Dp Kq) (bGX.join (((bGZ cit ciH).step (m:=164189) Kq ciu ciI).done Dp Kq) (bGX.join ((bGZ civ ciJ).done Dp Kq) ((bGZ civ ciK).done Dp Kq))))
theorem ciL:aj0 0 11 5 17500000000000000 0 1451582 2226288 0 0 ⟨10000,29048107828,16478,25731963588,0,0⟩:=
 (buy cio (bH1 0x22a3b19c061cd6167a5c529f01377600000000000000000002174485fc30648cb6c057668ced05bd71399700743324d2ce74e69276680f6c (bG0 0x2461acd40000007a0e4000)) Kq)
theorem ciw:bGP.af2.Valid 11 4 ⟨7,1040,1496,1232,1250,1250,0,16478,2178029084⟩:=
 ⟨cil,by decide,by decide,by decide⟩
theorem ciA:bGX 0 11 5 17500000000000000 (131962*11) 2226288 4:=
 ((bGZ ciw ciL).done Dp Kq)
theorem ciM:aj0 0 11 5 17500000000000000 0 1451582 2226288 0 0 ⟨10000,30766753248,16976,26570322368,0,0⟩:=
 (buy cio (bH1 0x2263227805fd518037e704fab9b18200000000000000000001bb414556592498f4406470473aac3cbec57500de9336734e74e694de87cc18 (bG0 0x2380cd400000007c0fc000)) Kq)
theorem cix:bGP.af2.Valid 11 5 ⟨6,0,3980,0,0,1883,371,16976,2243853728⟩:=
 ⟨cim,by decide,by decide,by decide⟩
theorem ciB:bGX 0 11 5 17500000000000000 (131962*11) 2226288 5:=
 ((bGZ cix ciM).done Dp Kq)
theorem cip:Low 0 11 5 17500000000000000 (131962*11) 2226288:=
 by
 apply pack Dp Dp
 intro t hl hu
 change 2≤t at hl
 interval_cases t
 · exact ciy
 · exact ciz
 · exact ciA
 · exact ciB
theorem cdz:bGc 11 5 17500:=
 by
 refine bIM (j:=2226288) Dp Dp Dp ?_ ?_
 · exact⟨by decide,by decide+kernel,[⟨8922,5585,9141,198,2230497,362818035588103⟩,⟨5734,3581,5875,127,2236778,61654222134377⟩,⟨3839,2404,3937,85,2247776,12481234839652⟩,⟨2043,1276,2096,45,2265400,998362272808⟩,⟨1480,934,1503,31,2316329,283074836551⟩,⟨770,496,787,16,2424030,21999875758⟩,⟨2405,1608,2506,50,2601369,2391561487213⟩,⟨7805,5551,8389,163,2852416,325655177610977⟩],by decide+kernel⟩
 exact⟨cip,by omega,by omega⟩
end aaa.adI.bGP.cds
end
section
namespace aaa.adI.bGP.cds
open aap bF8 bF1
theorem ckf:bGQ.Net 132178 10 6824 3176 0 0 0 0 14850 2013339490:=bGQ.bGW 0x400258080000033900c006f620000009c4004001f980000003e800c005aa8000000c68004001a4b8000004e200c003f04000001388024008fb802a404ff8014004d3402a4028e80040009c4000001388 Kq
theorem ckg:bGQ.Net 132178 10 5549 4451 0 0 0 0 14566 2086847741:=bGQ.bGW 0x240171de000001c7301400bca60000011630040022158000003e801800ae6f000001c7302c01152e806583da300c0042c040000138801c00813785ed832930140054ac879f019f70040009c4000001388 Kq
theorem ckh:bGQ.Net 132178 10 4514 5486 0 0 0 0 15486 2160385925:=bGQ.bGW 0xc0080c88000009c4020012e6dc00001e3f01400c59d012fc10af004001e3f0000004e202c01305c041a438b200c004c6d816c80fbc02400b8530baa034e6014005abd0baa00dd6004000ab70000011a2 Kq
theorem cki:bGQ.Net 132178 10 5421 4579 0 0 0 0 14579 2094208098:=bGQ.bGW 0x4802e9d64000038f30400254e2c000038f30040022558000003e8030015f900000038f305802363402014787a00c0043204000013880040012b580e70070f01400556c881f018770040009c4000001388 Kq
theorem ckj:bGQ.Net 132178 10 5180 4820 0 0 0 0 14820 2108903580:=bGQ.bGW 0xc007c6c8000009a60100095c0400000e790040022ce0000003e8004001d4c0000004d3004001a40002a8056400c0043d500000138802400ac9e091003cb400400115e01d0004540040009c4000001388 Kq
theorem ckk:bGQ.Net 132178 9 2620 0 1707 1407 853 0 15374 2097889091:=bGQ.bGW 0x4802ca27019f43c00008004808c02e4076106c03101d413a080c500c005212c00000f7f00c0043f3400001388004001023c000009c4008001d10015fc14000040009c4000001388 Kq
theorem ckl:bGQ.Net 132178 9 1328 0 2137 1521 959 0 16138 2160367564:=bGQ.bGW 0x900553128213487a507c048fe182134741d06c0349fcc21e07e8b00400198dc0000060300c00476cc0000138800400114c4000009c4008001af8017c418300040009c4000001388 Kq
theorem ckm:bGQ.Net 132178 8 1798 2541 715 1006 1075 0 16344 2160360000:=bGQ.bGW 0x1400aebd4000014d9004001e7b8000004e2014007881000001fec00400165bc000006f300c003a7f42c6014fa0080020120376c0dfc004000a6c800001237 Kq
theorem ckn:bGQ.Net 132178 7 0 4742 0 0 1667 257 17180 2270822415:=bGQ.bGW 0x400215d8000004e201c00b648000002d93004001869408ac068300c003f78c3410138900800208d04e1c0d06004000d05000000d06 Kq
end aaa.adI.bGP.cds
end
section
open aaa.aap.bF8 (bG0 bH1)
namespace aaa.adI.bGP.cds
open aap bF8 bF1
theorem ckq:Info 0 12 5 17500000000000000 17500000000000000 17482921853 ⟨5,11,3,1,1,88295⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,220,3715337,49200,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem ckF:aj0 0 12 5 17500000000000000 0 1583544 1761083 0 0 ⟨10000,25219258288,14850,25376274900,0,0⟩:=
 (buy ckq (bH1 0x25e87e98072b8e6819253f60a9ca84000000000000000000043aaf165ce0d3be4440b058a51bfd8d4c1d460054842dafd52a769aafaafc80 (bG0 0xab244257b689554e2d8f573de2860f754b490a443780002e1203a0006)) Kq)
theorem cks:bGP.af2.Valid 12 2 ⟨10,6824,3176,0,0,0,0,14850,2013339490⟩:=
 ⟨ckf,by decide,by decide,by decide⟩
theorem ckG:aj0 0 12 5 17500000000000000 1 1583544 1761083 132178 173127 ⟨10000,25437262864,14566,26111357410,2013339490,14850⟩:=
 (buy ckq (bH1 0x195b88d40183243aa81059847c1a3203ae9d22c849cb6d2200dcf3a868f41484a1c0370785d7ca1b9950a63898932e86d6f8546b4d87cc18 (bG0 0x1f0004180082001140023c00490009900134002900053800ae00168002ec0060000cb001a0003600070800e8001e8003f400840011300234004b0009b80142002aa0058000b90018500328006a000e0801d2003de0081001100023b004b8009f80150802c8005de00c7001a7428052ac740d4781bf383ac807bde104d822620489b09938144042ac905a920bfe21964035db072590f2a4203cc4478091ae1363a293e857e10bb6318f283538c71610f1d6203d644af0926c93784297105823cbafc18c8e347da6ed58e9c49eb2a4064486b45187b246984b5f29b3813eada8a8452b74a78cc00097c08b9945e000026101c9c062)) Kq)
theorem ckt:bGP.af2.Valid 12 2 ⟨10,5549,4451,0,0,0,0,14566,2086847741⟩:=
 ⟨ckg,by decide,by decide,by decide⟩
theorem ckH:aj0 0 12 5 17500000000000000 1 1583544 1761083 132178 168879 ⟨10000,27439146064,15486,26847480000,2086847741,14566⟩:=
 (buy ckq (bH1 0x14b8fba601146980fe0ec4c1d7ff660a10fb41a11e05a2138000000000000000000036259c5429a7e3301b4a2b037ae94108a259e0c606f8 (bG0 0x161b50900000004ae70000)) Kq)
theorem cku:bGP.af2.Valid 12 2 ⟨10,4514,5486,0,0,0,0,15486,2160460000⟩:=
 ⟨(ckh.bH2 Dp),by decide,by decide,by decide⟩
theorem ckI:aj0 0 12 5 17500000000000000 0 1761084 1936030 0 0 ⟨10000,25524991496,14579,26184960980,0,0⟩:=
 (buy ckq (bH1 0x26c9517407ad61c607f2c9bc242db6000000000000000000046d75a4307b4ed2e400b48ed66686a1b499a500530426cf547f8c9e340afc80 (bG0 0x1606309a4b04ccb22ecfaa8c1bc0fcd3de910fe7280002c020f5c006)) Kq)
theorem ckv:bGP.af2.Valid 12 2 ⟨10,5421,4579,0,0,0,0,14579,2094208098⟩:=
 ⟨cki,by decide,by decide,by decide⟩
theorem ckJ:aj0 0 12 5 17500000000000000 1 1761084 1936030 132178 168341 ⟨10000,27439146064,15486,26847480000,2094208098,14579⟩:=
 (buy ckq (bH1 0x13aa044000dbbdf7b13a0f17614bfe08ea8dd63092469f83800046daf0ee0cd099402dae579df62fb0655851fdf356f03cd1ea5553259a4f (bG0 0x14f42cb8000000471b8000)) Kq)
theorem ckK:aj0 0 12 5 17500000000000000 0 1936031 2289924 0 0 ⟨10000,26033603680,14820,26331915800,0,0⟩:=
 (buy ckq (bH1 0x1e36fc38025c6c8efc51fd68bd3a24000000000000000000016dccd57154435445c03543a53b4e8d9c143e003762f4773b19b47af247cc18 (bG0 0x14aa00607c01c660086f00287e00c4ac03c7e012e3005ffb01f1b00a51903852413de3074d1c2d25012917883cb43f82660403802ce27c8aa74d7c0002c009508014)) Kq)
theorem ckw:bGP.af2.Valid 12 2 ⟨10,5180,4820,0,0,0,0,14820,2108903580⟩:=
 ⟨ckj,by decide,by decide,by decide⟩
theorem ckL:aj0 0 12 5 17500000000000000 1 1936031 2289924 132178 166762 ⟨10000,27439146064,15486,26847480000,2108903580,14820⟩:=
 (buy ckq (bH1 0x1840bba601be1ec99946f6e4ce16f21491c5c9753a33e8c7000601cf24b6c79f2ac05f5ae37bb0bd2e4a8d622ca3de6abed71269afc606f8 (bG0 0x198f47e000000058138000)) Kq)
theorem ckB:bGX 0 12 5 17500000000000000 (131962*12) 2289924 2:=
 (bGX.join ((((bGZ cks ckF).step (m:=173127) Kq ckt ckG).step (m:=168879) Kq cku ckH).done Dp Kq) (bGX.join (((bGZ ckv ckI).step (m:=168341) Kq cku ckJ).done Dp Kq) (((bGZ ckw ckK).step (m:=166762) Kq cku ckL).done Dp Kq)))
theorem ckM:aj0 0 12 5 17500000000000000 0 1583544 2289924 0 0 ⟨10000,27505030608,15374,26745321819,0,0⟩:=
 (aj0.bHP (k:=1936030) (buy ckq (bH1 0x2b9b44760bef28a84a2145a942537c00000000000000000006d8491acae019e40f8117f11f7cd5cb23df3900712489175c9aeab4fb8beb90 (bG0 0x829fc0e61f81cef5c481ceef9313a10d8c519245e95400030125b48006)) Kq) (aj0.bHP (k:=2110977) (buy ckq (bH1 0x2d0ca9ee0bb390d4489dce8a535fe4000000000000000000076b5234922190ddca411be86963a24c590e5a0059a483acd5f80cb8e32beb90 (bG0 0xf0d0020c6004784009ca80157b002f4a00687400e748020290047be00a0d4016a00033270074520109d40263780587100ce4601e4bc047d580abfd01a04203fbc409e48818f320400de0a7c341c19384d4cf0db1162818b4797b497b14dd24d5ea6c6ee00da9be8f0a162c0002e1081bc024)) Kq) (buy ckq (bH1 0x33bdf2e615959e3f7e09b7c61d503c0000000000000000000aa0a600cd7acd313ac172b156af39ab9b9372006144899c5329f0d69babeb90 (bG0 0xd330ed0309c2571eab9b2059900002c147898003)) Kq)))
theorem ckx:bGP.af2.Valid 12 3 ⟨9,2620,0,1707,1407,853,0,15374,2097889091⟩:=
 ⟨ckk,by decide,by decide,by decide⟩
theorem ckN:aj0 0 12 5 17500000000000000 1 1583544 2289924 132178 166232 ⟨10000,29228019312,16138,27308460000,2097889091,15374⟩:=
 (buy ckq (bH1 0x17c45b84017563f02611aae81801700d4fe7733df4f6bf750040e5c195c8f9ea464049aa26d383cad758bc59903380b4c5507e674a066c88 (bG0 0x21c5aecd9255837800002139628001)) Kq)
theorem cky:bGP.af2.Valid 12 3 ⟨9,1328,0,2137,1521,959,0,16138,2160460000⟩:=
 ⟨(ckl.bH2 Dp),by decide,by decide,by decide⟩
theorem ckC:bGX 0 12 5 17500000000000000 (131962*12) 2289924 3:=
 (((bGZ ckx ckM).step (m:=166232) Kq cky ckN).done Dp Kq)
theorem ckO:aj0 0 12 5 17500000000000000 0 1583544 2289924 0 0 ⟨10000,30853948992,16344,27769440000,0,0⟩:=
 (buy ckq (bH1 0x22c78bac066d89756110a2990b126c000000000000000000021653820f4ac53410005862e7ba18bd3bd20900760326dcce74e69276680f6c (bG0 0x24ad5f280000007a0e4000)) Kq)
theorem ckz:bGP.af2.Valid 12 4 ⟨8,1798,2541,715,1006,1075,0,16344,2160460000⟩:=
 ⟨(ckm.bH2 Dp),by decide,by decide,by decide⟩
theorem ckD:bGX 0 12 5 17500000000000000 (131962*12) 2289924 4:=
 ((bGZ ckz ckO).done Dp Kq)
private theorem cko:aj0 0 12 5 17500000000000000 0 2110978 2132846 0 0 ⟨10000,33500902304,17180,29002956905,0,0⟩:=
 buy ckq (bH1 0x31aecd1e1248fd60e3d99a95963fa80000000000000000000002b9a062cb05f3ef839c36c9be3bd05e34e3040665f657ef41d4d913cc0969 (bG0 0x6d7ac083fa80a10540c71580f9f0413f3a819ff3422a7002f6cac42e004618370934944e567b1698f0e2609e20446b3a92d1942000030114198010)) Kq
private theorem ckp:aj0 0 12 5 17500000000000000 0 2132847 2154714 0 0 ⟨10000,33500902304,17180,29002956905,0,0⟩:=
 buy ckq (bH1 0x31b226c6125bc86cc20c5d892910040000000000000000000187013da5f690c052834888ace71c527631720381e5bf3579bb46d8cf6bf3bf (bG0 0x7717008f7a80aee8c0d80a010ede01597281c130c2551c832e2c84765f4675ba09a7bf0ed04116dcc0e1e9b60041a1861399448800030114134010)) Kq
theorem ckP:aj0 0 12 5 17500000000000000 0 1583544 2289924 0 0 ⟨10000,33500902304,17180,29002956905,0,0⟩:=
 (aj0.bHP (k:=1936030) (buy ckq (bH1 0x1e66248203eb73662096d86a7962c8000000000000000000016652b72802ed333b80358c90a18c97fd58ab0044c2f5ac4e74e67af247cc18 (bG0 0x215ee2e000000066758000)) Kq) (aj0.bHP (k:=2110977) (buy ckq (bH1 0x19605b1a015c54513bb2d054aaf6d00000000000000000000075b24269d13bb159802d3d01d0b7e4f5be9f011512c55242f9f86e80066c88 (bG0 0xb34301e4bb0548ac0f50da2e7a409517b1fdd0073d8cbaca048043c6810ad337d80002e10f59000a)) Kq) (aj0.bHP (k:=2154714) ((aj0.bHP cko ckp)) (aj0.bHP (k:=2198451) (buy ckq (bH1 0x1b75d5d6023d9995f996ad19da11da0000000000000000000002f3cd0c9d7d6a050051a1352309ec656cc8022b33370240a37277e4866c88 (bG0 0x2185ad0149a3c80000000429c0001)) Kq) (buy ckq (bH1 0x1aba941e017f3b4d927b2ac3d1443400000000000000000000140c7fa44bdd03948044ce130a1897dac8d201f3330cc4befc1e74b4461fcb (bG0 0xa6e941c43d04f1ad0e63602bf1348e5809eeac6739567bf220204b43df8acb4d2c0002e11035800a)) Kq)))))
theorem ckA:bGP.af2.Valid 12 5 ⟨7,0,4742,0,0,1667,257,17180,2270822415⟩:=
 ⟨ckn,by decide,by decide,by decide⟩
theorem ckE:bGX 0 12 5 17500000000000000 (131962*12) 2289924 5:=
 ((bGZ ckA ckP).done Dp Kq)
theorem ckr:Low 0 12 5 17500000000000000 (131962*12) 2289924:=
 by
 apply pack Dp Dp
 intro t hl hu
 change 2≤t at hl
 interval_cases t
 · exact ckB
 · exact ckC
 · exact ckD
 · exact ckE
theorem cdE:bGc 12 5 17500:=
 by
 refine bIM (j:=2289924) Dp Dp Dp ?_ ?_
 · exact⟨by decide,by decide+kernel,[⟨7401,4583,7507,154,2296750,171318345831637⟩,⟨4372,2721,4439,91,2310023,21116747964545⟩,⟨1452,909,1476,30,2353482,261173818868⟩,⟨686,434,699,14,2422632,13407429813⟩,⟨615,396,627,12,2597087,9263027498⟩,⟨8053,5569,8648,169,2825543,346858111157011⟩,⟨3765,2706,4059,75,3030692,18814978117212⟩],by decide+kernel⟩
 exact⟨ckr,by omega,by omega⟩
end aaa.adI.bGP.cds
end
section
namespace aaa.adI.bGP.cds
open aap bF8 bF1
theorem cma:bGQ.Net 132178 11 7207 2793 0 0 0 0 14935 1991274561:=bGQ.bGW 0x1c0124178000013880480291c0800003a5700c006d238000009c4004001f0c4000003e8004001f0c4000003e80040019ebc000004e200c003de4c000013880240088fc812505475014004af5812502d650040009c4000001388 Kq
theorem cmb:bGQ.Net 132178 11 6952 3048 0 0 0 0 14878 2005978127:=bGQ.bGW 0x1c012794000001388024014ea3800001d0f00c006ea20000009c4004001f580000003e8004001ef80000003f8004001a2b8000004e200c003ea400000138801c006e0881aa43f5d014004c74022402a680040009c4000001388 Kq
theorem cmc:bGQ.Net 132178 11 6824 3176 0 0 0 0 14850 2013339490:=bGQ.bGW 0x1c01295400000138800400258080000033900c006f620000009c4004001f980000003e800c005aa8000000c68004001a4b8000004e200c003f04000001388024008fb802a404ff8014004d3402a4028e80040009c4000001388 Kq
theorem cme:bGQ.Net 132178 11 6378 3622 0 0 0 0 14751 2039061151:=bGQ.bGW 0x1c012fc5800001388008004d3d80000066700c0071ff0000009c40040020770000003e800c0052d1000000e26004001abb0000004e200c00405280000138800c0032850176018ea014004fd10462023ae0040009c4000001388 Kq
theorem cmf:bGQ.Net 132178 11 4514 5486 0 0 0 0 15486 2160385925:=bGQ.bGW 0xfc0b6dc781498bbb800c0080c88000009c4020012e6dc00001e3f01400c59d012fc10af004001e3f0000004e202c01305c041a438b200c004c6d816c80fbc02400b8530baa034e6014005abd0baa00dd6004000ab70000011a2 Kq
theorem cmg:bGQ.Net 132178 11 5492 4508 0 0 0 0 14508 2090523633:=bGQ.bGW 0x1c0141f100000138800400296c80000032601400bb5000000119c0040022320000003e8004001d4c0000004b902c01197000c283c8400c0042eb00000138801c008265061f831ca01400550207d80194c0040009c4000001388 Kq
theorem cmh:bGQ.Net 132178 10 4148 0 2255 1342 0 0 14939 2064830282:=bGQ.bGW 0x1d012d04d4900564111040a76afc5f60c5ae02c017e9500d5c28f7030014d8f800003a5b004001bb00000004e200c0041f900000138800c00315000f501a6d004000f2080a7c08cf0040009c4000001388 Kq
theorem cmi:bGQ.Net 132178 10 2415 0 2942 1701 0 0 16344 2160360000:=bGQ.bGW 0x9006995384ad4686503001cfc0813c42be907c04a38683b4c703306c03563d438607b0700c004bee40000122300c00470cc0000138800400112c4000009c4008001b9201a9416fc0040009c4000001388 Kq
theorem cmj:bGQ.Net 132178 9 2627 1567 2278 1250 0 0 16345 2160449410:=bGQ.bGW 0x20012f50806041e0a02c019ba4c09c42981004001e7c8000004e2008003034c00000cc500c0045afc000013e70040011d5404a008e6008001e2a02c0411cc0040009f3800001329 Kq
theorem cmk:bGQ.Net 132178 8 858 1710 0 0 2202 826 16391 2166529598:=bGQ.bGW 0x40024fe0000003e8004001ea50000004e200c004a9100000128200c0046ba80000138800c00351f012a019ce004000f3b013d0089a0040009c4000001388 Kq
end aaa.adI.bGP.cds
end
section
open aaa.aap.bF8 (bG0 bH1)
namespace aaa.adI.bGP.cds
open aap bF8 bF1
theorem cml:Info 0 13 5 23500000000000000 23500000000000000 23481180172 ⟨5,12,3,1,1,88321⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,260,4390853,49200,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem cmC:aj0 0 13 5 23500000000000000 0 1715506 2026962 0 0 ⟨10000,27127355974,14935,27146900171,0,0⟩:=
 (buy cml (bH1 0x2619875a07513e7a38bacb9785c69800000000000000000004512d4c688f8379b280b298f2ecf9e5496ea2004ff42b065f29529c15eafc80 (bG0 0x9c7082247e088c3c29e1d32859580fc263c9055311c0002e12084c006)) Kq)
theorem cmn:bGP.af2.Valid 13 2 ⟨11,7207,2793,0,0,0,0,14935,1991274561⟩:=
 ⟨cma,by decide,by decide,by decide⟩
theorem cmD:aj0 0 13 5 23500000000000000 1 1715506 2026962 132178 174371 ⟨10000,27163105516,14878,27308639397,1991274561,14935⟩:=
 (buy cml (bH1 0x269633d2071243d7ecfbe88df6f30a0494bf4d0835dfcb2d0485f04fdc748d3fff00c6e93724ad29cbe7ec2068f44064e95be0a0234afc80 (bG0 0x2164004e1800b82001b690041ef00a084018c2803e11009e60019cc8044eb40bd9f021cf0064dc013e610438a6fde7607723d92fa2d002113498e3ce25c0002e10c21c014)) Kq)
theorem cmo:bGP.af2.Valid 13 2 ⟨11,6952,3048,0,0,0,0,14878,2005978127⟩:=
 ⟨cmb,by decide,by decide,by decide⟩
theorem cmE:aj0 0 13 5 23500000000000000 1 1715506 2026962 132178 173545 ⟨10000,27182101588,14850,27389614390,2005978127,14878⟩:=
 (buy cml (bH1 0x1cdd549802750c89424f2f49ff10aa036d6c2bf1fd2d8232016f9606eaaf843025c04adc63e4e7d98911e73074735bb95fe0687939e875c3 (bG0 0x13dbc0370d809ec401e1a206189c15a17dd543297ed47d88dce047cac00c5ad8b80002e110d6400a)) Kq)
theorem cmq:bGP.af2.Valid 13 2 ⟨11,6824,3176,0,0,0,0,14850,2013339490⟩:=
 ⟨cmc,by decide,by decide,by decide⟩
theorem cmF:aj0 0 13 5 23500000000000000 1 1715506 2026962 132178 173127 ⟨10000,27245820950,14751,27672552661,2013339490,14850⟩:=
 (aj0.bHP (k:=1872638) (aj0.b4F (k:=152652) (aj0.bHP (k:=1795476) (buy cml (bH1 0x198f7eb201a0b5bbafd405de6c5e3409fe1db297e3187f29006ae9327ce5814f7d0059b1990f06d127358531b653b1a8de97e26ef547cc18 (bG0 0x987027f40a7902bf00b8a030880cc1035b40e2603bb00fbd0428c119604a7413b9053a8163605e70191e06b141c8d079fc209d08bc025760a0f02b490ba8432510d9843ae10ff74456212e20526016810628e1b07876da20ba8907927f08b0fa31198da4b3cbc50eab4b70150785dc11a18573f9a01e88dbde6e2da98eadd72c47334111da3d7876400211a38b07079800024002e3c03e)) Kq) (buy cml (bH1 0x1a23e9ec01c35c2f1d7ee215b2fec40705021641ab0f9cfd80cbc91d52b1fdf9394049851be92a32f11d7d38fc2361d0dde1f6712fa7cc18 (bG0 0x1120489909040e5c1312705a75c1b109082e90280a30c66743e4d113dccc66fdd21f44cb631e3e0f8d55897754bfe76ecfc9cc56014dc3c0b4067340002c108930014)) Kq)) (buy cml (bH1 0x14abdb300116d7aea9d28c75f462c609312b60f9429bdd5e801637c07fc2f5efd60032551e132ab79f063f51bc63538ac7b19c59e0c606f8 (bG0 0x15e985340000004ae70000)) Kq)) (buy cml (bH1 0x1bfd0f8401e6e6916099311b473b6c021af94d862095613e012f0f89b83decb9c34038c8a6d910da0a51082861130fc95421da754547cc18 (bG0 0x730003ca001fe0010b0008dc004a8002740014d800af0005d000317001a2000de800766003ee0021a0011f40099800524002c18017b800cc4006e3003b800203001182009820052d002d5c018d000da400785804270024e60148400b760066f4039f8020d4012ad80aaf006268039010213d01e90264fe22131012ad20a856c5ecc03566e1e0ce90db8096da053f3f2e5e51968d8dc8a2761d63e73b208aac00275868aa225f80002a1030dc03e)) Kq))
theorem cmr:bGP.af2.Valid 13 2 ⟨11,6378,3622,0,0,0,0,14751,2039061151⟩:=
 ⟨cme,by decide,by decide,by decide⟩
theorem cmG:aj0 0 13 5 23500000000000000 1 1715506 2026962 132178 171658 ⟨10000,29486054572,15486,29007940000,2039061151,14751⟩:=
 (aj0.bHP (k:=1872638) (buy cml (bH1 0x14ab354000e6d07a73dd1cd59b4528066cf69b4bb8f05592000000000000000000003013d43bd0eed0604032198348f3c75e1659e0c5fbd2 (bG0 0x18bb6850fe341ac00000031ef4001)) Kq) (aj0.b4F (k:=151918) (buy cml (bH1 0x15564fce0132db69c4efdd1090248807f7d3af7871d3f7ee800124eb7e7d5c20f34035ff87c87d283aa5bb3a07f3547245468a5ce8e60537 (bG0 0x16881cd00000004d6dc000)) Kq) (buy cml (bH1 0x155948960129ecad3e815579f4cada0cd421259a84ebc1d9800005a28aeed4bb40003ed2849688523dc6f75a07f38d21c7b19c5ce8e5d2ed (bG0 0x169374380000004d6dc000)) Kq)))
theorem cms:bGP.af2.Valid 13 2 ⟨11,4514,5486,0,0,0,0,15486,2160460000⟩:=
 ⟨(cmf.bH2 Dp),by decide,by decide,by decide⟩
theorem cmH:aj0 0 13 5 23500000000000000 0 2026963 2337610 0 0 ⟨10000,27292789816,14508,28238639963,0,0⟩:=
 (buy cml (bH1 0x1e7cedd202a77a82bc30f3f7f4844c0000000000000000000182f643dee5e98078c036f6d731c626ad945a003592f42b3d3cf47d8907cc18 (bG0 0x6d5d42fec917e9eceb1d5d36e360cd94160ca976440002c11a274006)) Kq)
theorem cmt:bGP.af2.Valid 13 2 ⟨11,5492,4508,0,0,0,0,14508,2090523633⟩:=
 ⟨cmg,by decide,by decide,by decide⟩
theorem cmI:aj0 0 13 5 23500000000000000 1 2026963 2337610 132178 168772 ⟨10000,29486054572,15486,29007940000,2090523633,14508⟩:=
 (buy cml (bH1 0x154a005a010556411c2886850db49808879c947dc44431d30000a917cbc2a13d420030c54fad12b1a851ca49d1e31ff73cad965cf7a51d1b (bG0 0x164f9adc0000004d7a0000)) Kq)
theorem cmy:bGX 0 13 5 23500000000000000 (131962*13) 2337610 2:=
 (bGX.join ((((((bGZ cmn cmC).step (m:=174371) Kq cmo cmD).step (m:=173545) Kq cmq cmE).step (m:=173127) Kq cmr cmF).step (m:=171658) Kq cms cmG).done Dp Kq) (((bGZ cmt cmH).step (m:=168772) Kq cms cmI).done Dp Kq))
theorem cmJ:aj0 0 13 5 23500000000000000 0 1715506 2337610 0 0 ⟨10000,28498688750,14939,28512622820,0,0⟩:=
 (buy cml (bH1 0x273a2ff80799c49a995963e2fd2b1200000000000000000004bdbb51aac7e966da00bd7ec0d2af12319ce8004f242f035a1cb8a159aafc80 (bG0 0x2e4d807f98016d400449060db3402fae30bb37e37170b7787f009c0ee78e270d940002e11669000a)) Kq)
theorem cmu:bGP.af2.Valid 13 3 ⟨10,4148,0,2255,1342,0,0,14939,2064830282⟩:=
 ⟨cmh,by decide,by decide,by decide⟩
theorem cmK:aj0 0 13 5 23500000000000000 1 1715506 2337610 132178 169436 ⟨10000,31735527792,16344,29468920000,2064830282,14939⟩:=
 (aj0.bHP (k:=2026962) (buy cml (bH1 0x15334960012d39505f1bd287db6c1e0996f3e040a6034423800058c727ea18eef1c03a5011680cc7efaf8e4221137ecf479cba5c3d0606f8 (bG0 0x166f66940000004cde8000)) Kq) (aj0.bHP (k:=2181286) (buy cml (bH1 0x1653f826014ee01c6405daee9c44600878c736f8ca30fcf2000000000000000000003a5c3c61aba58e0a2239f98346fcc2c800616805b370 (bG0 0x17766244000000512d0000)) Kq) (buy cml (bH1 0x18fddedc01d8ac558ca25ec59ba76a096bbd08757a2aa740000000000000000000004a5e175f3b89c987d931f98345d3be6c546d6005b370 (bG0 0x1a09c4240000005b264000)) Kq)))
theorem cmv:bGP.af2.Valid 13 3 ⟨10,2415,0,2942,1701,0,0,16344,2160460000⟩:=
 ⟨(cmi.bH2 Dp),by decide,by decide,by decide⟩
theorem cmz:bGX 0 13 5 23500000000000000 (131962*13) 2337610 3:=
 (((bGZ cmu cmJ).step (m:=169436) Kq cmv cmK).done Dp Kq)
theorem cmL:aj0 0 13 5 23500000000000000 0 1715506 2337610 0 0 ⟨10000,33017557402,16345,29929900000,0,0⟩:=
 (buy cml (bH1 0x1fea234c05046553e9164de8a39eae0000000000000000000181dbfe0cc142f98b005388163036deb9be5a00af53270bd6f8548934e7cc18 (bG0 0x20f744e40000007257c000)) Kq)
theorem cmw:bGP.af2.Valid 13 4 ⟨9,2627,1567,2278,1250,0,0,16345,2160460000⟩:=
 ⟨(cmj.bH2 Dp),by decide,by decide,by decide⟩
theorem cmA:bGX 0 13 5 23500000000000000 (131962*13) 2337610 4:=
 ((bGZ cmw cmL).done Dp Kq)
theorem cmM:aj0 0 13 5 23500000000000000 0 1715506 2337610 0 0 ⟨10000,33478543654,16391,30439436784,0,0⟩:=
 (buy cml (bH1 0x1fddf95604226248c4f145dada55fe000000000000000000017b4f6505ff3a392d4054e6dba39aeabfb6ef00b7d32a9956f8548934e7cc18 (bG0 0x27588cb977a28280000004c3a8001)) Kq)
theorem cmx:bGP.af2.Valid 13 5 ⟨8,858,1710,0,0,2202,826,16391,2166529598⟩:=
 ⟨cmk,by decide,by decide,by decide⟩
theorem cmB:bGX 0 13 5 23500000000000000 (131962*13) 2337610 5:=
 ((bGZ cmx cmM).done Dp Kq)
theorem cmm:Low 0 13 5 23500000000000000 (131962*13) 2337610:=
 by
 apply pack Dp Dp
 intro t hl hu
 change 2≤t at hl
 interval_cases t
 · exact cmy
 · exact cmz
 · exact cmA
 · exact cmB
theorem cdJ:bGc 13 5 23500:=
 by
 refine bIM (j:=2337610) Dp Dp Dp ?_ ?_
 · exact⟨by decide,by decide+kernel,[⟨9647,5929,9828,200,2341491,494029183339445⟩,⟨5118,3154,5216,106,2350486,39394853970379⟩,⟨3713,2300,3792,77,2373570,11073472678923⟩,⟨1272,780,1299,26,2422411,150071484940⟩,⟨783,495,806,16,2515694,23349727126⟩,⟨377,242,385,7,2775589,1337950146⟩,⟨442,306,465,8,3208968,3261647397⟩],by decide+kernel⟩
 exact⟨cmm,by omega,by omega⟩
end aaa.adI.bGP.cds
end
section
namespace aaa.adI.bGP.cds
open aap bF8 bF1
theorem cDl:bGQ.Net 132178 14 7079 2921 0 0 0 0 14907 1998641347:=bGQ.bGW 0x2401d886c0000138801400fb2f800000b69004002f3580000027101c0125d780000138801800dd2b80000136900c006de38000009c4004001f2c4000003e8004001f2c4000003e8004001a0bc000004e200c003e44c00001388024008b3c81a5052f5014004bb581a502be50040009c4000001388 Kq
theorem cDm:bGQ.Net 132178 14 4514 5486 0 0 0 0 15486 2160385925:=bGQ.bGW 0x3402f557c00001e3f00400379c00000027102c0226ac000001e3f0fc0b6dc781498bbb800c0080c88000009c4020012e6dc00001e3f01400c59d012fc10af004001e3f0000004e202c01305c041a438b200c004c6d816c80fbc02400b8530baa034e6014005abd0baa00dd6004000ab70000011a2 Kq
theorem cDn:bGQ.Net 132178 13 6137 0 1202 1063 0 396 14517 1987598670:=bGQ.bGW 0x2401e051c0000138800400301440000027101c012ab640000138801000a12e406540bb9090053cd0039b0722d004001f5e0000003e807803319f018188a4106c02c5a681a207fc100c003d81c00001388008001f0c8033c125d014004a2f80a102ef10040009c4000001388 Kq
theorem cDo:bGQ.Net 132178 13 5945 0 1318 1419 0 0 14156 1994950453:=bGQ.bGW 0x2401e252c0000138800400304d40000027101400d871400000dd30e809611cc58f4a5d30040025a4c01980327090047467009788af10f0067dcf812f111b90800344bf80ca09a4700c003dbac0000138801c0070bc011b43d90014004aa180ed02e0d0040009c4000001388 Kq
theorem cDp:bGQ.Net 132178 13 5328 0 1702 1268 0 0 14239 2013329910:=bGQ.bGW 0x25c1e54db001555dc50040030fc000000271050036a6580000379f1d012c28a4862553d110409f24785180c7b4044022ed8002c8405a030014ec580000379f004001a890000004e200c003e8400000138803800e578837f47875004000f33005e008aa0040009c4000001388 Kq
end aaa.adI.bGP.cds
end
section
namespace aaa.adI.bGP.cds
open aap bF8 bF1
theorem cDq:bGQ.Net 132178 13 2544 0 2856 1744 0 0 16344 2160360000:=bGQ.bGW 0x3402f5be00b401e2801c015e620000013882041811d8121a173f802401a5a38123419f900c007461005c80ada07c04a64c045606eb006c03554603dc07a3000c004c240000011f800c0046ac00000138800400110c0000009c4004000df400da00b280040009c4000001388 (by decide+kernel)
theorem cDr:bGQ.Net 132178 12 2749 2055 2034 1128 0 0 16345 2160449410:=bGQ.bGW 0x1841397030595500df03802ca5080df4254501400dec2404400fa802c019a71c05002a3805002d0eec069c4fdd004001e7c8000004e2008003034c00000cc50040016cac000006cb00c00380041d2017d6008001f1e031bc0fe4004000a308000012af (by decide+kernel)
theorem cDs:bGQ.Net 132178 11 2396 2467 0 0 1487 676 15983 2112600974:=bGQ.bGW 0x1c014f0200000138800c007d170000009c40040025fc80000039e0040023628000003e8004001d098000004e200c0047f900000121600c00434680000138800c00386d02c6014fa0080021410311c0b9e0040009c4000001388 (by decide+kernel)
theorem cDt:bGQ.Net 132178 11 1309 2481 0 0 1846 672 16344 2160360000:=bGQ.bGW 0x1c015b7bc0000138800c00826fc000009c401400b8118000013870040024ce8000003e8004001e758000004e2014007682800001fec00c00456840000138800400130140da00736008001fda031440e6c0040009c4000001388 (by decide+kernel)
end aaa.adI.bGP.cds
end
section
namespace aaa.adI.bGP.cds
open aap bF8 bF1
theorem cDh:bGQ.Net 132178 14 7398 2602 0 0 0 0 14977 1980257168:=bGQ.bGW 0x2401d1a900000138802401d1a9000001388004002e9600000027101c01217b000001388048028926800003a8100c006c050000009c4004001edc8000003e8004001edc8000003e80040019bc0000004e200c003d5580000138803800cfdf809ec86db0140049d7006602fa20040009c4000001388 (by decide+kernel)
theorem cDi:bGQ.Net 132178 14 7271 2729 0 0 0 0 14949 1987598670:=bGQ.bGW 0x2401d3e480000138802401d3e4800001388004002ed580000027101c0123378000013880080048c380000067d00c006cc38000009c4004001efc4000003e8004001efc4000003e80040019dbc000004e200c003db4c0000138803800d35781644848b014004a9580e502e250040009c4000001388 (by decide+kernel)
theorem cDj:bGQ.Net 132178 14 7207 2793 0 0 0 0 14935 1991274561:=bGQ.bGW 0x2401d526c0000138801401036f800000ae9004002ef580000027101c0124178000013880480291c0800003a5700c006d238000009c4004001f0c4000003e8004001f0c4000003e80040019ebc000004e200c003de4c000013880240088fc812505475014004af5812502d650040009c4000001388 (by decide+kernel)
theorem cDk:bGQ.Net 132178 14 7143 2857 0 0 0 0 14921 1994952401:=bGQ.bGW 0x2401d6d6c0000138801400ff4f800000b29004002f1580000027101c0124f78000013880480294a1800003a4900c006d838000009c4004001f1c4000003e8004001f1c4000003e80040019fbc000004e200c003e14c0000138800c002e09807701be7014004b55816502ca50040009c4000001388 (by decide+kernel)
end aaa.adI.bGP.cds
end
section
open aaa.aap.bF8 (bG0 bH1)
namespace aaa.adI.bGP.cds
open aap bF8 bF1
theorem cDC:Info 0 16 5 26000000000000000 26000000000000000 25975955132 ⟨5,15,3,1,1,88414⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,399,6755158,49200,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem cDM:aj0 0 16 5 26000000000000000 0 2111392 2308946 0 0 ⟨10000,33038275872,14977,32966480352,0,0⟩:=
 (buy cDC (bH1 0x2a04e6900bbbe46b0c20de126a4ad40000000000000000000575923d214d4ab5d600e3aa43226214da4133006dc43abce74908adf2aafc80 (bG0 0xbaa57b8dfa61e426c09637be100002c139fbc003)) Kq)
theorem cDD:bGP.af2.Valid 16 2 ⟨14,7398,2602,0,0,0,0,14977,1980257168⟩:=
 ⟨cDh,by decide,by decide,by decide⟩
theorem cDN:aj0 0 16 5 26000000000000000 1 2111392 2308946 132178 174989 ⟨10000,33045644704,14949,33069261380,1980257168,14977⟩:=
 (buy cDC (bH1 0x1d58dbca02acc5c22e776b932ff18e021c88d5f3c292ecaf014f4a09bd0eb05845c03fcb9d701af9f40965206a7316c8d421da7ad947cc18 (bG0 0x4690407d10c0fde78c4710fcde006091c9368d47cd5400030119980006)) Kq)
theorem cDE:bGP.af2.Valid 16 2 ⟨14,7271,2729,0,0,0,0,14949,1987598670⟩:=
 ⟨cDi,by decide,by decide,by decide⟩
theorem cDO:aj0 0 16 5 26000000000000000 1 2111392 2308946 132178 174578 ⟨10000,33049591264,14935,33120723854,1987598670,14949⟩:=
 (buy cDC (bH1 0x1d0baa540273872ae04ef37635360c029ec828fbe28bc7550140966bbd6da8617b0043d68ca791eb480cc82083d3245655e7147ad947cc18 (bG0 0x38a001099004e70017690071000228500ab10035e101147805ab201e89cb84d483a69cbe3564148ed6ad587e2eaeb06ccdf578c0176e190bcf61d80002c1094e8014)) Kq)
theorem cDF:bGP.af2.Valid 16 2 ⟨14,7207,2793,0,0,0,0,14935,1991274561⟩:=
 ⟨cDj,by decide,by decide,by decide⟩
private theorem cDu:aj0 0 16 5 26000000000000000 1 2111392 2211809 132178 174371 ⟨10000,33053537824,14921,33172213614,1991274561,14935⟩:=
 buy cDC (bH1 0x26d8a8b608158c89f96ecc18d6087e11563f53fcb15f7c4b83a4759946e974c4a0010fb1c0c3a8d24be2aa29149475b8788aa2a6f8ca850a (bG0 0x598002fc0019a000da800740003e800218001208009b800538002d200189800d4800738003f4002268012f0cf12034df804f9d82b7c017cf40d1200731c83f7f023218137f20ada2860e60364381e7ca112fb89b708582c4322d61ca3a906160964245646c3191d9c725104b0894b7a544faaf5a91a4c10e65a67c027c177200052fbb9009e74c0002a1055a0032)) Kq
private theorem cDv:aj0 0 16 5 26000000000000000 1 2211810 2308946 132178 174371 ⟨10000,33053537824,14921,33172213614,1991274561,14935⟩:=
 buy cDC (bH1 0x27e371500900a4b8787ca98acb86ce0f0320f90381ce0db1043b649f154687aa1dc110038bd88e80e6d4e028de946e03f9ea0caa078ab65d (bG0 0x16f5003826008b58015f880387b009496019158f0d3599c79f1fbb045a7bdd08a70b137a791d0999ccc2602f741710b325c80002e10fbe4010)) Kq
theorem cDP:aj0 0 16 5 26000000000000000 1 2111392 2308946 132178 174371 ⟨10000,33053537824,14921,33172213614,1991274561,14935⟩:=
 ((aj0.bHP cDu cDv))
theorem cDG:bGP.af2.Valid 16 2 ⟨14,7143,2857,0,0,0,0,14921,1994952401⟩:=
 ⟨cDk,by decide,by decide,by decide⟩
private theorem cDw:aj0 0 16 5 26000000000000000 1 2111392 2211809 132178 153171 ⟨10000,33057484384,14907,33223858858,1994952401,14921⟩:=
 buy cDC (bH1 0x276881ca0936fc537734f25ddec6ac20d85bef7fbe4114f102b881af703b15880441817f4efd9dab8dc08529e504f6a8f9e280ab626ac536 (bG0 0x1b92c0425800a17c818e2083e3aa09e31c199a1843b110b736d1fcc105abc4109afc317d3992e741a0c008030059690c3ddcc0002e10fde8010)) Kq
private theorem cDx:aj0 0 16 5 26000000000000000 1 2211810 2308946 132178 153171 ⟨10000,33057484384,14907,33223858858,1994952401,14921⟩:=
 buy cDC (bH1 0x270f75d208d815a9e683c6e2e2f6d41d3ed97a90594fa66102be257bb9b8f5c4f681698d20dab9d59c1f3d29b2c4d33ef9e280a9d80a9932 (bG0 0x1b87a0423cc0a133018d5b03e1be09ddf6198ac84382e0b6a501faf385a5a21084d9b1279491a8219c5f0802f69f310ad52900002e10fba0010)) Kq
theorem cDQ:aj0 0 16 5 26000000000000000 1 2111392 2308946 132178 174164 ⟨10000,33057484384,14907,33223858858,1994952401,14921⟩:=
 (aj0.b4F (k:=153171) ((aj0.bHP cDw cDx)) (buy cDC (bH1 0x189084ae01d5748dd4addbbd8a02da0afbd1a6236a6921498043e4704be9cdbfadc04e98b23150f26306e141903377e4c9d5e06ae506a400 (bG0 0x21d7ecc892cdfd700000213b634001)) Kq))
theorem cDH:bGP.af2.Valid 16 2 ⟨14,7079,2921,0,0,0,0,14907,1998641347⟩:=
 ⟨cDl,by decide,by decide,by decide⟩
theorem cDR:aj0 0 16 5 26000000000000000 1 2111392 2308946 132178 173956 ⟨10000,35626780096,15486,35489320000,1998641347,14907⟩:=
 (aj0.bHP (k:=2211897) (aj0.b4F (k:=153067) (buy cDC (bH1 0x166821f600eafb9f3da8f7b0cc3dce0516d311f17f4212e880000000000000000000382067c883a22bd55b2203333a6f46bbf261682606f8 (bG0 0x3ee4083b011470243e04c180a028150f02c4c05d6c0c51819fe036ee074300f618209b04524092f413868298e058a60bd1c19420360f073de0f8782165847d809afe14eb42d3a062130d4da1ced03f11889b312d28294845aad0c7bf1b8b23ce1086fc92bab29a685ce24cf4d9cf2c40cde9106544722d5c565378e16fdf3c0c4dc296f0747e3ec14d5dddbc549b991a2001e572095cbbe40002610289403e)) Kq) (buy cDC (bH1 0x166821f6018501d7c11e617ef48e380ac1d5483648205b5e80000000000000000000445d7b5283b7a2220842033380d146bbf261682606f8 (bG0 0x17c34534000000512d0000)) Kq)) (buy cDC (bH1 0x18403e9e01272f8a1abf99d2662492049af7b548f4e256b88000000000000000000042d950ac04a9d466be19ff733924c4592a69afc606f8 (bG0 0x3c6007eb8109a022e60494009a18144402aa805a0c0bdd01915034f8070240ed701f78042d608e0012e382838055d20b730187f8346c070780f1a4207904601097081469c2c3005fe80d0961c6383dff887921295a28d3059f18c6761b74c3ceec877312e0f2a2ac5e784d3e01dc6e43116971e154e7b004c6c2b6f2f0a200bcbb0ea778d6f7371d5f6aec3e2241d78cc0023b1b8987ea3400026102c0803e)) Kq))
theorem cDI:bGP.af2.Valid 16 2 ⟨14,4514,5486,0,0,0,0,15486,2160460000⟩:=
 ⟨(cDm.bH2 (by decide)),by decide,by decide,by decide⟩
theorem cDS:aj0 0 16 5 26000000000000000 0 2308947 2510544 0 0 ⟨10000,35626780096,15486,35489320000,0,0⟩:=
 (aj0.bHP (k:=2405995) (buy cDC (bH1 0x18dad204014ffdf6cb2b490d5167fe0000000000000000000000000000000000000042ab37cc17b2fb31da01f9132373c36bca6c64663b03 (bG0 0x2612c0b09d03394c0f2ff0482e415a7506911c204050a08d432b53104924553f31c747c9b3653603e531d296ce416630a3cbf1ee0160b5689c8a8880002c108360014)) Kq) (buy cDC (bH1 0x19b380aa016a63be6bc239c1e4eaf8000000000000000000000000000000000000004133048391d602bfc701e802fecc436bca702d05d2ed (bG0 0xa3cb41bbab04d9210e19c02b06048b2899e25fc703517aee13a047c1ab0a790fe40002e10f94800a)) Kq))
theorem cDL:bGX 0 16 5 26000000000000000 (131962*16) 2510544 2:=
 (bGX.join (((((((bGZ cDD cDM).step (m:=174989) Kq cDE cDN).step (m:=174578) Kq cDF cDO).step (m:=174371) Kq cDG cDP).step (m:=174164) Kq cDH cDQ).step (m:=173956) Kq cDI cDR).done (by decide) Kq) ((bGZ cDI cDS).done (by decide) Kq))
theorem cDT:aj0 0 16 5 26000000000000000 0 2111392 2510544 0 0 ⟨10000,32793943968,14517,33703102710,0,0⟩:=
 (buy cDC (bH1 0x29ff14180bb72d52d634998999fecc0000000000000000000577f88a5a631b8ec580e42b74899d3803e43d006d943bc0e6500eadf2aafc80 (bG0 0xb7d3fb63dce1e4675e9628d0bc0002c139fbc003)) Kq)
theorem cDJ:bGP.af2.Valid 16 3 ⟨13,6137,0,1202,1063,0,396,14517,1987598670⟩:=
 ⟨cDn,by decide,by decide,by decide⟩
theorem cDU:aj0 0 16 5 26000000000000000 1 2111392 2510544 132178 175840 ⟨10000,32090252672,14156,33798675889,1987598670,14517⟩:=
 (buy cDC (bH1 0x1d5e31d6028f44609bcf30cbd24028020a83e2e64cd38deb0153f220c62b11b3fc003fe26043f31ef43658206683185cd200887ad947cc18 (bG0 0x16b5001f6f402d3f804475406e8f80c34846d8dea1e3ba5dd2ef204ac54a8c23d8cc0003011110000a)) Kq)
theorem cDK:bGP.af2.Valid 16 3 ⟨13,5945,0,1318,1419,0,0,14156,1994950453⟩:=
 ⟨cDo,by decide,by decide,by decide⟩
theorem cDV:(bGY 0 16 5 26000000000000000 2111392 2510544 3 ⟨13,5945,0,1318,1419,0,0,14156,1994950453⟩):=
 (bGZ cDJ cDT).step (m:=175840) Kq cDK cDU
theorem cDy:aj0 0 16 5 26000000000000000 1 2111392 2211897 132178 154306 ⟨10000,32449023712,14239,34037608830,1994950453,14156⟩:=
 buy cDC (bH1 0x1c4b5336026180da40d7fa366ac6360abfa206aeb8fc79cd808def37a55689da1bc07455b337f126921b1c29a883bf39dae8087af247cc18 (bG0 0x20180847021f808c80242c09520267809ef028f00a9202bbc0b4802ebc0c0c031e80ceb035600dd60394c0ed803d880ff904228113204764128604d2414060535015b505a40178606224199206ab01be1074601e6f07f28214a08b74247e09920282d0a8882c4a0ba4430f60ce2836570e5003c730ff00436a11d4c4b6c13fb854c9167885f82196346bfa1cc247a7c20ab08b8f253e89f542aa34b67e30e50d1c938380f16440d1d16484abfd40da5622971eb63199a8cc71b35e5928180a277d9247a6b89a342aae7cb3b86ec9ec228b21dfcda3b47fad546c000ceb68bef5d10000241020c8062)) Kq
private theorem cDA:aj0 0 16 5 26000000000000000 1 2111392 2163284 154307 176434 ⟨10000,32449023712,14239,34037608830,1994950453,14156⟩:=
 buy cDC (bH1 0x27599c6c08dcc711b5a685b5e6b8a635cb033e20ef40063901aec65810e7687aaac1e0672bad3cb16dbbf1328a45684ff9b642ab21aac060 (bG0 0xa7f40590202f390191300d57c071a603c99020580114b40942604f6f02aa5016f140c5ca06abf039b781f42810f96093b90508582bfc0181860d3a70747c8404682394613bf90afe586236c370181eebf116f789dcdc598c032ff71d1f490ac4c990c057fa5329759d135d0ac4a9859c567fab0aa4db0f4eed4407fe06c3948e0055d9a105010680002a1057c0032)) Kq
private theorem cDB:aj0 0 16 5 26000000000000000 1 2163285 2211897 154307 176434 ⟨10000,32449023712,14239,34037608830,1994950453,14156⟩:=
 buy cDC (bH1 0x1ca9ee5a0293648075dd1467442baa0cb21d541f89b8141180c9d1ea2314bdba60007283e958137a3f6923395373ada15ae8087c9787cc18 (bG0 0x148530315bc0781e41280182e3f80758421301083234a887b5b17838c42f384c364b243ceb6af6132d7d4a02281fb8c5517580002e10b894010)) Kq
theorem cDz:aj0 0 16 5 26000000000000000 1 2111392 2211897 154307 176434 ⟨10000,32449023712,14239,34037608830,1994950453,14156⟩:=
 (aj0.bHP cDA cDB)
end aaa.adI.bGP.cds
end
section
open aaa.aap.bF8 (bG0 bH1)
namespace aaa.adI.bGP.cds
open aap bF8 bF1
theorem cD5:aj0 0 16 5 26000000000000000 1 2111392 2510544 132178 176434 ⟨10000,32449023712,14239,34037608830,1994950453,14156⟩:=
 (aj0.bHP (k:=2211897) (aj0.b4F (k:=154306) cDy cDz) (aj0.bHP (k:=2308946) (aj0.b4F (k:=154306) (buy cDC (bH1 0x190c7cb201cab8e2dcdfc1f0e99af201bb7eb8508d31ae30009c336483fb7e0995802578a0e7e2508683e42086b2a2b948363a6ae5066c88 (bG0 0x21eab05e12bc54a00000213b634001)) Kq) (buy cDC (bH1 0x1917a77e01cad1e694e2f52e80780402124d2b3d2f5c7815009fe0e0f3980cfe1e8025ce6ef708c06fa970287f52a4cb47420e6ae5066c88 (bG0 0x21ee9a8e92b3d0840000213b634001)) Kq)) (buy cDC (bH1 0x21697194061204ef4e50d2dd96672a021548632996efe02081dc7de00b0141eb03804ab54127ee3daed368204e130a6dc583108afec7cc18 (bG0 0x23aa47c000000073d54000)) Kq)))
theorem cDX:bGP.af2.Valid 16 3 ⟨13,5328,0,1702,1268,0,0,14239,2013329910⟩:=
 ⟨cDp,by decide,by decide,by decide⟩
theorem cD6:aj0 0 16 5 26000000000000000 1 2111392 2510544 132178 174885 ⟨10000,38182662912,16344,35950300000,2013329910,14239⟩:=
 (aj0.bHP (k:=2211897) (buy cDC (bH1 0x17575d54013d35ab17b7c4d92b89a005b87f58c02bf77cd5000000000000000000003f078f983e13ea3cf1220b23466e45468a659c4606f8 (bG0 0x534dc3fdbbaa0ef0b000d062fe40002e121df0003)) Kq) (aj0.bHP (k:=2308946) (buy cDC (bH1 0x19443a2c0192561e8e903f098bbd2e06e3f59a80799cb870000000000000000000004cdf01c4d56b0c02212207634d52c2f05a6e3f4606f8 (bG0 0x51165ffd2e72108b4080db14e740002e124c00003)) Kq) (aj0.bHP (k:=2405995) (buy cDC (bH1 0x1748747e014fc33ae60aebc7fd6870039d63674956b697b200000000000000000000356ab04949bb0a524219ce92f860bd1ad8659c4583d1 (bG0 0x21c5c90f1183d4980000213873c001)) Kq) (buy cDC (bH1 0x1863685001d6d0f0a0eeadc0eda8e80410dc1609e9e34889800000000000000000003cbb4560cf52e1a35419ce9300db3d1ad86a874583d1 (bG0 0x198ad17c00000058c70000)) Kq))))
theorem cDY:bGP.af2.Valid 16 3 ⟨13,2544,0,2856,1744,0,0,16344,2160460000⟩:=
 ⟨(cDq.bH2 Dp),by decide,by decide,by decide⟩
theorem cD2:bGX 0 16 5 26000000000000000 (131962*16) 2510544 3:=
 (((cDV.step (m:=176434) Kq cDX cD5).step (m:=174885) Kq cDY cD6).done Dp Kq)
theorem cD7:aj0 0 16 5 26000000000000000 0 2111392 2510544 0 0 ⟨10000,39498905632,16345,36411280000,0,0⟩:=
 (aj0.bHP (k:=2308946) (buy cDC (bH1 0x188fea78015dc544506099a6081fda000000000000000000005b6c4a8fe06c1536402fd7edb90ae3c9099d012f12d9aa49d5e06ae5066c88 (bG0 0xb50a81e93585539e0f6a9e2ead309534e1fb3af721d3d9fe22c040677d0aaf13a40002e10ed8c00a)) Kq) (buy cDC (bH1 0x1b0c385c019e93dfc7f6c0131058ba00000000000000000000b7227fc881664475c02ae827918dcbf1b0fb0096529feac7a70473fb066c88 (bG0 0x2c4002f40030c0033c00364003a4003c40040c004440047c004cc0051c00564005c4006280068c007040078c00804008ac0095400a1400ad400bc400cc400de400f1c010840121c013ec015e9844dc6648420b2423cac2742c2b2cc2f96c349543a3f440b0c480545065c59f6c64ea4717147fc18903eca3004b8544d0734eb82d0989d2a5ed4d9857276d97db5bc4d5de01dfb0a61188600286b40a33e9d00002810305003e)) Kq))
theorem cDZ:bGP.af2.Valid 16 4 ⟨12,2749,2055,2034,1128,0,0,16345,2160460000⟩:=
 ⟨(cDr.bH2 Dp),by decide,by decide,by decide⟩
theorem cD3:bGX 0 16 5 26000000000000000 (131962*16) 2510544 4:=
 ((bGZ cDZ cD7).done Dp Kq)
theorem cD8:aj0 0 16 5 26000000000000000 0 2111392 2308946 0 0 ⟨10000,38576830688,15983,36345810714,0,0⟩:=
 (buy cDC (bH1 0x203c1f9c032b89e2dc89ee168860d600000000000000000001a634c0cf8b20cc038046eadca8ba5580a1fc00624306584c5b3a872ea7cc18 (bG0 0x6090034b001cbc00fc4008a7004c3002a2c0176400d0100747804148024ce014da00be1806cd803ec60246e0155080c91c077b80480b02bd601b0a410ec80ac7906ffd04a727135eb9643256d80b5c0a20ff273e8e0bb349ea023a0098b0b8b75f6300002a105edc024)) Kq)
theorem cD0:bGP.af2.Valid 16 5 ⟨11,2396,2467,0,0,1487,676,15983,2112600974⟩:=
 ⟨cDs,by decide,by decide,by decide⟩
theorem cD9:aj0 0 16 5 26000000000000000 1 2111392 2308946 132178 164014 ⟨10000,39816606464,16344,36872260000,2112600974,15983⟩:=
 (buy cDC (bH1 0x189190ec02079bf4430cfe095b5af815185089bbe33a7be9800127f889e14991e28062c9066dc935d6371f621213c9b644592a6b19c606f8 (bG0 0x19de4c3800000059410000)) Kq)
theorem cD1:bGP.af2.Valid 16 5 ⟨11,1309,2481,0,0,1846,672,16344,2160460000⟩:=
 ⟨(cDt.bH2 Dp),by decide,by decide,by decide⟩
theorem cEa:aj0 0 16 5 26000000000000000 0 2308947 2510544 0 0 ⟨10000,39816606464,16344,36872260000,0,0⟩:=
 (aj0.bHP (k:=2405995) (buy cDC (bH1 0x1a04aa2e018e9edb3cac6598bb50b40000000000000000000003116911fdcbdd5d004d21444e65a62e0d2d0202e339dfc7a7047170666c88 (bG0 0x285880bb2f036a701017904c76816eff06f430222670a9ed835a851139305a1cb1e0d70a3c6f38e93941a89723e327f4a3d4b6fa016ecb88a4e06100002c108980014)) Kq) (buy cDC (bH1 0x1bcc428201f7db1555bdfe4ee4543c0000000000000000000001e3b3af68400f31c05c26faf75ec21c50f10214434b18c7a704795be66c88 (bG0 0xaeabc1d939052c3f0f0d342df49494ccfa04b9478926bd15d1204e116b8b41c4f80002e110db000a)) Kq))
theorem cD4:bGX 0 16 5 26000000000000000 (131962*16) 2510544 5:=
 (bGX.join (((bGZ cD0 cD8).step (m:=164014) Kq cD1 cD9).done Dp Kq) ((bGZ cD1 cEa).done Dp Kq))
theorem cDW:Low 0 16 5 26000000000000000 (131962*16) 2510544:=
 by
 apply pack Dp Dp
 intro t hl hu
 change 2≤t at hl
 interval_cases t
 · exact cDL
 · exact cD2
 · exact cD3
 · exact cD4
theorem cdV:bGc 16 5 26000:=
 by
 refine bIM (j:=2510544) Dp Dp Dp ?_ ?_
 · exact⟨by decide,by decide+kernel,[⟨6459,3944,6598,126,2520951,103125919161671⟩,⟨2834,1727,2896,55,2548018,3815180474519⟩,⟨1095,671,1120,21,2608778,86492344916⟩,⟨1013,634,1041,19,2753516,68061282185⟩,⟨725,467,750,13,3015787,19838059922⟩,⟨1163,802,1254,21,3446845,168700037087⟩,⟨777,558,834,13,3743796,38141519489⟩],by decide+kernel⟩
 exact⟨cDW,by omega,by omega⟩
end aaa.adI.bGP.cds
end
section
namespace aaa.adI.bGP.cds
open aap bF8 bF1
theorem cJV:bGQ.Net 132178 15 7334 2666 0 0 0 0 14963 1983944174:=bGQ.bGW 0x40039208000001f402401d2c900000138802401d2c9000001388004002eb600000027101c01225b000001388048028c07800003a7300c006c650000009c4004001eec8000003e8004001eec8000003e80040019cc0000004e200c003d8580000138803800d19e8102485b1014004a3700a602ee20040009c4000001388 (by decide+kernel)
theorem cJW:bGQ.Net 132178 15 4514 5486 0 0 0 0 15486 2160385925:=bGQ.bGW 0x380368a1c00001e3f03402f557c00001e3f00400379c00000027102c0226ac000001e3f0fc0b6dc781498bbb800c0080c88000009c4020012e6dc00001e3f01400c59d012fc10af004001e3f0000004e202c01305c041a438b200c004c6d816c80fbc02400b8530baa034e6014005abd0baa00dd6004000ab70000011a2 (by decide+kernel)
theorem cJX:bGQ.Net 132178 14 6137 0 1202 1063 0 396 14517 1987598670:=bGQ.bGW 0x2401e051c0000138802401e051c0000138800400301440000027101c012ab640000138801000a12e406540bb9090053cd0039b0722d004001f5e0000003e807803319f018188a4106c02c5a681a207fc100c003d81c00001388008001f0c8033c125d014004a2f80a102ef10040009c4000001388 (by decide+kernel)
end aaa.adI.bGP.cds
end
section
namespace aaa.adI.bGP.cds
open aap bF8 bF1
theorem cJY:bGQ.Net 132178 14 2544 0 2856 1744 0 0 16344 2160360000:=bGQ.bGW 0xb40aaa7202f00646803402f5be00b401e2801c015e620000013882041811d8121a173f802401a5a38123419f900c007461005c80ada07c04a64c045606eb006c03554603dc07a3000c004c240000011f800c0046ac00000138800400110c0000009c4004000df400da00b280040009c4000001388 Kq
theorem cJZ:bGQ.Net 132178 13 3021 2075 1883 1138 0 0 16234 2145777652:=bGQ.bGW 0x1dc1b0e0488041107e068052cdd8172c453c0b408ec91c2e5876f01040b31f8c3920cb4202c01955cc05642a29028016c9fc04a426a7004001e1a4000004e2014007784800001fb500c0044864000013e800c0038f9426901611008001fb5032340eb60040009f4000001328 Kq
theorem cJ0:bGQ.Net 132178 13 2871 2541 1791 1006 0 0 16344 2160384893:=bGQ.bGW 0x1dc1b10f485f4115220b4090472c1fe8790001c015794c047013be1040b361f42060cede02c01965f4003c2aef01400aeb14000014da004001e7c4000004e2014007884c00001fec00c004312c000014da00c003a7dc2c5014fd0080020110376c0dfe004000a6d000001236 Kq
theorem cJ1:bGQ.Net 132178 12 3688 1314 803 0 848 848 15510 2050088826:=bGQ.bGW 0x1480ed40701894de7801400e414801a00db804c02e9e1c00b03dbc0040026ab4000003500040021794000003e8004001b5ec000004e2004001b058000004f700c0040e1c00001388024009aea8521048810140050ef8521021710040009c4000001388 Kq
theorem cJ2:bGQ.Net 132178 12 1309 2481 0 0 1846 672 16344 2160360000:=bGQ.bGW 0x1c015b7bc0000138801c015b7bc0000138800c00826fc000009c401400b8118000013870040024ce8000003e8004001e758000004e2014007682800001fec00c00456840000138800400130140da00736008001fda031440e6c0040009c4000001388 Kq
end aaa.adI.bGP.cds
end
section
open aaa.aap.bF8 (bG0 bH1)
namespace aaa.adI.bGP.cds
open aap bF8 bF1
theorem cJ3:Info 0 17 5 17500000000000000 17500000000000000 17474213452 ⟨5,16,3,1,1,88450⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,453,7655846,49200,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem cKh:aj0 0 17 5 17500000000000000 0 2243354 2568636 0 0 ⟨10000,35020001846,14963,35002042610,0,0⟩:=
 (buy cJ3 (bH1 0x1f51beda037f3fe3159d375cede368000000000000000000017e18f6b9eed1fb0d804249cfb295ffc4444f0065b30dedc1837080f107cc18 (bG0 0x14941f5a5bea1590138114a8e900002e12afb4003)) Kq)
theorem cJ5:bGP.af2.Valid 17 2 ⟨15,7334,2666,0,0,0,0,14963,1983944174⟩:=
 ⟨cJV,by decide,by decide,by decide⟩
theorem cKi:aj0 0 17 5 17500000000000000 1 2243354 2568636 132178 174782 ⟨10000,37673688604,15486,37649780000,1983944174,14963⟩:=
 (aj0.bHP (k:=2325553) (aj0.b4F (k:=153480) (buy cJ3 (bH1 0x1782311c011e931c206a2b75383e960424e99b186264f638000000000000000000003ccf9b729cf4fb03f819f2632e89b7d89a65cc2606b1 (bG0 0x312100e367042380136f805c0a41b7aa0849e0287130c7a103e68a13c95465d782144bcb057e3b1f093ee936ad6ba2f056ae1c8c0117ed70ad204340002c107b64014)) Kq) (buy cJ3 (bH1 0x17d0458001889fa8a3e18c57991ac008cb2be6ca14708d6480000000000000000000471f9f9371b534b25931f2635a7037d89a672905f251 (bG0 0x1bf7e2392b5d42400000039504001)) Kq)) (aj0.bHP (k:=2404081) (buy cJ3 (bH1 0x18f62d960176624c84ce09dd3427b4034626abc7e30def8880000000000000000000479033f8086d069afc11f263382eb71bc46c4ba625aa (bG0 0x50b4610cd283d4278fa0d246ce2107b00538c60a5600002e016900006)) Kq) (buy cJ3 (bH1 0x19cbf77a0190143b8702d7fd022b2601b8096ab59826752b8000000000000000000048511e040082f7c04209f26323c2b5f1d2701385f251 (bG0 0x276c9441d8f878acbcf8cb7e3f4242081c7e88c80461800030117598006)) Kq)))
theorem cJ6:bGP.af2.Valid 17 2 ⟨15,4514,5486,0,0,0,0,15486,2160460000⟩:=
 ⟨(cJW.bH2 Dp),by decide,by decide,by decide⟩
theorem cKd:bGX 0 17 5 17500000000000000 (131962*17) 2568636 2:=
 (((bGZ cJ5 cKh).step (m:=174782) Kq cJ6 cKi).done Dp Kq)
theorem cKj:aj0 0 17 5 17500000000000000 0 2243354 2568636 0 0 ⟨10000,34712771994,14517,35690701380,0,0⟩:=
 (buy cJ3 (bH1 0x1f5b30420380a7a480e78bcd2362a4000000000000000000017f200662f94bba7600420d331142a304a1e80064230d3741837080f107cc18 (bG0 0x1527772e0a1a15ba110114a8e900002e12afb4003)) Kq)
theorem cJ7:bGP.af2.Valid 17 3 ⟨14,6137,0,1202,1063,0,396,14517,1987598670⟩:=
 ⟨cJX,by decide,by decide,by decide⟩
theorem cKk:aj0 0 17 5 17500000000000000 1 2243354 2568636 132178 175840 ⟨10000,40342980144,16344,38110760000,1987598670,14517⟩:=
 (aj0.bHP (k:=2325553) (aj0.b4F (k:=154009) (buy cJ3 (bH1 0x165b88ca0103168c60572247f5c5dc03871d82bedbf21d1900000000000000000000344a1f062ee5da974e19e2231a59369bc860bc25e4aa (bG0 0x27dd544206b4773108eebcae094bb606a0be90b8da01000030114274006)) Kq) (buy cJ3 (bH1 0x167f6d6c011649f4d133cf7a03ae12060d5e8c45f40dd9018000000000000000000039267955e9a054c28d29e22332b0352f4c616e85c6f9 (bG0 0xc290f46835c0db83be8d52c0380002e0207a8003)) Kq)) (aj0.bHP (k:=2404081) (buy cJ3 (bH1 0x1712b4800108e819be2f74aaf40cda0267d2bcb762706b6200000000000000000000346165fefcf9bf83e211d1e2fd95352f4c63ff85b370 (bG0 0xca2cc2204b05e5e710f2c032caa49fbd2a10f9072166786ac0a037d51f0ae0464c0002e10de3800a)) Kq) (buy cJ3 (bH1 0x1650b48400dc74ddc9388f7791a31000f6e06b2cdc995e4e00000000000000000000293ada018f38d2aabc09aa42bb6c33540460bc253763 (bG0 0xc1e5820a3085a8c010452e30c738998d49fd2a66e0c1f79f56203637510a7a3bac0002e10d6f800a)) Kq)))
theorem cJ8:bGP.af2.Valid 17 3 ⟨14,2544,0,2856,1744,0,0,16344,2160460000⟩:=
 ⟨(cJY.bH2 Dp),by decide,by decide,by decide⟩
theorem cKe:bGX 0 17 5 17500000000000000 (131962*17) 2568636 3:=
 (((bGZ cJ7 cKj).step (m:=175840) Kq cJ8 cKk).done Dp Kq)
theorem cKl:aj0 0 17 5 17500000000000000 0 2243354 2568636 0 0 ⟨10000,41277814580,16234,38380869476,0,0⟩:=
 (aj0.bHP (k:=2404081) (buy cJ3 (bH1 0x18e0ef78016488f42c96ec2eee1dbe0000000000000000000077e4520e43806c10002ab9ad775083a2db2c00da72ba5ebd239e6ae5066c88 (bG0 0x19c4007930acd8c99a880647141df9309083c2c03c0d913443c13156fe46e13523d628bd4413f202d5244970773a479bdb450ee011f7dd0b9b240c0002c108190014)) Kq) (buy cJ3 (bH1 0x1baac7a60206da68646125c98675d8000000000000000000000453f7950eaed967c05ac2f8bcf24c48b378020d334d47c0a37277e4866c88 (bG0 0x1e75b0a400438db0146b347a54a3011493e1b8890747a8c4c042c75d0d12df200002c010a7000a)) Kq))
theorem cJ9:bGP.af2.Valid 17 4 ⟨13,3021,2075,1883,1138,0,0,16234,2145777652⟩:=
 ⟨cJZ,by decide,by decide,by decide⟩
theorem cKm:aj0 0 17 5 17500000000000000 1 2243354 2568636 132178 161478 ⟨10000,41656583728,16344,38571740000,2145777652,16234⟩:=
 (buy cJ3 (bH1 0x19e35870025c6664c712f471782ec61ff73797186881f38e000000000000000000007e1a96430667c7c5e1820b2400c8b42f36709185d2ed (bG0 0x1b70120c0000005dcf8000)) Kq)
theorem cKa:bGP.af2.Valid 17 4 ⟨13,2871,2541,1791,1006,0,0,16344,2160460000⟩:=
 ⟨(cJ0.bH2 Dp),by decide,by decide,by decide⟩
theorem cKf:bGX 0 17 5 17500000000000000 (131962*17) 2568636 4:=
 (((bGZ cJ9 cKl).step (m:=161478) Kq cKa cKm).done Dp Kq)
theorem cKn:aj0 0 17 5 17500000000000000 0 2243354 2568636 0 0 ⟨10000,38949732556,15510,37708265912,0,0⟩:=
 (buy cJ3 (bH1 0x1f62413a033dd825a637b495dd6796000000000000000000017c9197ea76798146804224923b0fdbeadaf7005fc30a3ebf603280f107cc18 (bG0 0x7ce080dbd741b90f0441e178fec620a6d0da0e96e2cc0003011add0006)) Kq)
theorem cKb:bGP.af2.Valid 17 5 ⟨12,3688,1314,803,0,848,848,15510,2050088826⟩:=
 ⟨cJ1,by decide,by decide,by decide⟩
theorem cKo:aj0 0 17 5 17500000000000000 1 2243354 2568636 132178 169015 ⟨10000,41976923696,16344,39032720000,2050088826,15510⟩:=
 (buy cJ3 (bH1 0x18bc8708020b4590fe4569d51d52200aea1123e7d9c17b59800858f5cc91e93a50404f43d966735279018339e223650f39083c6b3905d2ed (bG0 0x1a6e0428000000595b0000)) Kq)
theorem cKc:bGP.af2.Valid 17 5 ⟨12,1309,2481,0,0,1846,672,16344,2160460000⟩:=
 ⟨(cJ2.bH2 Dp),by decide,by decide,by decide⟩
theorem cKg:bGX 0 17 5 17500000000000000 (131962*17) 2568636 5:=
 (((bGZ cKb cKn).step (m:=169015) Kq cKc cKo).done Dp Kq)
theorem cJ4:Low 0 17 5 17500000000000000 (131962*17) 2568636:=
 by
 apply pack Dp Dp
 intro t hl hu
 change 2≤t at hl
 interval_cases t
 · exact cKd
 · exact cKe
 · exact cKf
 · exact cKg
theorem cdZ:bGc 17 5 17500:=
 by
 refine bIM (j:=2568636) Dp Dp Dp ?_ ?_
 · exact⟨by decide,by decide+kernel,[⟨4841,2937,4970,94,2580609,32626371167583⟩,⟨3046,1850,3129,59,2598774,5136132159298⟩,⟨1762,1074,1814,34,2642576,582936684768⟩,⟨826,511,841,15,2744228,29284863038⟩,⟨1733,1114,1833,33,2997649,660061010172⟩,⟨1876,1282,2025,34,3408921,1126985274915⟩,⟨748,532,807,12,3922072,33531110413⟩],by decide+kernel⟩
 exact⟨cJ4,by omega,by omega⟩
end aaa.adI.bGP.cds
end
end
