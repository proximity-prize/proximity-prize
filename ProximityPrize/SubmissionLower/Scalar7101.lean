import ProximityPrize.SubmissionLower.ScalarEvery20
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option Elab.async false
set_option linter.all false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000
open aaa
noncomputable section
namespace ce2.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aaa.aae
open ce2.aeP ce2.Raw ce2.aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open ProximityPrize.Benchmark abk.Protocol
variable{fam:Family}{ρ:K →+* k}{z:K}
variable[CharP k 2130706433][CharP E 2130706433][Infinite E]
 {δ:ℕ}
local notation "jets" => ajD E ρ fam
open ce2.ce0
set_option maxHeartbeats 2300000 in
theorem tKs(ρ:K →+* k)(fam:Family)(hd:ajh fam 131071)
  (P:ce0.Biv k)(hp:P≠0)(hl:0<P.natDegree)(hu:P.natDegree≤9):
  tKr (aSW ρ) (word ρ fam) P:=by
 have hc:(P.natDegree:k)≠0:=fun hzero=>Nat.not_dvd_of_pos_of_lt hl (by omega)
  ((CharP.cast_eq_zero_iff k 2130706433 _).mp hzero)
 have hP:(P.natDegree:Polynomial k)≠0:=by
  intro hzero
  have ht:=congrArg (Polynomial.eval (0:k)) hzero
  simp at ht
  exact hc ht
 have hinj:Function.Injective (ce0.tr P):=by
  intro x y hxy
  unfold ce0.tr at hxy
  exact mul_left_cancel₀ (mul_ne_zero hP (Polynomial.leadingCoeff_ne_zero.mpr hp))
   (add_left_cancel hxy)
 obtain⟨u,hu,v,hv,ne⟩:=Finset.one_lt_card.mp fam.many
 have hex:∃z∈fam.aaR,ce0.tr P ((fam.g z).map ρ)≠0:=by
  by_cases he:ce0.tr P ((fam.g u).map ρ)=0
  · refine⟨v,hv,fun he'=>ne (fam.inj hu hv ?_)⟩
    exact Polynomial.map_injective _ ρ.injective (hinj (he.trans he'.symm))
  exact⟨u,hu,he⟩
 obtain⟨z,hz,he⟩:=hex
 refine⟨(fam.g z).map ρ,(Polynomial.natDegree_map_le ..).trans (hd z hz),he,?_⟩
 obtain⟨s,hs,akt⟩:=aTj ρ fam hz
 rw[Finset.sum_boole]
 exact hs.ge.trans (Finset.card_le_card fun i hi=>
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,akt i hi⟩)
theorem tKA{B u:ℕ}(hs:aaa.adH.tKx B u):
  aaq.Below B u (99+B) (40+u) 6986000000000000:=by
 rcases hs with ⟨rfl,hb,hc⟩ | ⟨rfl,hb,hc⟩ | ⟨rfl,hb,hc⟩ <;>
  interval_cases B<;>decide+kernel
set_option maxHeartbeats 3900000 in
theorem tKu(h:Rich fam jets R H 6986000000000000)(g:Source ρ fam R E)
  (hd:ajh fam 131071)(hs:aaa.adH.tKx H.totalDegree (Raw.index H)):
  False:=by
 by_cases ht:(H.totalDegree+Raw.index H)*178276≤altitude 131071 H
 · exact(tKA hs).sound.not_ge (aTt h g ht (le_refl _) hd).le
 have hder:pderiv 3 H≠0:=by
  intro hzero
  apply h.full.derivative
  rw[pderiv_map,hzero,map_zero]
 choose μ hμ using fun i=>aIG h.toAtom.native (aSW ρ i) (word ρ fam i)
 have ha:aaa.Raw.Atom R H:=⟨h.prime,h.divides,h.positive⟩
 have hprec:∀i,aaa.adI.ajj (aSW ρ i) (word ρ fam i) H (μ i):=
  fun i=>⟨(hμ i).divides,(hμ i).next⟩
 obtain⟨a,w,m,e,hfee,F,hF,hn,he⟩:=aaa.adH.tKB E
  (aTl ρ) IRSProfile.card_index ha hprec rfl rfl hs hder
  (aFu 131071 h.prime.ne_zero) (le_of_not_ge ht) (tKs ρ fam hd)
 have hbelow:aaq.Below H.totalDegree (Raw.index H)
   (a+H.totalDegree) (w+Raw.index H) 6986000000000000:=hfee
 refine hbelow.sound.not_ge (le_of_lt ?_)
 change F∈awu k a w w 131071 (ajr 131071 (altitude 131071 H) m e) at hF
 obtain⟨table⟩:=g.table
 have hf:F≠0:=fun h=>hn (h ▸ dvd_zero H)
 obtain⟨x,hx⟩:=support_nonempty.mpr hf
 have hp:=(Nat.zero_le _).trans_lt (aGx.mp hF _ hx).2
 obtain⟨hb,hh⟩:=(aGA hp).mp hF
 apply aTn h table.toSetup hb hn
 intro z hz h₁ h₂
 obtain⟨s,hc,hs⟩:=aTj ρ fam hz
 exact aK4 (aTl ρ) ((Polynomial.natDegree_map_le ..).trans (hd z hz))
  hs hc hμ he h₁ h₂ hh
end ce2.adI
end
noncomputable section
namespace ce2
open abk.Protocol
open ce2.aeP ce2.adI
open scoped Classical
set_option maxHeartbeats 1500000 in
theorem tKv(fam:Family)(hcount:10000000000000000=fam.aaR.card)
  (hdeg:∀{z},z∈fam.aaR→(fam.g z).natDegree≤131071):False:=by
 let k:=AlgebraicClosure K
 let ρ:=algebraMap K k
 let E:=FractionRing (Polynomial k)
 let _:CharP k 2130706433:=charP_of_injective_ringHom ρ.injective 2130706433
 let _:CharP E 2130706433:=
  charP_of_injective_ringHom (afd E (F:=k)).injective 2130706433
 let _:Infinite E:=Infinite.of_injective (algebraMap (Polynomial k) E)
  (IsFractionRing.injective ..)
 obtain⟨F,hF,ha⟩:=adI.a6l (E:=E) ρ fam hcount hdeg
 obtain⟨g⟩:=adI.aS1 (E:=E) Biv.sources ρ fam hdeg
 have ht:Source ρ fam F E:=⟨hF,ha,⟨g⟩⟩
 have hd:ajh fam 131071:=fun _ hz=>hdeg hz
 apply Raw.tKd hF g aaq.complete
 all_goals
  intro H h hb hu
  apply tKu h ht hd
  rw[hb,hu]
  unfold aaa.adH.tKx
  decide
end ce2
end
namespace ieH.Protocol
open Polynomial ProximityPrize.Benchmark ieG
noncomputable section
private theorem tKz{f:Polynomial K}(hf:f.degree<(P1.k:WithBot ℕ)):
  f.natDegree≤131071:=by
 by_cases hz:f=0
 · simp[hz]
 have a:f.natDegree<131072:=(natDegree_lt_iff_degree_lt hz).mpr hf
 omega
theorem tKy(s:Finset (Polynomial K))
  (hs:s.card≤ ieS+1)
  (hd:∀f∈s,f.degree<(P1.k:WithBot ℕ)):
  ∃z:K,(∀i:I,P1.node i≠z)∧Set.InjOn (fun f=>eval z f) (s:Set (Polynomial K)):=by
 classical
 let bad (p:Polynomial K×Polynomial K):=(p.1-p.2).roots.toFinset
 let collision:=(s ×ˢ s).biUnion bad
 let nodes:Finset K:=Finset.univ.image P1.node
 have hcol:collision.card≤ s.card*s.card*131071:=by
  rw[←Finset.card_product]
  refine Finset.card_biUnion_le_card_mul _ _ _ ?_
  intro p hp
  obtain⟨hu,hv⟩:=Finset.mem_product.mp hp
  exact(Multiset.toFinset_card_le _).trans ((card_roots' _).trans
   ((natDegree_sub_le _ _).trans (max_le (tKz (hd _ hu)) (tKz (hd _ hv)))))
 have hnodes:nodes.card≤262144:=
  Finset.card_image_le.trans (le_of_eq (Finset.card_univ.trans IRSProfile.card_index))
 have hsmall:(collision ∪ nodes).card<(Finset.univ:Finset K).card:=by
  rw[Finset.card_univ,ieN.C64.ieY]
  exact lt_of_le_of_lt ((Finset.card_union_le _ _).trans
   (Nat.add_le_add (hcol.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hs hs))) hnodes))
   (by decide+kernel)
 obtain⟨z,_,hz⟩:=Finset.exists_mem_notMem_of_card_lt_card hsmall
 refine⟨z,fun i hi=>hz (Finset.mem_union.mpr (Or.inr
  (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩))), ?_⟩
 intro f hf g hg hfg
 by_contra hne
 apply hz
 refine Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr
  ⟨(f,g),Finset.mem_product.mpr ⟨hf,hg⟩, ?_⟩))
 change z∈(f-g).roots.toFinset
 rw[Multiset.mem_toFinset,mem_roots (sub_ne_zero.mpr hne),IsRoot.def,eval_sub]
 exact sub_eq_zero.mpr hfg
end
end ieH.Protocol
noncomputable section
namespace ieH.Protocol
open Polynomial ProximityPrize.Benchmark ieG abk.a5m.Orbit
open scoped Classical
abbrev tKt:ℕ:=9999999999999999
theorem tKw:CJ0.ieM A tKt:=by
 intro w
 have hfin:(CJ0.close A w).Finite:=
  (ReedSolomon.closePolynomialSet_finite_and_ncard_mul_choose_le CJ0.node w
   (show CJ0.k≤A by decide)).1
 refine⟨hfin, ?_⟩
 by_contra! h
 obtain⟨s,ss,hs⟩:=Finset.exists_subset_card_eq
  (show tKt+1≤hfin.toFinset.card by
   rw[←Set.ncard_eq_toFinset_card _ hfin];exact h)
 have hs':∀f∈s,f∈CJ0.close A w:=fun f hf=>hfin.mem_toFinset.mp (ss hf)
 obtain⟨z,_,hi⟩:=tKy s (by rw[hs];decide) (fun f hf=>(hs' _ hf).1)
 let t:=s.image (eval z)
 have ht:t.card=tKt+1:=(Finset.card_image_of_injOn hi).trans hs
 have hu:∀x∈t, ∃f∈s,eval z f=x:=fun _ hx=>Finset.mem_image.mp hx
 choose! g hg he using hu
 have hn:Set.InjOn g (t:Set K):=by
  intro x hx y hy heq
  rw[←he x hx,←he y hy,heq]
 have hd:∀x∈t,(g x).natDegree≤131071:=by
  intro x hx
  by_cases hz:g x=0
  · simp[hz]
  exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hz).mpr (hs' _ (hg _ hx)).1:
   (g x).natDegree<131072)
 have hm:∀x∈t,178276≤(marks w (g x)).card:=
  fun x hx=>(hs' _ (hg x hx)).2
 let fam:aaa.Family:=⟨w,g,t,by rw[ht];decide,hm,
  fun {x} hx=>(hd x hx).trans (by decide),hn⟩
 exact ce2.tKv fam ht.symm (fun {x} hx=>hd x hx)
end ieH.Protocol
end
