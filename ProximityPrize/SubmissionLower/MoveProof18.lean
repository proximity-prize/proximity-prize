import ProximityPrize.SubmissionLower.MovePlan18
import ProximityPrize.SubmissionLower.MoveCheck18
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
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
open Plane
open Deck
variable{δ₀:Derivation ℤ Φ Φ}
theorem plain_forbid{χ:I→ℕ}{fee:Bill}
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
  (hdeg:(row.hazard=1∧(toE H).degreeOf 3≤1)∨(row.hazard=2∧(toE H).degreeOf 3≤5))
  (hguard:Multiplicity φ δ₀ row.mult∨(row.mult=2∧Plane.Flux18.Safe φ δ₀ (width (toE H))))
  (hQ:width (toE H)≤row.q)
  (ok:Lane18.Allowed H.totalDegree (Raw.index H) row)
  (hcost:1000000*((p:ℚ)+4)<I₀.card)
  (hp:o.test18 row H.totalDegree (Raw.index H) a w l e p 0=true)
  (hμ:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))(hχ:∀i,χ i≤r)
  (hη:DiscMark18.IsMark ρ fam I₀ χ n)
  (hf₀:Funding H.totalDegree (Raw.index H) a w l m e r t (altitude (131071+D.natDegree) H)
   D.natDegree n o.cap (∑i,μ i) (∑i,χ i) fee):False:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 (toE H))≠0:=fun h₀=>
  partial_out h.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h₀))
 have hb:(toE H).totalDegree<2130706433:=
  h.degree.le.trans_lt (h.small.trans_lt (by decide))
 have h₁:(toE H).totalDegree≤a:=(base_degree _).le.trans hf₀.bounds.1
 have h₂:idx (toE H)≤w:=(base_index _).le.trans hf₀.bounds.2.1
 have h₄ (t:ℕ):=(view_increment hφ h.prime.ne_zero h₁ h₂ t).2
 simp_rw [base_degree,base_index] at h₄
 have hsav:=Tiers.bound18 hp ((width_bound (toE H)).trans h.index.le) hQ
  (Plane.partial_width h.derivative) h₄
 have hv:=archive_surplus hA τ.positive (S.stable (l:=l)) hμ IRSProfile.card_index hχ hf₀
 have hr (i:ℕ):=roof_increment hφ (base_ne hA.prime.ne_zero) h₁ h₂ l i
 simp_rw [base_degree,base_index] at hr
 obtain⟨v,hv',y,hy,hy',hny⟩:=sieve (project_faithful hφ hA) archive_le (roof_start φ l a w)
  (roof_mono φ l a w) (fun _=>roof_finite) (fun i _=>hr i)
  (fun P hP=>project_cap φ (physically_le (archive_le hP))) hsav hv
 obtain⟨he',ha,_,_,_,hs',hl,_⟩:=Tiers.base18 hp
 obtain⟨i,hw,_,hnode⟩:=Tiers.node18 hp
  ((width_bound (toE H)).trans h.index.le) hQ (Plane.partial_width h.derivative) hv'
 have hg:Gauge.Guarded E δ₀ y i:=by
  rcases hguard with hm|⟨h₂,hg⟩
  · exact Plane.guarded hφ hf hsep hd hb (by rwa[base_degree]) hm hw hny hy'
  rw[h₂] at hw
  exact hg ((hf₀.bounds.2.2.2.2).trans hl.le) hw hny hy'
 refine Direct18.reject (ρ:=ρ) h g hrun ok hφ hf he ht₀ ht hR hd hcost
  ((roof_mono φ l a w (Nat.succ_le_succ hv')) hy') hny hg he' hl hnode τ.tight ?_
 intro z hz i' j' h1 h2
 have heq:(toE H).degreeOf 3=H.degreeOf 3:=by
  rw[degreeOf,degreeOf,degrees_map_of_injective _ (IsFractionRing.injective ..)]
 rw[heq] at hdeg
 exact stair τ hdeg hμ hη hφ hf₀.allowed rfl le_rfl hy hz (hs hz) (he _ hz) h1 h2
def PlainBurn(b u L h n s U r p:ℕ)(row:Lane18):Prop:=
 ∃(a w l m e t:ℕ) (o:Tiers) (fee:Bill),
  o.test18 row b u a w l e p 0=true ∧
  Funding b u a w l m e r t L h n o.cap s U fee
def Plain(d b u N L h n s U r:ℕ):Prop:=
 ∃(p:ℕ) (row:Lane18),Lane18.Allowed b u row ∧
  Grant18 b u N p 0∧Grant18 b u N (p+1) 0 ∧
  PlainBurn b u L h n s U r p row ∧
  row.q=(if d=0 then 6 else u)∧row.mult=(if d=0 then 1 else 2) ∧
  row.hazard=(if d=2 then 2 else 1) ∧
  (if d=2 then 2*(b-1) else b-1)≤row.s∧(if d=2 then 2*(u-3)+1 else u-3+1)≤row.t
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
open Plane
open Deck
variable {δ₀:Derivation ℤ Φ Φ}
variable {χ:I→ℕ} {N:ℕ}
local notation "active" => clearSet (toE H) jets (hits fam jets H)
theorem plain_solo
  (τ:JetTrace18 ρ fam D S)
  (hh:Raw.Rich fam jets R H N) (g:MidConcrete k fam jets)
  (hφ:principal φ (toE H)) (hf:Fractions φ.toRingHom)
  (hd:Follows φ (toE H) g.d δ₀)
  (hdeg:(toE H).degreeOf 3≤(if d=2 then 5 else 1))
  (hw:width (toE H)≤(if d=0 then 6 else Raw.index H))
  (hguard:Multiplicity φ δ₀ (if d=0 then 1 else 2)∨(d≠0∧Plane.Flux18.Safe φ δ₀ (width (toE H))))
  (hμ:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hχ:∀i,χ i≤r) (hmark:Mark ρ fam χ n)
  (hplans:Plain d H.totalDegree (Raw.index H) N (altitude (131071+D.natDegree) H)
   D.natDegree n (∑i,μ i) (∑i,χ i) r)
  (hj:j≤1100000000)
  (hh₁:altitude (131071+D.natDegree) H≤j):False:=by
 obtain⟨p,row,hok,hc,hc',⟨a,w,l,m,e,t,o,fee,hcheck,hfund⟩,hq,hm,hz,hs',ht'⟩:=hplans
 have hv:=hc'.regular hh.full g.toMidSetup hh.large
 have hs:active⊆hits fam jets H:=filter_subset ..
 obtain⟨T,hT,hcard,hmark'⟩:=hmark _ (hs.trans hh.full.inside) _ hv
 have hv':0+1000000*(p+4)<T.card:=
  (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (show p+4<p+1+4 by omega) (by decide:0<1000000)) 0).trans_le hcard
 have ht:=hc.large.trans_lt hv'
 have h':=hh.full.restrict (hT.trans hs) (card_pos.mp (lt_trans (by decide) ht))
 have hR:ShortEq k (toE H):=
  (polyBox_map (E:=E) (altitude_iff.mp hh₁)).short hj ((base_degree H).le.trans hh.full.small)
 have he:∀z∈T,eval (jets z) (pderiv 3 (toE H))≠0:=
  fun _ hz=>(mem_filter.mp (hT hz)).2
 have hweight:WeightCap Fin.val (Raw.index H) (toE H):=Finset.sup_le_iff.mp h'.index.le
 have hl:Law (toE H) 3 H.totalDegree (Raw.index H):=
  ⟨h'.degree.le,hweight,fun i _=>by omega⟩
 have hrun:Runs18 (toE H) g.d jets T row.s row.t:=by
  by_cases hd₂:d=2
  · simp only[hd₂,ite_true] at hs' ht'
    exact Runs18.ordinary (g.jets_at h'.inside) h'.vanishes he hl
     (hok.positive.trans hok.spacing) hs' ht'
  simp only[hd₂,ite_false] at hs' ht' hdeg
  have h₃:pderiv 3 (pderiv 3 (toE H))=0:=
   pderiv_eq_zero_of_degreeOf_eq_zero (by have:=degreeOf_pderiv_le_sub_one 3 (toE H);omega)
  exact Runs18.linear (g.jets_at h'.inside) h'.vanishes he hl
   (hok.positive.trans hok.spacing) hs' ht' h₃
 rw[zero_add] at hv'
 refine plain_forbid τ hh.toAtom h' g hR hφ hf (hT.trans hs) he ((by decide:1<10000000000000000).trans ht)
  (hc.smooth.trans_lt (by rwa[zero_add])) hd hrun ?_ ?_ (by rwa[hq]) hok (by exact_mod_cast hv')
  hcheck hμ hχ hmark' hfund
 · by_cases hd₂:d=2
   · exact .inr ⟨by simpa only[hd₂,ite_true] using hz,by simpa only[hd₂,ite_true] using hdeg⟩
   exact .inl ⟨by simpa only[hd₂,ite_false] using hz,by simpa only[hd₂,ite_false] using hdeg⟩
 rw[hm]
 exact hguard.imp_right fun ⟨h,g⟩=>⟨if_neg h,g⟩
def Plans (b u N L h n s U r:ℕ):Prop:=
 Plain 0 b u N L h n s U r ∧
 (6<u→ Plain 1 b u N L h n s U r) ∧
 Plain 2 b u N L h n s U r ∧
 Plan b u N L h n s U r
theorem plans_forbid
  (τ:JetTrace18 ρ fam D S)
  (hh:Raw.Rich fam jets R H N) (g:MidConcrete k fam jets)
  (hφ:principal φ (toE H)) (hf:Fractions φ.toRingHom)
  (hd:Follows φ (toE H) g.d δ₀)
  (hbl:8≤H.totalDegree) (hbh:H.totalDegree≤39) (hu:0<Raw.index H) (hu':Raw.index H≤8)
  (hμ:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hχ:∀i,χ i≤r) (hmark:Mark ρ fam χ n)
  (hplans:Plans H.totalDegree (Raw.index H) N (altitude (131071+D.natDegree) H)
   D.natDegree n (∑i,μ i) (∑i,χ i) r)
  (hj:j≤1100000000)
  (hh₁:altitude (131071+D.natDegree) H≤j):False:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hw:width (toE H)≤Raw.index H:=(width_bound _).trans hh.full.index.le
 have hdg:(toE H).degreeOf 3≤2:=by
  refine degreeOf_le_iff.mpr fun x hx=> ?_
  have hw:WeightCap Fin.val (Raw.index H) (toE H):=Finset.sup_le_iff.mp hh.full.index.le
  have ho:Contact.ord x≤Raw.index H:=hw x hx
  rw[Contact.ord_eq] at ho
  omega
 obtain⟨p₀,p₁,p₂,p₃⟩:=hplans
 by_cases he:(toE H).degreeOf 3≤1
 · by_cases hw₀:width (toE H)≤6
   · exact plain_solo (d:=0) τ hh g hφ hf hd he hw₀ (.inl (Plane.single φ δ₀)) hμ hχ hmark p₀ hj hh₁
   have hsep:φ (pderiv 3 (toE H))≠0:=fun h=>
    partial_out hh.full.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h))
   have hm:=(degree_multiplicity hφ hsep hd).resolve_right (by omega)
   exact plain_solo (d:=1) τ hh g hφ hf hd he hw (.inl hm) hμ hχ hmark (p₁ (by omega)) hj hh₁
 have h₂:(toE H).degreeOf 3=2:=by omega
 obtain⟨hG,hno⟩:=Aster71.Swell.Flux18.screening hh.full h₂
 rcases Padded18.run_or_guard hh.full g hφ hf hd h₂ hbh with hrun|hs
 · exact solo_visible τ hh g hφ hf hd h₂ hbl hbh hu hG hno hrun hμ hχ hmark p₃ hj hh₁
 exact plain_solo (d:=2) τ hh g hφ hf hd (hdg.trans (by decide)) hw (.inr ⟨by decide,hs⟩)
  hμ hχ hmark p₂ hj hh₁
end MarkMove18
end Aster71.Swell
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 3500000
set_option maxRecDepth 33000
namespace Aster71.Swell.MarkMove18
open Biv Banner Contact
variable{a b d e h i j k l m n p q r s u v w x y N U L:ℕ}{z:Rule}{row:Lane18}
def Range(b i j m n:ℕ)(z:Rule)(P:ℕ→ℕ→ℕ→ℕ→ℕ→ Prop):Prop:=
 ∀L h x s U:ℕ,953≤h→h≤1074→i≤L→L≤j→m≤x→x≤n→(131071+h)*b≤L→
  z.Holds b L h x s U→P L h x s U
def Scope(d b u N r i j m n:ℕ)(z:Rule):Prop:=
 Range b i j m n z (fun L h x s U=>
  if d=3 then Plan b u N L h x s U r else Plain d b u N L h x s U r)
def FullScope(b u N r i j m n:ℕ)(z:Rule):Prop:=
 Range b i j m n z (fun L h x s U=>Plans b u N L h x s U r)
structure Bundle where
 v:DeckRow
 o:Tiers
def Bundle.check(d b u r i j m n p:ℕ)(row:Lane18)(z:Rule)(pack:Bundle):Bool:=
 (if d=3 then BMSmall18.test pack.o row b u pack.v.a pack.v.w pack.v.l pack.v.e p
  else pack.o.test18 row b u pack.v.a pack.v.w pack.v.l pack.v.e p 0) &&
 pack.v.check b u i j m n r pack.o.cap z
structure Info(d b u N m₀ p:ℕ) (row:Lane18):Prop where
 ok:Lane18.Allowed b u row
 grant:Grant18 b u m₀ p 0
 grant':Grant18 b u m₀ (p+1) 0
 fields:if d=3 then
   720*m₀+Angular18.screenRate b u≤720*N ∧
   row.hazard=2∧row.q=u∧row.s=2*max b 8-4∧row.t=2*max u 7-10
  else m₀=N∧row.q=(if d=0 then 6 else u)∧row.mult=(if d=0 then 1 else 2) ∧
   row.hazard=(if d=2 then 2 else 1) ∧
   (if d=2 then 2*(b-1) else b-1)≤row.s∧(if d=2 then 2*(u-3)+1 else u-3+1)≤row.t
theorem Info.paid{m₀:ℕ}(h:Info d b u N m₀ p row)(pack:Bundle)
  (ht:pack.check d b u r i j m n p row z=true):Scope d b u N r i j m n z:=by
 intro L h₀ x s U hf hh hl hr hm hn hd hg
 obtain⟨ok,h₁,h₂,he⟩:=h
 rw[Bundle.check,Bool.and_eq_true] at ht
 have hv:=DeckRow.funded ht.2 hf hh hl hr hm hn hd hg
 by_cases hq:d=3
 · simp only[hq,ite_true] at he ht ⊢
   exact⟨m₀,p,row,he.1,ok,h₁,h₂,⟨_,_,_,_,_,_,_,_,ht.1,hv⟩,he.2⟩
 simp only[hq,ite_false] at he ht ⊢
 obtain⟨rfl,he⟩:=he
 exact⟨p,row,ok,h₁,h₂,⟨_,_,_,_,_,_,_,_,ht.1,hv⟩,he⟩
theorem Scope.joinL(h₁:Scope d b u N r i k m n z)(h₂:Scope d b u N r (k+1) j m n z):
  Scope d b u N r i j m n z:=by
 intro L h x s U hf hh hl hr hm hn hd hg
 by_cases h₀:L≤k
 · exact h₁ L h x s U hf hh hl h₀ hm hn hd hg
 exact h₂ L h x s U hf hh (by omega) hr hm hn hd hg
theorem Scope.joinN(h₁:Scope d b u N r i j m k z)(h₂:Scope d b u N r i j (k+1) n z):
  Scope d b u N r i j m n z:=by
 intro L h x s U hf hh hl hr hm hn hd hg
 by_cases h₀:x≤k
 · exact h₁ L h x s U hf hh hl hr hm h₀ hd hg
 exact h₂ L h x s U hf hh hl hr (by omega) hn hd hg
theorem full_scope(h₀:Scope 0 b u N r i j m n z)(h₁:6<u→ Scope 1 b u N r i j m n z)
  (h₂:Scope 2 b u N r i j m n z)(h₃:Scope 3 b u N r i j m n z):
  FullScope b u N r i j m n z:=by
 intro L h x s U hf hh hl hr hm hn hd hg
 exact⟨h₀ L h x s U hf hh hl hr hm hn hd hg,fun h'=>h₁ h' L h x s U hf hh hl hr hm hn hd hg,
  h₂ L h x s U hf hh hl hr hm hn hd hg,h₃ L h x s U hf hh hl hr hm hn hd hg⟩
end Aster71.Swell.MarkMove18
end
