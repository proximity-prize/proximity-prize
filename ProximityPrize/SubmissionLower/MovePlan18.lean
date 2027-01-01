import ProximityPrize.SubmissionLower.MoveBill18
import ProximityPrize.SubmissionLower.Trace18
import ProximityPrize.SubmissionLower.EightJoin18
import ProximityPrize.SubmissionLower.LineResult18
import ProximityPrize.SubmissionLower.PaddedBridge18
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
namespace MarkMove18
variable{χ:I→ℕ}{T:Finset K}(τ:JetTrace18 ρ fam D S)
include τ
theorem hit_mark(hc:DiscMark18.IsMark ρ fam T χ n)(hz₀:z∈T)
  (hz:z∈fam.labels)(hμ:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hv:eval (state ((fam.g z).map ρ)) H=0)
  (hr:eval (state ((fam.g z).map ρ)) (pderiv 3 H)≠0):
  ∃J:Finset I,∃δ:ℕ,J.card=178295∧(∑i∈J,χ i)≤n ∧
   Sprig.Hit (grid ρ) (word ρ fam) J μ H ((fam.g z).map ρ) (locator (grid ρ) J*D)
    (131071+D.natDegree) (178295-(131071+D.natDegree)) δ 47224:=by
 obtain⟨J,hJ,hits,hcap⟩:=hc z hz₀
 have hp:((fam.g z).map ρ).natDegree≤131071+D.natDegree:=(Polynomial.natDegree_map_le ..).trans (τ.fits z hz)
 have hs:=regular_sum (grid_inj ρ) hp hits hμ hr
 change (∑i∈J,μ i)+(131071+D.natDegree)≤altitude (131071+D.natDegree) H+J.card at hs
 have hn:=τ.tight
 have hh:(∑i∈J,μ i)≤altitude (131071+D.natDegree) H+(178295-(131071+D.natDegree)):=by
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
  (h₁:47224*j+D.natDegree*i≤r)(h₂:ε*j≤e):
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
   (178295-(131071+D.natDegree)))=m*J.card+D.natDegree*a:=by
  rw[hb,hc,←Nat.add_sub_assoc ha.1]
  unfold limitAt
  have:=ha.fee
  omega
 apply(show fleet E (project k φ) (layer V H l a w (131071+D.natDegree) b r) ≤
  Sprig.touch φ (jets z) (algebraMap E Φ (lifted E (ρ z))) i (j+1) from ?_) hy
 apply Submodule.span_le.mpr
 rintro _ ⟨T,hT,rfl⟩
 rcases hh with ⟨rfl,hu⟩ | ⟨rfl,hu⟩
 · exact ctx.nfL1 hne hzero hu τ.nonzero (dvd_mul_left ..)
    (fun i _=>τ.sites i) τ.clean (τ.residue z hl) (hV hT.1) hT.2 hm he h₁ h₂
 exact ctx.nes7 hne hzero hu τ.nonzero (dvd_mul_left ..)
  (fun i _=>τ.sites i) τ.clean (τ.residue z hl) (hV hT.1) hT.2 hm he h₁ h₂
end MarkMove18
end Aster71.Swell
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
  (fit:Contact.Fits fam 132145) (ρ:K →+* k):
  Mark ρ fam (DiscMark18.agree (grid ρ) (word ρ fam) P) (Disc18.height 132145 P):=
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
