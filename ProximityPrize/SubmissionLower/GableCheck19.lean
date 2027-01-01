import ProximityPrize.SubmissionLower.GableRank19
import ProximityPrize.SubmissionLower.SingleMiddle19
import ProximityPrize.SubmissionLower.RowBounds
set_option autoImplicit false
set_option Elab.async false
section
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
noncomputable section
namespace Aster71.Swell.GableLedger19
open Contact Banner
variable {b u g p i j:ℕ} {row:Lane18}
def test (dep:ℕ) (o:Tiers) (row:Lane18) (b u g y a w l e p:ℕ):Bool:=
 decide (0<e∧12*b*a<2130706433∧l<4000000) &&
 Ledger18.test o (Ridge19.nodeTest19 row b u a w l e p)
  (fun k=>(l-k)*Brunn18.na78 b u a w (k+1) dep)
  ((l+1)*YClip18.effective b u g y a w) l (Angular18.last 6 row.q u w)
end Aster71.Swell.GableLedger19
end
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Swell.Gable19
open MarkMove18
open Finset Module Biv Contact Census Plane Pool Deck Gauge MvPolynomial Koala73.Geometry Koala73.Loom
open Banner Raw Divisor18 GableLedger19
open scoped Classical
local notation "Coord" => Fin 4
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ} {P₀:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E} {δ₀:Derivation ℤ Φ Φ}
 {a b u w n i p l j m e c d:ℕ} {f h:Polynomial Φ} {V:Submodule E (Polynomial Φ)}
 {o:Tiers} {row:Lane18}
variable {q trim:ℕ}
variable {k:Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
 [CharP k 2130706433] [Infinite E] [CharP Φ 2130706433]
 {R H:Form k} {D:Polynomial k} {ι:Type} [Fintype ι] {pin msg:ι→k} {μ:ι→ℕ}
 {π:Labels k →ₗ[k] Labels k} {δ:ℕ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
variable {χ:ι→ℕ} {r t:ℕ} {fee:Price}
variable {dep yc:ℕ} {cost:ℕ→ℕ}
theorem ridge_interpolate {x:Fin 4→E} (hh:Raw.Atom R H) (hD:0<D.natDegree)
  (S:Axis k) (hlarge:w≤a) (hsmall:w-Raw.index H≤a-H.totalDegree)
  (hf:∀i,Precision (pin i) (msg i) H (μ i)) (hc:Fintype.card ι=262144)
  (hχ:∀i,χ i≤r) (hφ:principal φ (toE H)) (hr:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 (toE H))≠0) (hd:Follows φ (toE H) d₀ δ₀)
  (hv:(toE H).totalDegree<2130706433)
  (hg:0<(toE H).degreeOf 3) (hdeep:Brunn18.naq5 φ δ₀ dep) (hx:eval x (toE H)=0) (hse:eval x (pderiv 3 (toE H))≠0)
  (hb':H.totalDegree≤42) (hu:0<Raw.index H)
  (hQ:width (toE H)≤row.q) (hcheck:test dep o row H.totalDegree (Raw.index H) (YClip18.excess H) yc a w l e p=true)
  (hM:Funds H.totalDegree (Raw.index H) (YClip18.excess H) yc a w l m e r t (altitude (131071+D.natDegree) H)
   D.natDegree n o.cap (∑i,cost (μ i)) (∑i,χ i) cost fee):
  ∃i y,Ridge19.nodeTest19 row H.totalDegree (Raw.index H) a w l e p i y=true ∧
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
 have htest:Ridge19.nodeTest19 row H.totalDegree (Raw.index H) a w l e p
   (Angular18.last 6 row.q (Raw.index H) w) o.z=true:=by
  have htest:=hcheck
  simp only[Ledger18.test,Bool.and_eq_true] at htest
  exact htest.1.1
 have hpos:0<Angular18.last 6 row.q (Raw.index H) w:=by
  simp only[Ridge19.nodeTest19,Bool.and_eq_true,decide_eq_true_eq] at htest
  exact htest.1.1
 refine selected hM.bounds.2.2.2.2.2.1 (P:=fun i h=>Guarded E δ₀ h i)
  ?_ hcheck ?_ ?_ h₁
 · intro V hV
   exact YClip18.initial_limit hφ hh.prime.ne_zero hM.bounds.1 hM.bounds.2.1 hM.bounds.2.2.2.2.2.2 hM.root hM.rest hV
 · intro i y hnode S hs hbad
   have hi:0< i:=by
    simp only[Ridge19.nodeTest19,Bool.and_eq_true,decide_eq_true_eq] at hnode
    exact hnode.1.1
   have hh':=Brunn18.nbh8 hφ hr hn hd hg hdeep hx hse
    (by rwa[base_degree]) (by rwa[base_index])
    hlarge h₂ h₃ hi hl hsm hs hbad
   rwa[base_degree,base_index] at hh'
 intro h h₀ hz
 by_contra hbad
 rw[mul_assoc] at hsm
 have hv₀:=Divisor18.witness hφ hr hn hd hv (by omega) (single φ δ₀) hz h₀ hbad
 exact Angular18.endpoint (d:=6) (u:=Raw.index H) hφ hr hn hQ h₀ hz
  (by simpa only[Angular18.many,lt_self_iff_false,false_and,ite_false] using hv₀)
end Aster71.Swell.Gable19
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
namespace Gable19
open MarkMove18
open GableLedger19
open Deck
variable {δ₀:Derivation ℤ Φ Φ}
variable {dep yc:ℕ} {cost:ℕ→ℕ}
theorem ridge_forbid {χ:I→ℕ} {fee:Price}
  (τ:JetTrace18 ρ fam D S)
  (hA:Atom R H) (h:Full fam jets (toE H) H.totalDegree (Raw.index H) I₀)
  (g:MidConcrete k fam jets) (hR:ShortEq k (toE H))
  (hφ:principal φ (toE H)) (hf:Fractions φ.toRingHom)
  (hs:I₀⊆hits fam jets H)
  (he:∀z∈I₀,eval (jets z) (pderiv 3 (toE H))≠0)
  (ht₀:1<I₀.card)
  (ht:2379734000000*(2*(Raw.index H-3)+1)^2*H.totalDegree<I₀.card)
  (hd:Follows φ (toE H) g.d δ₀)
  (hrun:Runs18 (toE H) g.d jets I₀ row.s row.t)
  (hdg:3≤(toE H).degreeOf 3) (hub:(toE H).degreeOf 3≤5)
  (hdeep:Brunn18.naq5 φ δ₀ dep) (hhz:row.hazard=2)
  (hbh:H.totalDegree≤42) (hu:0<Raw.index H)
  (hQ:width (toE H)≤row.q)
  (ok:Lane18.Allowed H.totalDegree (Raw.index H) row)
  (hcost:1000000*((p:ℚ)+4)<I₀.card)
  (hp:test dep o row H.totalDegree (Raw.index H) (YClip18.excess H) yc a w l e p=true)
  (hμ:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i)) (hχ:∀i,χ i≤r)
  (hη:DiscMark18.IsMark ρ fam I₀ χ n)
  (hf₀:Funds H.totalDegree (Raw.index H) (YClip18.excess H) yc a w l m e r t (altitude (131071+D.natDegree) H)
   D.natDegree n o.cap (∑i,cost (μ i)) (∑i,χ i) cost fee):False:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 obtain⟨_,_,hlarge,hsmall,_⟩:=hf₀.bounds
 have hsep:φ (pderiv 3 (toE H))≠0:=fun h₀=>
  partial_out h.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h₀))
 have hb:(toE H).totalDegree<2130706433:=
  h.degree.le.trans_lt (h.small.trans_lt (by decide))
 obtain⟨z,hz⟩:=h.nonempty
 obtain⟨j,y,hnode,P,hP,hr,hne,hg⟩:=ridge_interpolate hA τ.positive S hlarge hsmall
  hμ IRSProfile.card_index hχ hφ hf hsep hd hb (by omega) hdeep (h.vanishes _ hz) (he _ hz) hbh hu hQ hp hf₀
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at hp
 refine Direct18.nbb7 (ρ:=ρ) h g hrun ok hφ hf he ht₀ ht hR hd hcost hr hne hg hp.1.1 hp.1.2.2 hnode τ.tight ?_
 intro z hz
 have heq:(toE H).degreeOf 3=H.degreeOf 3:=by
  rw[degreeOf,degreeOf,degrees_map_of_injective _ (IsFractionRing.injective ..)]
 rw[heq] at hdg hub
 exact stair_slide19 τ (.inr ⟨hhz,by omega⟩) hμ hη hφ hf₀.allowed rfl le_rfl hP hz (hs hz) (he _ hz)
end Gable19
end Aster71.Swell
end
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
namespace Gable19
open MarkMove18
open GableLedger19
open Deck
variable {δ₀:Derivation ℤ Φ Φ}
variable {dep yc:ℕ} {cost:ℕ→ℕ}
def RidgeBurn (dep b u gc L h n s U r p:ℕ) (cost:ℕ→ℕ) (row:Lane18):Prop:=
 ∃(a w l m e t y₀:ℕ) (o:Tiers) (fee:Price),
  GableLedger19.test dep o row b u gc y₀ a w l e p=true ∧
  Funds b u gc y₀ a w l m e r t L h n o.cap s U cost fee
def RidgePlan (dep b u gc N L h n s U r:ℕ) (cost:ℕ→ℕ):Prop:=
 ∃(p:ℕ) (row:Lane18),Lane18.Allowed b u row ∧
  Grant18 b u N p 0∧Grant18 b u N (p+1) 0 ∧
  RidgeBurn dep b u gc L h n s U r p cost row ∧
  row.q=u∧row.hazard=2∧2*(b-1)≤row.s∧2*(u-3)+1≤row.t
variable {mult top:ℕ}
variable {χ:I→ℕ} {N:ℕ}
local notation "active" => clearSet (toE H) jets (hits fam jets H)
theorem ridge_solo
  (τ:JetTrace18 ρ fam D S)
  (hh:Raw.Rich fam jets R H N) (g:MidConcrete k fam jets)
  (hφ:principal φ (toE H)) (hf:Fractions φ.toRingHom)
  (hd:Follows φ (toE H) g.d δ₀)
  (hdg:3≤(toE H).degreeOf 3) (hub:(toE H).degreeOf 3≤5)
  (hdeep:Brunn18.naq5 φ δ₀ dep) (hbh:H.totalDegree≤42) (hu:0<Raw.index H)
  (hμ:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hχ:∀i,χ i≤r) (hmark:Mark ρ fam χ n)
  (hplans:RidgePlan dep H.totalDegree (Raw.index H) (YClip18.excess H) N (altitude (131071+D.natDegree) H)
   D.natDegree n (∑i,cost (μ i)) (∑i,χ i) r cost)
  (hj:j≤1100000000)
  (hh₁:altitude (131071+D.natDegree) H≤j):False:=by
 obtain⟨p,row,hok,hc,hc',⟨a,w,l,m,e,t,y₀,o,fee,hcheck,hfund⟩,hq,hz,hs',ht'⟩:=hplans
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
  exact Runs18.ordinary (g.jets_at h'.inside) h'.vanishes he hl
   (hok.positive.trans hok.spacing) hs' ht'
 rw[zero_add] at hv'
 have hQ:width (toE H)≤row.q:=hq.symm ▸ (width_bound _).trans hh.full.index.le
 exact ridge_forbid τ hh.toAtom h' g hR hφ hf (hT.trans hs) he ((by decide:1<10000000000000000).trans ht)
  (hc.smooth.trans_lt (by rwa[zero_add])) hd hrun hdg hub hdeep hz hbh hu hQ hok (by exact_mod_cast hv')
  hcheck hμ hχ hmark' hfund
end Gable19
end Aster71.Swell
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Gable19
open Biv Banner Contact Bevel
open MarkMove18 (Rule)

structure PriceRow where
  a : ℕ
  w : ℕ
  l : ℕ
  m : ℕ
  e : ℕ
  t : ℕ
  cut : ℕ
  g : ℕ
  bill : Price

def PriceRow.depth (L h n : ℕ) (v : PriceRow) :=
  limitAt (131071+h) (L+v.t*n) v.m v.e

def PriceRow.Valid (L h n : ℕ) (v : PriceRow) :=
  Biv.allowed (131071+h) (L+v.t*n) v.m v.e

def PriceRow.Corner (b u L h n c : ℕ) (z : Rule) (v : PriceRow) : Prop :=
  z.den*debitC v.l v.a v.w v.w v.w (v.a+v.w-v.cut) u u (b+v.g) b u (v.depth L h n) h v.bill.base c +
    (v.l+1)*v.bill.slope*(z.cash+z.slope*(L+1107*b)) +
    (v.l+1)*v.bill.gain*(z.rise*132178) <
  z.den*creditC v.l v.a v.w v.w v.w (v.a+v.w-v.cut) u u (b+v.g) b u (v.depth L h n) L h +
    (v.l+1)*v.bill.slope*(z.fix+z.slope*(h*b)) +
    (v.l+1)*v.bill.gain*(z.base+z.rise*n)

def PriceRow.checkCorner (b u L h n c : ℕ) (z : Rule) (v : PriceRow) : Bool :=
  let g := v.depth L h n
  let a := v.a
  let w := v.w
  let l := v.l
  decide (z.den*((l+1)*(g*valueCount (a-b) (w-u) (w-u) (w-u) (a+w-v.cut-(b+v.g))+131071*valueDegree a w w w (a+w-v.cut)+
      h*valueDepth a w w w (a+w-v.cut)+262144*v.bill.base+c)+h*valuePoles a w w w (a+w-v.cut)) +
    (l+1)*v.bill.slope*(z.cash+z.slope*(L+1107*b)) +
    (l+1)*v.bill.gain*(z.rise*132178) <
    z.den*((l+1)*(g*valueCount a w w w (a+w-v.cut)+L*valueCount (a-b) (w-u) (w-u) (w-u) (a+w-v.cut-(b+v.g))+131071*valueDegree (a-b) (w-u) (w-u) (w-u) (a+w-v.cut-(b+v.g))+
      h*valueDepth (a-b) (w-u) (w-u) (w-u) (a+w-v.cut-(b+v.g)))+h*valuePoles (a-b) (w-u) (w-u) (w-u) (a+w-v.cut-(b+v.g))) +
    (l+1)*v.bill.slope*(z.fix+z.slope*(h*b)) +
    (l+1)*v.bill.gain*(z.base+z.rise*n))

variable {a b c d e i j k l n m p q u r t w s L h U L₀ L₁ h₀ h₁ n₀ n₁ : ℕ}
  {v : PriceRow} {z : Rule}

theorem PriceRow.check_sound (h₀ : Bevel.ready v.a v.w v.w v.w (v.a+v.w-v.cut)=true)
    (h₀' : Bevel.ready (v.a-b) (v.w-u) (v.w-u) (v.w-u) (v.a+v.w-v.cut-(b+v.g))=true)
    (hc : v.checkCorner b u L h n c z=true) : v.Corner b u L h n c z := by
  unfold Corner
  obtain ⟨ha,h₁⟩ := Bevel.ready_sound h₀
  obtain ⟨ht,h₂⟩ := Bevel.ready_sound h₀'
  dsimp only [debitC,creditC]
  rw [←valueCount_eq h₁ ha,←valueCount_eq h₂ ht,←valueDegree_eq h₁ ha,
    ←valueDegree_eq h₂ ht,←valueDepth_eq h₁ ha,←valueDepth_eq h₂ ht,
    ←valuePoles_eq h₁ ha,←valuePoles_eq h₂ ht]
  exact of_decide_eq_true hc

private theorem enter {d P Q f g u w S U A B : ℕ} (hd : 0<d)
    (hs : d*S+f ≤ g) (hu : u ≤ d*U+w) (h : d*P+A*g+B*w < d*Q+A*f+B*u) :
    P+A*S < Q+B*U := by
  have h₀ := Nat.mul_le_mul_left A hs
  have h₁ := Nat.mul_le_mul_left B hu
  rw [←Nat.mul_lt_mul_left hd]
  ring_nf at h₀ h₁ h ⊢
  omega

theorem PriceRow.pay (hc : v.Corner b u L h n c z) (hd : 0<z.den)
    (hg : z.Holds b L h n s U) : v.bill.pays b u v.g v.cut v.a v.w v.l v.m v.e v.t L h n c s U := by
  have h₀ := enter hd hg.1 hg.2 hc
  rw [mul_assoc _ v.bill.slope, mul_assoc _ v.bill.gain] at h₀
  exact h₀

theorem PriceRow.line (hp : 0<p+q)
    (hL : OnLine p q L₀ L L₁) (hh : OnLine p q h₀ h h₁) (hn : OnLine p q n₀ n n₁)
    (hv₀ : v.Valid L₀ h₀ n₀) (hv : v.Valid L h n) (hv₁ : v.Valid L₁ h₁ n₁)
    (h₀' : v.Corner b u L₀ h₀ n₀ c z) (h₁' : v.Corner b u L₁ h₁ n₁ c z) :
    v.Corner b u L h n c z := by
  have ht := (hL.add (hn.scale v.t)).limits ((OnLine.fixed p q 131071).add hh) hv₀ hv hv₁
  have hr := ((((((ht.right (Bevel.count (v.a-b) (v.w-u) (v.w-u) (v.w-u) (v.a+v.w-v.cut-(b+v.g)))).add
    (OnLine.fixed p q (131071*Bevel.degree v.a v.w v.w v.w (v.a+v.w-v.cut)))).add (hh.right (Bevel.depth v.a v.w v.w v.w (v.a+v.w-v.cut)))).add
    (OnLine.fixed p q (262144*v.bill.base))).add (OnLine.fixed p q c)).scale (v.l+1)).add
    (hh.right (Bevel.poles v.a v.w v.w v.w (v.a+v.w-v.cut)))
  have hs := (((((ht.right (Bevel.count v.a v.w v.w v.w (v.a+v.w-v.cut))).add (hL.right (Bevel.count (v.a-b) (v.w-u) (v.w-u) (v.w-u) (v.a+v.w-v.cut-(b+v.g))))).add
    (OnLine.fixed p q (131071*Bevel.degree (v.a-b) (v.w-u) (v.w-u) (v.w-u) (v.a+v.w-v.cut-(b+v.g))))).add
    (hh.right (Bevel.depth (v.a-b) (v.w-u) (v.w-u) (v.w-u) (v.a+v.w-v.cut-(b+v.g))))).scale (v.l+1)).add (hh.right (Bevel.poles (v.a-b) (v.w-u) (v.w-u) (v.w-u) (v.a+v.w-v.cut-(b+v.g))))
  have ha := ((hr.scale z.den).add (((OnLine.fixed p q z.cash).add
    ((hL.add (OnLine.fixed p q (1107*b))).scale z.slope)).scale ((v.l+1)*v.bill.slope))).add
    (OnLine.fixed p q ((v.l+1)*v.bill.gain*(z.rise*132178)))
  have hb := ((hs.scale z.den).add (((OnLine.fixed p q z.fix).add
    ((hh.right b).scale z.slope)).scale ((v.l+1)*v.bill.slope))).add
    (((OnLine.fixed p q z.base).add (hn.scale z.rise)).scale ((v.l+1)*v.bill.gain))
  exact ha.below.strict hb hp h₀' h₁'

open Biv.TicketCost18
private def gateQuick19 (a w m : ℕ) :=
  let n := max m (a+2*w)
  decide (w≤a ∧ fastCost4 a w n ≤ n*massFast a w-degFast a w)

private theorem stepQuick19 : Flat.speedOrder=Flat.testOrder := by
  funext b u a w y l t j δ
  simp only [Flat.speedOrder,Flat.testOrder,Flat.speedStep,Flat.step,Flat.speedBulk,Flat.bulkTest,
    fastCost4_eq,Flat.lineF_eq]

def Price.rateQuick19 (b u g y a w l m e r t : ℕ) (F : ℕ → ℕ) (x : Price) : Bool :=
  decide (b≤a ∧ u≤w ∧ w≤a ∧ w-u≤a-b ∧ a≤l ∧ 0<y ∧ b+g≤a+w-y) &&
  gateQuick19 (a-b) (w-u) m &&
  Tests.check (fun i => Tests.check (fun j =>
    let f := x.base + x.slope * F j
    decide (x.gain*i ≤ f) &&
      Flat.speedOrder b u a w y (b+g) (m-e*(j+t*i)) j (f-x.gain*i))
    (b+u+1)) (r+1)

theorem rateQuick19_eq : Price.rateQuick19=Price.check := by
  funext b u g y a w l m e r t F x
  simp only [Price.rateQuick19,Price.check,stepQuick19,gateQuick19,Flat.hotTest,fastCost4_eq]

def PriceRow.check (b u L₀ L₁ n₀ n₁ r c : ℕ) (F : ℕ → ℕ) (z : Rule) (v : PriceRow) : Bool :=
  (v.bill.rateQuick19 b u v.g v.cut v.a v.w v.l v.m v.e r v.t F &&
    Bevel.ready v.a v.w v.w v.w (v.a+v.w-v.cut) &&
    Bevel.ready (v.a-b) (v.w-u) (v.w-u) (v.w-u) (v.a+v.w-v.cut-(b+v.g)) &&
    decide (v.cut+v.g≤v.w)) &&
  decide (0<z.den ∧ (L₀=131995*b ∨ 132178*b≤L₀) ∧ 132178*b≤L₁ ∧
    v.e*(L₁+v.t*n₁+178286-131995)+L₁+max (v.t*n₁) (131071*(v.a-b))≤v.m*178286) &&
  v.checkCorner b u L₀ 924 n₀ c z && v.checkCorner b u L₁ 924 n₀ c z &&
  v.checkCorner b u (max L₀ (132178*b)) 1107 n₀ c z && v.checkCorner b u L₁ 1107 n₀ c z &&
  v.checkCorner b u L₀ 924 n₁ c z && v.checkCorner b u L₁ 924 n₁ c z &&
  v.checkCorner b u (max L₀ (132178*b)) 1107 n₁ c z && v.checkCorner b u L₁ 1107 n₁ c z

private theorem low (hf : 924≤h) (hh : h≤1107) (hz : OnLine p q 924 h 1107)
    (hi : L₀=131995*b ∨ 132178*b≤L₀) :
    OnLine p q L₀ (max L₀ ((131071+h)*b)) (max L₀ (132178*b)) := by
  rcases hi with hi|hi
  · rw [hi,max_eq_right (Nat.mul_le_mul_right b (Nat.add_le_add_left hf 131071)),
      max_eq_right (Nat.mul_le_mul_right b (by decide : 131995≤132178))]
    exact ((OnLine.fixed p q 131071).add hz).right b
  have hx := (Nat.mul_le_mul_right b (show 131071+h≤132178 by omega)).trans hi
  rw [max_eq_left hx,max_eq_left hi]
  exact OnLine.fixed ..

theorem PriceRow.funded {F : ℕ → ℕ} (hx : v.check b u L₀ L₁ n₀ n₁ r c F z=true)
    (hf : 924≤h) (hh : h≤1107) (hl : L₀≤L) (hr : L≤L₁)
    (hm : n₀≤n) (hn : n≤n₁) (hd : (131071+h)*b≤L)
    (hg : z.Holds b L h n s U) :
    Funds b u v.g v.cut v.a v.w v.l v.m v.e r v.t L h n c s U F v.bill := by
  simp only [check,rateQuick19_eq,Bool.and_eq_true,decide_eq_true_eq] at hx
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ht,hz,hi,hj,hk⟩,ha⟩,hb⟩,hc⟩,he⟩,hg₀⟩,hg₁⟩,hg₂⟩,hg₃⟩ := hx
  obtain ⟨⟨⟨ht,hw⟩,hw'⟩,htrim⟩ := ht
  have safe {i k j : ℕ} (h₁ : i≤L₁) (h₂ : 924≤k) (h₃ : k≤1107) (h₄ : j≤n₁) :
      v.Valid i k j ∧ i+131071*(v.a-b)≤v.depth i k j := by
    have hv := Nat.mul_le_mul_left v.t h₄
    have hy := Nat.mul_le_mul_left v.e
      (show i+v.t*j+178286-(131071+k)≤L₁+v.t*n₁+178286-131995 by omega)
    unfold Valid Biv.allowed depth limitAt
    omega
  have hsafe := safe hr hf hh hn
  refine ⟨ht,hsafe.1,hsafe.2,pay ?_ hz hg,hw,htrim,hw'⟩
  have hc' := (max_le hl hd).trans hr
  have he' := max_le (hl.trans hr) hj
  have part {d : ℕ} (hm' : d≤n₁)
      (h₀ : v.checkCorner b u L₀ 924 d c z=true) (h₁ : v.checkCorner b u L₁ 924 d c z=true)
      (h₂ : v.checkCorner b u (max L₀ (132178*b)) 1107 d c z=true)
      (h₃ : v.checkCorner b u L₁ 1107 d c z=true) :
      v.Corner b u L h d c z := by
    obtain ⟨p,q,hp,hq⟩ := weights hf hh
    have hs : 924≤1107 := by decide
    have h₄ := line hp (low hf hh hq hi) hq (OnLine.fixed p q d)
      (safe (hl.trans hr) le_rfl hs hm').1 (safe hc' hf hh hm').1 (safe he' hs le_rfl hm').1
      (check_sound hw hw' h₀) (check_sound hw hw' h₂)
    have h₅ := line hp (OnLine.fixed p q L₁) hq (OnLine.fixed p q d)
      (safe le_rfl le_rfl hs hm').1 (safe le_rfl hf hh hm').1 (safe le_rfl hs le_rfl hm').1
      (check_sound hw hw' h₁) (check_sound hw hw' h₃)
    obtain ⟨p,q,hp,hq⟩ := weights (max_le hl hd) hr
    exact line hp hq (OnLine.fixed p q h) (OnLine.fixed p q d)
      (safe hc' hf hh hm').1 (safe hr hf hh hm').1 (safe le_rfl hf hh hm').1 h₄ h₅
  obtain ⟨p,q,hp,hq⟩ := weights hm hn
  exact line hp (OnLine.fixed p q L) (OnLine.fixed p q h) hq
    (safe hr hf hh (hm.trans hn)).1 hsafe.1 (safe hr hf hh le_rfl).1
    (part (hm.trans hn) ha hb hc he) (part le_rfl hg₀ hg₁ hg₂ hg₃)

end Aster71.Swell.Gable19
end
end
