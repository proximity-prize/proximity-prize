import ProximityPrize.SubmissionLower.LedgerDeck19
import ProximityPrize.SubmissionLower.ClaimBasis19
import ProximityPrize.SubmissionLower.SlideAngle19
import ProximityPrize.SubmissionLower.SiftJet18
import ProximityPrize.SubmissionLower.AngularTier18
import ProximityPrize.SubmissionLower.MovePlan18
import ProximityPrize.SubmissionLower.BrDeep19
set_option Elab.async false
set_option linter.all false
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 7500000
set_option maxRecDepth 34000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Disc18 High19 BoxTiny19 Koala73.Pivot7101
open Swell Swell.MarkMove18 Banner Plane Deck
open scoped Classical Pointwise
def naa5(b u q:ℕ):Prop:=
 ∀{k E:Type} [Field k] [IsAlgClosed k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
  {ρ:K →+* k}{fam:Family}{F H:Form k}{T:Finset K},
  Atom F H →
  Full fam (fieldJet E ρ fam) (MvPolynomial.map (algebraMap (Polynomial k) E) H)
   H.totalDegree (Raw.index H) T →
  MidConcrete k fam (fieldJet E ρ fam) →
  PolyBox k 1100000000 (MvPolynomial.map (algebraMap (Polynomial k) E) H) →
  Fits fam 132178 →
  (∃B V G a w,Chord fam.r fam.g fam.labels B V G a w ∧
   a+924≤B.natDegree∧B.natDegree+a≤1107) →
  H.totalDegree=b→Raw.index H=u→T.card≤1000000000000*q
variable{b u q j:ℕ}
theorem naa5.mono(hb:naa5 b u q)(h:q≤j):naa5 b u j:=by
 intro k E _ _ _ _ _ _ _ _ ρ fam F H T ha hf g hp fit hw he hu
 exact(hb ha hf g hp fit hw he hu).trans (Nat.mul_le_mul_left _ h)
theorem nae1.moving(hb:nae1 b u q):naa5 b u q:=by
 intro k E _ _ _ _ _ _ _ _ ρ fam F H T ha hf g hp fit _ he hu
 exact hb ha hf g hp fit he hu
namespace BoxMotion19
def Stock{k:Type} [Field k](ρ:K →+* k)(fam:Family)(d b u W L h s:ℕ):Prop:=
 ∃(r n:ℕ) (χ:I→ℕ),(∀i,χ i≤r)∧Mark ρ fam χ n ∧
  (if d=3 then Plan b u W L h n s (∑i,χ i) r
   else Plain d b u W L h n s (∑i,χ i) r)
def Low(d b u W i j:ℕ):Prop:=
 ∀(k E:Type) [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
  (ρ:K →+* k)(fam:Family)(F H:Form k)(h:ℕ)(μ:I→ℕ),
  Atom F H→Fits fam 132178→H.totalDegree=b→Raw.index H=u →
  (∀i,Precision (grid ρ i) (word ρ fam i) H (μ i)) →
  924≤h→h≤1107→i≤altitude (131071+h) H→altitude (131071+h) H≤j →
  Stock ρ fam d b u W (altitude (131071+h) H) h (∑i,μ i)
variable{d i W L:ℕ}
theorem Low.glue(hl:Low d b u W i L)(hr:Low d b u W (L+1) j):Low d b u W i j:=by
 intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hu hm hs ht hi hj
 by_cases he:altitude (131071+h) H≤L
 · exact hl k E ρ fam F H h μ ha fit hb hu hm hs ht hi he
 exact hr k E ρ fam F H h μ ha fit hb hu hm hs ht (by omega) hj
theorem naked(p:Scope d b u W 0 i j 0 0 ⟨1,0,0,262144*(b+u),0,0⟩):
  Low d b u W i j:=by
 intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hu hm hs ht hi hj
 have hsum: ∑r,μ r≤262144*(b+u):=by
  calc
   _≤ ∑_r:I,(b+u):=sum_le_sum fun r _=>
    (contact_bound ha (hm r).divides).trans (by omega)
   _=_:=by rw[sum_const,card_univ,IRSProfile.card_index,smul_eq_mul]
 refine⟨0,0,fun _=>0,fun _=>le_rfl,unmarked ρ fam,?_⟩
 apply p _ _ _ _ _ hs ht hi hj le_rfl le_rfl
 · rw[←hb]
   exact altitude_degree _ ha.prime.ne_zero
 simp[Rule.Holds,hsum]
structure Enough(b u W i j:ℕ):Prop where
 linear:Low 0 b u W i j
 double:6<u→ Low 1 b u W i j
 guard:6≤u→ Low 2 b u W i j
 fast:6≤u→ Low 3 b u W i j
structure High(b u W j:ℕ):Prop where
 bound:j≤1100000000
 tall:High19.Quote (118023^2) b u 335 145 (W+1)
 high:∃s,High19.schedule b u (W+1) (j+1) s=true
theorem conclude(hb:8≤b)(hb':b≤39)(hu:u≤7)
  (cost:High b u (1000000000000*q) j)
  (low:Enough b u (1000000000000*q) (131995*b) j):
  naa5 b u q:=by
 intro k E _ _ _ _ _ _ _ _ ρ fam F H T ha ht g hH fit chord he he'
 subst b u
 by_contra! hn
 obtain⟨_,_,_,_,_,ch,h₁,h₂⟩:=chord
 obtain⟨D,S,τ⟩:=na2a ρ ch h₁ h₂
 have hsub:T⊆hits fam (fieldJet E ρ fam) H:=
  fun z hz=>mem_filter.mpr ⟨ht.inside hz,ht.vanishes z hz⟩
 have hr:Raw.Rich fam (fieldJet E ρ fam) F H (1000000000000*q):=
  ⟨ha,⟨⟨ht.toTypeCap,filter_subset ..,ht.nonempty.mono hsub,
   fun _ hz=>(mem_filter.mp hz).2⟩,ht.active,ht.small⟩,hn.trans_le (card_le_card hsub)⟩
 obtain⟨s,hs⟩:=cost.high
 have hj:altitude (131071+D.natDegree) H≤j:=
  (altitude_mono (by have:=τ.tight;omega:131071+D.natDegree≤132178) H).trans
  (Nat.le_of_lt_succ (High19.upper ha ht g hH fit hn cost.tall hs))
 have hi:=(Nat.mul_le_mul_right H.totalDegree
  (show 131995≤131071+D.natDegree by have:=τ.floor;omega)).trans
  (altitude_degree _ ha.prime.ne_zero)
 choose μ hm using fun i=>precision_exists ha (grid ρ i) (word ρ fam i)
 have useLow {d:ℕ}
   (hh:Low d H.totalDegree (Raw.index H) (1000000000000*q) (131995*H.totalDegree) j):=
  hh k E ρ fam F H D.natDegree μ ha fit rfl rfl hm τ.floor τ.tight hi hj
 obtain⟨Φ,hΦ,hEΦ,φ,hφ,hf⟩:=Swell.field (E:=E) hr.full.prime
 obtain⟨δ₀,hd⟩:=has_shift hφ hf g.d
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 let P:=MvPolynomial.map (algebraMap (Polynomial k) E) H
 have hw:width P≤Raw.index H:=(width_bound _).trans hr.full.index.le
 have hdeg:3*P.degreeOf 3≤Raw.index H:=by
  rw[mul_comm]
  rw[←Nat.le_div_iff_mul_le (by decide:0<3)]
  refine degreeOf_le_iff.mpr fun x hx=> ?_
  have hc:WeightCap Fin.val (Raw.index H) P:=Finset.sup_le_iff.mp hr.full.index.le
  have h₀:Contact.ord x≤Raw.index H:=hc x hx
  rw[Contact.ord_eq] at h₀
  omega
 by_cases h₀:P.degreeOf 3≤1
 · by_cases h₁:width P≤6
   · obtain⟨r,n,χ,hχ,hmk,hs⟩:=useLow low.linear
     exact plain_solo (d:=0) τ hr g hφ hf hd h₀ (le_min hw h₁) (.inl (Plane.single φ δ₀))
      hm hχ hmk hs cost.bound hj
   have hsep:φ (pderiv 3 P)≠0:=fun h=>
    partial_out hr.full.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h))
   have ht':=(degree_multiplicity hφ hsep hd).resolve_right (by dsimp[P] at h₀ h₁;omega)
   obtain⟨r,n,χ,hχ,hmk,hs⟩:=useLow (low.double (by omega))
   exact plain_solo (d:=1) τ hr g hφ hf hd h₀ hw (.inl ht') hm hχ hmk hs cost.bound hj
 have h₂:P.degreeOf 3=2:=by omega
 obtain⟨hG,hno⟩:=Aster71.Swell.Flux18.screening hr.full h₂
 rcases Padded18.run_or_guard hr.full g hφ hf hd h₂ hb' with hrun|hguard
 · obtain⟨r,n,χ,hχ,hmk,hs⟩:=useLow (low.fast (by omega))
   exact solo_visible τ hr g hφ hf hd h₂ hb hb' (by omega) hG hno hrun
    hm hχ hmk hs cost.bound hj
 obtain⟨r,n,χ,hχ,hmk,hs⟩:=useLow (low.guard (by omega))
 exact plain_solo (d:=2) τ hr g hφ hf hd (by change P.degreeOf 3≤5;omega) hw
  (.inr ⟨by decide,hguard⟩) hm hχ hmk hs cost.bound hj
end BoxMotion19
end Aster71.Contact
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
noncomputable section
namespace Aster71.Swell.MarkMove18
open Biv Banner Contact
def Bundle.stamped19 (d b u r i j m n p : ℕ) (row : Lane18) (z : Rule) (pack : Bundle) : Bool :=
  (if d=3 then BMSmall18.test pack.o row b u pack.v.a pack.v.w pack.v.l pack.v.e p
    else pack.o.test18 row b u pack.v.a pack.v.w pack.v.l pack.v.e p 0) &&
  pack.v.nEE9 b u i j m n r pack.o.cap z

theorem stamped19_eq : Bundle.stamped19=Bundle.check := by
  funext d b u r i j m n p row z pack
  simp only [Bundle.stamped19,Bundle.check,nEH4]
end Aster71.Swell.MarkMove18
end
end
section
set_option autoImplicit false
section
/-! Integer certificate of the common price. Gross billing and toll use Bill18 verbatim. -/
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
noncomputable section
namespace Aster71.Swell.Slide19
set_option backward.isDefEq.respectTransparency false
open Lane18
open Deck Gauge Koala73.Geometry
variable{row:Lane18}{a b u w i j m n t l e p k y:ℕ}{μ τ:ℚ}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
private theorem gross_eq(ok:Lane18.Allowed b u row)(a w:ℕ):
  (Lane18.gross row b u a w:ℚ)=36*Lane18.pairPrice row b u a w:=by
 have he:11*u*w*row.t≤(6*u*a+6*w*b)*row.t+12*u*w*row.s:=by
  refine(Nat.mul_le_mul_left _ ok.spacing.le).trans (le_add_left ?_)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
 unfold Lane18.gross Lane18.pairPrice
 rw[Nat.cast_mul,Nat.cast_sub he]
 unfold Census.mixed
 push_cast
 ring
private theorem pairPrice_le(ok:Lane18.Allowed b u row)(a w:ℕ):
  Lane18.pairPrice row b u a w≤1000000*(Lane18.bill row b u a w:ℚ):=by
 have he:=gross_eq ok a w
 have hh:(Lane18.gross row b u a w:ℚ)≤36000000*(Lane18.bill row b u a w:ℚ):=by
  exact_mod_cast (show Lane18.gross row b u a w≤36000000*Lane18.bill row b u a w by unfold Lane18.bill;omega)
 linarith only[he,hh]
private theorem cut_sound{r:ℕ}(hi:0< i)(hj:0<j)(hk:0<k)(hr:0<r)
  (h:Lane18.cutTest p m n t i j k r=true):Cut p m n t i j k ((r:ℚ)/1107):=by
 simp only[Lane18.cutTest,decide_eq_true_eq] at h
 have he:1107*((m:ℚ)+n*i)*(j*k)+(t:ℚ)*(i*r)<(p:ℚ)*(i*r)*(j*k):=by exact_mod_cast h
 have h₁:(0:ℚ)< i:=by exact_mod_cast hi
 have h₂:(0:ℚ)<j:=by exact_mod_cast hj
 have h₃:(0:ℚ)<k:=by exact_mod_cast hk
 have h₄:(0:ℚ)<r:=by exact_mod_cast hr
 unfold Cut
 field_simp
 linarith only[he]
private def Slash(p m n k:ℕ)(μ τ:ℚ):Prop:=
 ((m:ℚ)+n)/(τ*τ)+n/τ+m/(μ*Gauge.auctionWidth μ τ k*(τ-k))<p
private theorem toll(ok:Lane18.Allowed b u row)(hl:l<4000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)
  (hh:Slash p (Lane18.both row b u a w l) (Lane18.drift row b u l) k μ τ):
  Deck.auctionCost l k μ τ (Lane18.pairPrice row b u a w) (Lane18.pairPrice row b u (b-1) (u-2)) ≤
   1000000*((p:ℚ)+4):=by
 let x:ℚ:= ⌈τ⌉₊
 let D:=μ*Gauge.auctionWidth μ τ k*(τ-k)
 have hτ:=(Nat.cast_nonneg _).trans_lt hk
 have hx:0≤x:=by unfold x;positivity
 have hD:0<D:=mul_pos (mul_pos hμ
  (Gauge.auctionWidth_pos μ hτ (by exact_mod_cast hk₀:(0:ℚ)<k))) (sub_pos.mpr hk)
 have h₀:2*(l:ℚ)*Lane18.pairPrice row b u a w≤1000000*(Lane18.both row b u a w l:ℚ):=by
  unfold Lane18.both
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (pairPrice_le ok a w)
   (show(0:ℚ)≤2*l by positivity)]
 have h₁:x*l*Lane18.pairPrice row b u (b-1) (u-2)≤1000000*x*(Lane18.drift row b u l:ℚ):=by
  unfold Lane18.drift
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (pairPrice_le ok (b-1) (u-2))
   (show(0:ℚ)≤x*l by positivity)]
 have h₂:(l:ℚ)≤4000000:=by exact_mod_cast hl.le
 have hx':x≤τ+1:=(Nat.ceil_lt_add_one hτ.le).le
 have hm:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx'
  (by norm_num:(0:ℚ)≤1000000)) (Nat.cast_nonneg (Lane18.drift row b u l))
 have h₃:=add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
  (div_le_div_of_nonneg_right (add_le_add h₀ (h₁.trans hm)) (mul_nonneg hτ.le hτ.le))
 refine h₃.trans ?_
 have he:(1000000*(Lane18.both row b u a w l:ℚ)+1000000*(τ+1)*(Lane18.drift row b u l:ℚ))/(τ*τ) =
   1000000*(((Lane18.both row b u a w l:ℚ)+Lane18.drift row b u l)/(τ*τ)+(Lane18.drift row b u l:ℚ)/τ):=by
  field_simp
 <;>ring
 rw[he,mul_div_assoc]
 change ((Lane18.both row b u a w l:ℚ)+Lane18.drift row b u l)/(τ*τ)+(Lane18.drift row b u l:ℚ)/τ+
  (Lane18.both row b u a w l:ℚ)/D<_ at hh
 linarith only[hh]
def scaledCut(p m n k y A C:ℕ):Bool:=
 Lane18.cutTest p (1107*(m+n)) n (39*1107*m*47215*C) y (y-1107*k) ((38*y+40*1107*k)*A) y
private theorem scaled_sound{A C:ℕ}(hk:0<k)(ha:1107*k<y)(hA:0<A)(hC:A≤C)
  (hc:scaledCut p m n k y A C=true):
  Slash p m n k ((1107/47215)*((A:ℚ)/C)) (y/1107):=by
 have hy:=(Nat.zero_le _).trans_lt ha
 have h₀:=cut_sound hy (Nat.sub_pos_of_lt ha)
  (show 0<(38*y+40*1107*k)*A by positivity) hy hc
 unfold Cut at h₀
 rw[Nat.cast_sub ha.le] at h₀
 push_cast at h₀
 have hpay:(1107:ℚ)*(m+n)/(y*(y/1107))=((m:ℚ)+n)/((y/1107)*(y/1107)):=by ring
 rw[hpay] at h₀
 have hk':(0:ℚ)<k:=by exact_mod_cast hk
 have hp:(1107:ℚ)*k<y:=by exact_mod_cast ha
 have hf:=sub_pos.mpr hp
 have hA':(0:ℚ)<A:=by exact_mod_cast hA
 have hC':(A:ℚ)≤C:=by exact_mod_cast hC
 have hC₀:=hA'.trans_le hC'
 have hy':(0:ℚ)<y:=by exact_mod_cast hy
 have hsmall:(1107:ℚ)/47215*((A:ℚ)/C)≤1/40:=by
  linarith only[(div_le_one hC₀).mpr hC']
 have hR:(y:ℚ)/1107-k=(y-1107*k)/1107:=by ring
 unfold Slash
 rw[Gauge.auctionWidth,ite_eq_left hsmall,Gauge.discreteWidth,hR]
 refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) h₀
 field_simp
<;>ring
def fraction(P Q y l:ℕ):ℕ×ℕ:=
 let x:=if Q≤2*P then (1,1) else (4*P*(Q-P),Q^2)
 if x.1*(y*Q)≤1107*l*P*x.2 then x else (1107*l*P,y*Q)
def budget(P Q y l A C:ℕ):Bool:=
 decide (0<A∧A≤C∧A*y*Q≤1107*l*P*C∧(Q≤2*P∨A*Q^2≤4*P*(Q-P)*C))
def nodeTest19(row:Lane18)(b u a w l e p k y:ℕ):Bool:=
 let m:=Lane18.both row b u a w l
 let n:=Lane18.drift row b u l
 let P:=47215*e
 let Q:=row.hazard*y
 decide (0<k∧1107*k<y∧y≤1107*l) &&
  if Q≤P then scaledCut p m n k y 1 1 else
   let f:=fraction P Q y l
   budget P Q y l f.1 f.2 && scaledCut p m n k y (1520*f.1) (1521*f.2)
private theorem budget_sound{P Q A C ε:ℕ}(hp:P<Q)(hP:0<P)
  (he:P=47215*e)(hq:Q=ε*y)(hk:0<k)(hky:(k:ℚ)<(y:ℚ)/1107)
  (hyl:(y:ℚ)≤1107*l)(hb:budget P Q y l A C=true):
  Angle k l e ε y ((1107/47215)*(1520/1521*((A:ℚ)/C))) (y/1107):=by
 simp only[budget,decide_eq_true_eq] at hb
 obtain⟨ha,hc,hac,hf⟩:=hb
 have ha':(0:ℚ)<A:=by exact_mod_cast ha
 have hc':(A:ℚ)≤C:=by exact_mod_cast hc
 have hC:=ha'.trans_le hc'
 have hP':(0:ℚ)<P:=by exact_mod_cast hP
 have hp':(P:ℚ)<Q:=by exact_mod_cast hp
 have hQ:=hP'.trans hp'
 have hq':(Q:ℚ)=(ε:ℚ)*y:=by exact_mod_cast hq
 have he':(P:ℚ)=47215*(e:ℚ):=by exact_mod_cast he
 refine rise (B:=(P:ℚ)/Q) (by positivity) ((div_le_one hQ).mpr hp'.le)
  ?_ hk hky hyl (by positivity) ((div_le_one hC).mpr hc') ?_ ?_
 · rw[←hq',div_mul_cancel₀ _ hQ.ne',he']
 · rcases hf with hf | hf
   · left
     have h:(Q:ℚ)≤2*P:=by exact_mod_cast hf
     field_simp
    <;>linarith only[h]
   right
   have h:(A:ℚ)*Q^2≤4*P*(↑(Q-P):ℚ)*C:=by exact_mod_cast hf
   rw[Nat.cast_sub hp.le] at h
   field_simp
  <;>linarith only[h]
 have h:(A:ℚ)*y*Q≤1107*l*P*C:=by exact_mod_cast hac
 field_simp
<;>linarith only[h]
theorem node_sound19(h:nodeTest19 row b u a w l e p k y=true)
  (he:0<e)(hl:l<4000000)(ok:Lane18.Allowed b u row):
  ∃μ τ:ℚ,0<μ∧0<k∧(k:ℚ)<τ∧τ≤l∧Angle k l e row.hazard y μ τ ∧
   Deck.auctionCost l k μ τ (Lane18.pairPrice row b u a w) (Lane18.pairPrice row b u (b-1) (u-2)) ≤
    1000000*((p:ℚ)+4):=by
 simp only[nodeTest19,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨hk,ha,hb⟩,h⟩:=h
 have hτ:(k:ℚ)<y/1107:=by
  have ha':(1107:ℚ)*k<y:=by exact_mod_cast ha
  linarith only[ha']
 have hb':(y:ℚ)≤1107*l:=by exact_mod_cast hb
 split at h
 · rename_i hP
   have hP':(row.hazard:ℚ)*y≤47215*(e:ℚ):=by exact_mod_cast hP
   refine⟨1107/47215,y/1107,by norm_num,hk,hτ,by linarith,
    plain hP' hb',toll ok hl (by norm_num) hk hτ ?_⟩
   simpa only[Nat.cast_one,div_one,mul_one] using scaled_sound hk ha (by decide) le_rfl h
 rename_i hP
 obtain⟨h₀,h₁⟩:=Bool.and_eq_true_iff.mp h
 let f:=fraction (47215*e) (row.hazard*y) y l
 have hB:budget (47215*e) (row.hazard*y) y l f.1 f.2=true:=h₀
 have h₃:=budget_sound (lt_of_not_ge hP) (by positivity) rfl rfl hk hτ hb' hB
 simp only[budget,decide_eq_true_eq] at hB
 have hA:=hB.1
 have hC:=hB.2.1
 have hC₀:=hA.trans_le hC
 have hμ:(0:ℚ)<(1107/47215)*(1520/1521*((f.1:ℚ)/f.2)):=by positivity
 refine⟨_,_,hμ,hk,hτ,by linarith,h₃,toll ok hl hμ hk hτ ?_⟩
 have hh:=scaled_sound hk ha (show 0<1520*f.1 by positivity)
  (show 1520*f.1≤1521*f.2 by omega) h₁
 rw[Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat] at hh
 rwa[show(1520:ℚ)/1521*((f.1:ℚ)/f.2)=(1520*f.1)/(1521*f.2) by ring]
end Aster71.Swell.Slide19
end
end
section
/-! Adaptation of SiftJet18. The moving polynomial keeps the common ceil cutoff. -/
section SlideFacetToll
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option Elab.async false
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
private theorem moving_ratio{τ₀ q r v:ℚ}
  (hp:0<τ₀)(hle:τ₀≤τ)(hq:τ₀≤q)(hr:r≤τ)(hr₀:0≤r)
  (hv:min q r*r≤v):r*r/(τ*τ)≤v/(τ₀*τ₀):=by
 have ht:=hp.trans_le hle
 have h₁:r*τ₀≤ min q r*τ:=by
  rcases le_total q r with h | h
  · rw[min_eq_left h,mul_comm q]
    exact mul_le_mul hr hq hp.le ht.le
  rw[min_eq_right h]
  exact mul_le_mul_of_nonneg_left hle hr₀
 have h₂:=mul_le_mul_of_nonneg_left hle hr₀
 rw[div_le_div_iff₀ (by positivity) (by positivity)]
 linarith only[mul_le_mul h₁ h₂ (by positivity) ((show 0≤r*τ₀ by positivity).trans h₁),
  mul_le_mul_of_nonneg_right hv (show 0≤τ*τ by positivity)]
theorem Local.siftedSlide19{τ₀:ℚ}(hτ₀:0<τ₀)(hcut:τ₀≤τ)(hv:Local v φ.toRingHom u)(hd:Steady v δ)(hc:δ z=0)
  (hz:Holds v z 0)(hz':IsAlgebraic E z)(hμ:0<μ)(hh:h≠0)
  (hu:0≤score v 0 h)(hl:h.natDegree≤l)(he:h.eval z≠0)
  (hm:∀f∈parts h,coeffDer δ f=0→a<copies h f→f.eval z≠0→lift v μ z f≤0)(ha:(a:ℚ)≤τ)(hl':τ≤l)(hs:slanted φ u μ τ z h):
  ∀(x y:ℚ),0≤x→0≤y →
   v.val (collision h l)≤x→v.val (moving δ h l ⌈τ₀⌉₊)≤y →
   collision h l≠0→moving δ h l ⌈τ₀⌉₊ ≠ 0 →
   0<a→(a:ℚ)<τ→1≤x/(μ*auctionWidth μ τ a*(τ-a))+y/(τ₀*τ₀):=by
 intro x y hx hy hxy hyx hn₁ hn₂ ha₀ hlt
 have ht:=lt_of_le_of_lt (Nat.cast_nonneg _) hlt
 have h₁:=mul_pos (mul_pos hμ (auctionWidth_pos μ ht (by exact_mod_cast ha₀:(0:ℚ)<a))) (sub_pos.mpr hlt)
 have h₂:0<τ*τ:=by positivity
 have h₂':0<τ₀*τ₀:=by positivity
 have h₃:=hv.sloped hz hh hu hs
 by_cases ht':free v μ z h a
 · have hr:=(auctionRetained ht' hz hμ hh hl hu ha hl' h₃ hn₁).trans hxy
   exact le_add_of_le_of_nonneg ((one_le_div h₁).mpr hr) (div_nonneg hy h₂'.le)
 let F:=(parts h).filter (fun f=>0<lift v μ z f)
 have ha':∃f∈F,a<copies h f:=by
  unfold free at ht'
  push Not at ht'
  obtain⟨f,hf,hg,hb⟩:=ht'
  exact⟨f,mem_filter.mpr ⟨hf,hg⟩,hb⟩
 obtain⟨g,hg,hb⟩:=ha'
 obtain⟨f,hf,hmax⟩:=exists_max_image F (copies h) ⟨g,hg⟩
 have hb':=hb.trans_le (hmax g hg)
 obtain⟨hf,hg⟩:=mem_filter.mp hf
 have hfree:free v μ z h (copies h f):=fun j hj pos=>
  hmax j (mem_filter.mpr ⟨hj,pos⟩)
 have hd':coeffDer δ f≠0:=by
  intro hd₀
  have he':f.eval z≠0:=by
   obtain⟨r,hr⟩:=(good hh hf).2.2
   intro he₀
   exact he (by rw[hr,Polynomial.eval_mul,he₀,zero_mul])
  exact hg.not_ge (hm f hf hd₀ hb' he')
 have hm':=(moving_gain_capped (a:=⌈τ₀⌉₊) hd hz hc hμ hu hh hf hl hg hd' hn₂).trans hyx
 have hcast:τ₀≤(⌈τ₀⌉₊:ℚ):=Nat.le_ceil _
 rw[Nat.cast_min] at hm'
 by_cases ht'':(copies h f:ℚ)≤τ
 · have hv₀:=moving_ratio hτ₀ hcut hcast ht'' (Nat.cast_nonneg _) hm'
   have hr:=(auctionRetained hfree hz hμ hh hl hu ht'' hl' h₃ hn₁).trans hxy
   have hq:=auction_ratio hμ (show 0<(a:ℚ) by exact_mod_cast ha₀)
    (by exact_mod_cast hb'.le:(a:ℚ)≤copies h f) ht''
   have hz₂:(τ*τ-(copies h f:ℚ)*copies h f)/(τ*τ)≤x/(μ*auctionWidth μ τ a*(τ-a)):=by
    rw[div_le_div_iff₀ h₂ h₁]
    exact hq.trans (mul_le_mul_of_nonneg_right hr h₂.le)
   refine le_trans ?_ (add_le_add hz₂ hv₀)
   rw[←add_div,sub_add_cancel,div_self h₂.ne']
 have hh':=hcut.trans (le_of_not_ge ht'')
 exact le_add_of_nonneg_of_le (div_nonneg hx h₁.le) ((one_le_div h₂').mpr
  ((mul_le_mul (le_min hcast hh') hh' hτ₀.le (hτ₀.le.trans (le_min hcast hh'))).trans hm'))
end Aster71.Gauge
end
end SlideFacetToll
section SlideFacetDeck
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
noncomputable section
namespace Aster71.Deck
open Swell.Slide19
open Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
variable{J:Type}{I₀ I₁ I₂ I₃:Finset J}
 {j₀:J→ Coord→E}{v₀:J→ Scale Φ}{ζ:J→E}
 {A₀ C₀:ℚ}{b₀ u₀ l₀:ℕ}
open Layers
variable{d₀:Derivation ℤ E E}
theorem Setting.siftedSlide19[CharP Φ 2130706433]
  (hb:Setting B₀ H φ b₀ u₀ l₀ I₀ j₀ v₀ A₀ C₀)
  (hf:Fractions φ.toRingHom)(hd:Follows φ H d₀ δ)
  (hi:Function.Injective ζ)(hz:∀z,d₀ (ζ z)=0)
  (ha:∀z∈I₀,Aligned d₀ (j₀ z) 3)(hs:b₀-1≤s)(ht:u₀-3+1≤t)
  (hh:h≠0)(hp:h∈Banner.roof φ l a b n)(hl:l<2130706433)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  {Q₀:Polynomial E}(hq:Q₀≠0)
  (hguard:∀z∈I₀,Q₀.eval (ζ z)≠0→ ∀ν:ℚ,0<ν→ ∀f∈parts h,coeffDer δ f=0 →
   k<copies h f→f.eval (algebraMap E Φ (ζ z))≠0 →
   lift (v₀ z) ν (algebraMap E Φ (ζ z)) f≤0)
  (hslant:∀z∈I₀, ∃ν σ:ℚ,0<ν∧τ≤σ∧σ≤l ∧
   Price μ τ k≤Price ν σ k∧slanted φ (j₀ z) ν σ (algebraMap E Φ (ζ z)) h):
  (I₀.card:ℚ)≤(Q₀.natDegree:ℚ)+auctionCost l k μ τ (ticket B₀ l₀ b₀ u₀ A₀ a b) (ticket B₀ l₀ b₀ u₀ A₀ s t):=by
 have hcap:=main_cap hb.scene.standard hp
 have hlen:=(Banner.mem_palette.mp hp).1
 let J₁:=I₀.filter fun z=>Q₀.eval (ζ z)=0
 let I₁:=I₀.filter fun z=>Q₀.eval (ζ z)≠0
 have ht₁:J₁.card≤Q₀.natDegree:=
  Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hq hi.injOn (fun z hz=>(mem_filter.mp hz).2)
 have hsplit₁:J₁.card+I₁.card=I₀.card:=
  card_filter_add_card_filter_not (s:=I₀) _
 rw[←hsplit₁,Nat.cast_add]
 refine add_le_add (Nat.cast_le.mpr ht₁) ?_
 let I:=I₁.filter fun z=>h.eval (algebraMap E Φ (ζ z))≠0
 let J₀:=I₁.filter fun z=>h.eval (algebraMap E Φ (ζ z))=0
 have hsI:I⊆I₀:=(filter_subset _ I₁).trans (filter_subset ..)
 have ht₀:J₀.card≤l:=by
  have hg:=(algebraMap E Φ).injective.comp hi
  exact(Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hh hg.injOn
   (fun z hz=>(mem_filter.mp hz).2)).trans hlen
 have hsplit:J₀.card+I.card=I₁.card:=
  card_filter_add_card_filter_not (s:=I₁) _
 have hg:=hd.growth hb.scene.standard hb.model.law hs ht hcap
 have he:=collision_ne hh (hlen.trans_lt hl) l
 have he':=moving_ne hh (hlen.trans_lt hl) hlen δ ⌈τ⌉₊
 have hx:=hb.sumPlus ((asymptotic_spread hf hh hcap).pow (2*l))
  (collision_space E hh hlen) he hsI
 have hy:=hb.sumPlus (moving_cost hf hh hlen ⌈τ⌉₊ hcap hg)
  (moving_space E hh δ l ⌈τ⌉₊) he' hsI
 rw[charge_mul,Nat.cast_mul,Nat.cast_ofNat] at hx
 rw[charge_add,charge_mul,charge_mul] at hy
 push_cast at hy
 let L:=collision h l
 let R:=moving δ h l ⌈τ⌉₊
 let x:=fun z=>max 0 ((v₀ z).val L)
 let y:=fun z=>max 0 ((v₀ z).val R)
 have h₁:(∑z∈I,x z)≤2*l*ticket B₀ l₀ b₀ u₀ A₀ a b:=by
  unfold ticket x L
  linarith only[hx]
 have h₂:(∑z∈I,y z)≤2*l*ticket B₀ l₀ b₀ u₀ A₀ a b +
   (⌈τ⌉₊:ℚ)*l*ticket B₀ l₀ b₀ u₀ A₀ s t:=by
  unfold ticket y R
  linarith only[hy]
 have h₃:∀z∈I,1≤x z/(μ*auctionWidth μ τ k*(τ-k))+y z/(τ*τ):=by
  intro z hI
  obtain⟨hz₀,hne⟩:=mem_filter.mp hI
  obtain⟨hZ,hgood⟩:=mem_filter.mp hz₀
  have hv:=hb.points z hZ
  have hh₀:=hb.scene.orders z hZ
  rw[thick_one,aeval_eq_eval] at hh₀
  obtain⟨ν,σ,hν,hτσ,hσ,hprice,hsl⟩:=hslant z hZ
  have ht₀:=lt_of_le_of_lt (Nat.cast_nonneg _) hk
  have hpos:0<Price μ τ k:=
   mul_pos (mul_pos hμ (auctionWidth_pos μ ht₀ (by exact_mod_cast hk₀:(0:ℚ)<k))) (sub_pos.mpr hk)
  have hx₀:0≤x z:=le_max_left ..
  have ht':=hk.trans_le hτσ
  have hs₀:=hv.siftedSlide19 ht₀ hτσ (hv.steady hf hd (shift_site (ha z hZ) hh₀)) (hd.constant (hz z))
   (hv.constant _) (isAlgebraic_algebraMap _) hν hh (hv.roof hh hp) hlen hne
   (hguard z hZ hgood ν hν) ht'.le hσ hsl (x z) (y z)
   hx₀ (le_max_left ..) (le_max_right ..) (le_max_right ..) he he' hk₀ ht'
  exact hs₀.trans (add_le_add (div_le_div_of_nonneg_left hx₀ hpos hprice) le_rfl)
 have h₄:=sum_le_sum h₃
 rw[sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,←sum_div,←sum_div] at h₄
 have hpτ:=lt_of_le_of_lt (Nat.cast_nonneg _) hk
 have hW:=auctionWidth_pos μ hpτ (by exact_mod_cast hk₀:(0:ℚ)<k)
 rw[←hsplit,Nat.cast_add,auctionCost,add_assoc]
 refine add_le_add (Nat.cast_le.mpr ht₀) (h₄.trans (add_le_add ?_ ?_))
 · exact div_le_div_of_nonneg_right h₁ (mul_nonneg (by positivity) (sub_nonneg.mpr hk.le))
 exact div_le_div_of_nonneg_right h₂ (by positivity)
end Aster71.Deck
end
end SlideFacetDeck
end
section
/- DirectSelect18 with the actual contact deficit supplied once per regular label. -/
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open Koala73.Protocol
open Layers Census
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:Rate}{basis:family.Basis}
open Tests
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
open Plane
namespace Direct18
open Lane18
variable{row:Lane18}{ρ:K →+* k₀}
theorem nbv2
  (hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (run:Runs18 H g.d J I₀ row.s row.t)(ok:Lane18.Allowed b u₁ row)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0)
  (ht₀:1<I₀.card)(ht:2379734000000*(2*(u₁-3)+1)^2*b<I₀.card)
  (hR:ShortEq k₀ H)
  (hd:Follows φ H g.d δ)
  (hcost:1000000*((p:ℚ)+4)<I₀.card)
  (hr:h∈Banner.roof φ l a w (w+1))(h₀:h≠0)(hg:Guarded E δ h k)
  (he':0<e)(hl:l<4000000)
  (hnode:Slide19.nodeTest19 row b u₁ a w l e p k n=true)(hd':d≤1107)
  (hsl:∀z∈I₀,∃Δ:ℕ,∀i' j':ℕ,
   (47215+row.hazard*Δ)*j'+d*i'≤n+e*Δ→h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i' (j'+1)):
  False:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 obtain⟨e₀,m,c,hc⟩:=ok.ticket
 obtain⟨B,v,hB,hSet⟩:=nby8 hh g hφ hf ok.positive ok.spacing he ht₀ ht hR
  ok.maximum ok.speed run hc
 obtain⟨μ,τ,hμ,hk₀,hk',hτ,hangle,htoll⟩:=Slide19.node_sound19 hnode he' hl ok
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hslant:∀z∈I₀, ∃ν σ:ℚ,0<ν∧τ≤σ∧σ≤l ∧
   Slide19.Price μ τ k≤Slide19.Price ν σ k∧slanted φ (J z) ν σ (algebraMap E Φ (ζ z)) h:=by
  intro z hz
  obtain⟨Δ,hΔ⟩:=hsl z hz
  obtain⟨ν,σ,hν,hτσ,hσ,h₁,h₂,h₃⟩:=hangle Δ
  refine⟨ν,σ,hν,hτσ,hσ,h₃,?_⟩
  intro i' j' hij
  have hσ':0<σ:=(lt_of_le_of_lt (Nat.cast_nonneg _) hk').trans_le hτσ
  have h₄:=Slide19.threshold hν hσ' h₁ h₂ (by exact_mod_cast hd':(d:ℚ)≤1107) hij
  exact hΔ i' j' (by exact_mod_cast h₄)
 have hsum:=hSet.siftedSlide19 hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside he))
  le_rfl (show u₁-3+1≤u₁-2 by have:=hh.low;omega) h₀ hr (hl.trans (by decide)) hμ hk₀ hk' hτ
  (one_ne_zero:(1:Polynomial E)≠0) (fun z hzi _ ν hν f hfx hder hcopies hne=>
   (hSet.points z hzi).no_gain (isAlgebraic_algebraMap _) hν (good h₀ hfx).1.ne_zero hne
    (hg f hfx hder hcopies)) hslant
 rw[Lane18.ticket_pair row hB,Lane18.ticket_pair row hB,Polynomial.natDegree_one,Nat.cast_zero,zero_add] at hsum
 exact hcost.not_ge (hsum.trans htoll)
end Direct18
end Aster71.Swell
end
end
section
/-! At a fixed label take the actual contact deficit in the slope and budget.
    Adapted from Arc025, BevelTotals, MidLiftOne18, LiftFive18 and MoveTrace18. -/
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ ε γ:ℕ}
variable{ι:Type}{pin msg:ι→k}
variable{J:Finset ι}{μ:ι→ℕ}{Z₀:Polynomial k}
open Banner
variable{v₀:Coord→Form k}{T:Labels k}{S:Axis k}{z:k}
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{Φ:Type} [Field Φ][Algebra E Φ]{φ:MvPolynomial Coord E →ₐ[E] Φ}
 {U V:Polynomial Φ}{y₀:Coord→E}{ζ:Φ}
variable{η:ι→ℕ}{t:ℕ}
private theorem slide_credit(L θ γ u N h b s x y:ℕ)
  (hs:s+θ=L+γ)(hδ:δ≤θ)(hb:b+e*(L+γ)=m*N+h*a)
  (hv:m*N≤y+e*s)(hf:h*(a-i)+y≤x)
  (ht:x+r<b+(g+u*δ)*j)(hj:(g+u*δ)*j+h*i≤r+e*δ):False:=by
 rw[←hs,mul_add] at hb
 have h₁:=Nat.mul_le_mul_left e hδ
 have h₂:h*a≤h*(a-i)+h*i:=by
  rw[←mul_add]
  exact Nat.mul_le_mul_left h (by omega)
 omega
namespace Hit
variable[CharP k 2130706433](ctx:Hit pin msg J μ H P Z₀ d γ δ g)
include ctx
theorem stair_slide19(hl:Lift P Z₀ (locator pin J) H γ g (ε*δ) n A Q)
  (hd:D≠0)(hz:D∣Z₀)(hs:∀i∈J,IsCoprime D (localX (pin i)))
  (hc:IsCoprime D S.determinant)(hr:S.residue D z P)
  (hp:T∈archive pin msg (fun i=>m-e*(μ i+η i)) H D (S.swap l) l a w d b)(hhp:T∈retain H l a w d b r)
  (hm:(∑i∈J,η i)≤t)
  (hb:b+e*(altitude d H+t+γ)=m*J.card+D.natDegree*a)
  (hx:x.degree≤n)(h₁:(g+ε*δ)*x.degree+D.natDegree*i≤r+e*δ):
  (aeval (corrected P Z₀ A (locator pin J) Q) (atLabel z i T)).coeff x=0:=by
 by_contra he
 have ht:=trial_height hl.depth hx
  (hl.height_all ctx.degree ctx.reach (by rw[locator_degree,ctx.count])) hhp z i he
 have hg:=label_grid hp z i
 have hv:=pole_dvd hl.depth hx hc hr (corrected_pole hz _ _ _ _) hp i
 have hu (j) (hj:j∈J):localX (pin j)^(m-e*(μ j+η j)) ∣
   (aeval (corrected P Z₀ A (locator pin J) Q) (atLabel z i T)).coeff x:=by
  obtain⟨G,hG⟩:=hg j
  exact trial_grid hl.depth hx
   (corrected_moves (ctx.hits j hj) (ctx.zero j hj) (local_factor hj) A Q) hG
 let ϑ:=δ+(t-∑i∈J,η i)
 have hx₀:(∑i∈J,(μ i+η i))+ϑ=altitude d H+t+γ:=by
  have hh:=ctx.mass
  rw[sum_add_distrib]
  unfold ϑ
  omega
 exact slide_credit _ _ _ _ _ _ _ _ _ _ hx₀ (show δ≤ϑ by unfold ϑ;omega) hb
  (sum_shortfall J (fun i=>μ i+η i) e m)
  (trial_roots hd ctx.inj hs he hu hv) ht h₁
theorem neY2(hz:Z₀≠0)(hφ:φ (toE H)=0)
  (hh:H.degreeOf 3≤1)
  (hd:D≠0)(hz':D∣Z₀)(hs:∀i∈J,IsCoprime D (localX (pin i)))
  (hc:IsCoprime D S.determinant)(hr:S.residue D z P)
  (hp:T∈archive pin msg (fun i=>m-e*(μ i+η i)) H D (S.swap l) l a w d b)(hhp:T∈retain H l a w d b r)
  (hm:(∑i∈J,η i)≤t)
  (hb:b+e*(altitude d H+t+γ)=m*J.card+D.natDegree*a)
  (h₁:(g+1*δ)*j+D.natDegree*i≤r+e*δ):
  project k φ T∈touch φ (point E P) (algebraMap E Φ (ν (Polynomial.C z))) i (j+1):=by
 rw[touch_iff,label_coeff,germ_iff]
 obtain⟨A,Q,hl⟩:=ctx.nc9F hh j
 refine hl.local_order hz ctx.regular (φ:=φ.toRingHom) hφ (deep_iff.mpr fun x hx=> ?_)
 have hu:=Nat.le_of_lt_succ hx
 exact ctx.stair_slide19 hl hd hz' hs hc hr hp hhp hm hb hu
  ((Nat.add_le_add_right (Nat.mul_le_mul_left (g+1*δ) hu) _).trans h₁)
theorem np6Q(hz:Z₀≠0)(hφ:φ (toE H)=0)
  (hh:H.degreeOf 3≤5)
  (hd:D≠0)(hz':D∣Z₀)(hs:∀i∈J,IsCoprime D (localX (pin i)))
  (hc:IsCoprime D S.determinant)(hr:S.residue D z P)
  (hp:T∈archive pin msg (fun i=>m-e*(μ i+η i)) H D (S.swap l) l a w d b)(hhp:T∈retain H l a w d b r)
  (hm:(∑i∈J,η i)≤t)
  (hb:b+e*(altitude d H+t+γ)=m*J.card+D.natDegree*a)
  (h₁:(g+2*δ)*j+D.natDegree*i≤r+e*δ):
  project k φ T∈touch φ (point E P) (algebraMap E Φ (ν (Polynomial.C z))) i (j+1):=by
 rw[touch_iff,label_coeff,germ_iff]
 obtain⟨A,Q,hl⟩:=ctx.nc9E hh j
 refine hl.local_order hz ctx.regular (φ:=φ.toRingHom) hφ (deep_iff.mpr fun x hx=> ?_)
 have hu:=Nat.le_of_lt_succ hx
 exact ctx.stair_slide19 hl hd hz' hs hc hr hp hhp hm hb hu
  ((Nat.add_le_add_right (Nat.mul_le_mul_left (g+2*δ) hu) _).trans h₁)
end Hit
end Aster71.Sprig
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
variable{G:Form k}{η:I→ℕ}{V:Submodule k (Labels k)}
variable{ε:ℕ}
theorem stair_slide19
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
  (hz:z∈T)(h₀:z∈hits fam jets H)(hr:eval (jets z) (pderiv 3 (toE H))≠0):
  ∃δ:ℕ, ∀i j:ℕ,(47215+ε*δ)*j+D.natDegree*i≤r+e*δ →
  y∈Sprig.touch φ (jets z) (algebraMap E Φ (lifted E (ρ z))) i (j+1):=by
 obtain⟨hl,hv⟩:=mem_filter.mp h₀
 rw[pderiv_map] at hr
 obtain⟨J,δ,hc,hcap,ctx⟩:=hit_mark τ hη hz hl hμ (read_zero.mp hv) (mt read_zero.mpr hr)
 refine⟨δ,?_⟩
 intro i j h₁
 have hzero:φ (toE H)=0:=(hφ _).mpr dvd_rfl
 have hne:=mul_ne_zero (locator_ne (grid ρ) J) τ.nonzero
 have hm:(∑i∈J,t*χ i)≤t*n:=by
  rw[←mul_sum]
  exact Nat.mul_le_mul_left t hcap
 have he:b+e*(altitude (131071+D.natDegree) H+t*n+
   (178286-(131071+D.natDegree)))=m*J.card+D.natDegree*a:=by
  rw[hb,hc,←Nat.add_sub_assoc ha.1]
  unfold limitAt
  have:=ha.fee
  omega
 apply(show fleet E (project k φ) (layer V H l a w (131071+D.natDegree) b r) ≤
  Sprig.touch φ (jets z) (algebraMap E Φ (lifted E (ρ z))) i (j+1) from ?_) hy
 apply Submodule.span_le.mpr
 rintro _ ⟨T,hT,rfl⟩
 rcases hh with ⟨rfl,hu⟩ | ⟨rfl,hu⟩
 · exact ctx.neY2 hne hzero hu τ.nonzero (dvd_mul_left ..)
    (fun i _=>τ.sites i) τ.clean (τ.residue z hl) (hV hT.1) hT.2 hm he h₁
 exact ctx.np6Q hne hzero hu τ.nonzero (dvd_mul_left ..)
  (fun i _=>τ.sites i) τ.clean (τ.residue z hl) (hV hT.1) hT.2 hm he h₁
end MarkMove18
end Aster71.Swell
end
end
section
/-! Tier18 with a common motion cutoff and label-dependent angles. -/
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace Aster71.Swell.Tiers
set_option backward.isDefEq.respectTransparency false
open Finset
variable{o:Tiers}{row:Lane18}{b u a w l e p loss q n:ℕ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
private def nb9E(row:Lane18)(b u a w l e p loss k y:ℕ):Bool:=
 decide (loss=0∨(100*b*a*a<2130706433*(k+1)*(k+1) ∧
  (2130706433+1)*l≤loss*(k+1))) &&
 Slide19.nodeTest19 row b u a w l e p k y
/-- A stored threshold K keeps the original stop rule. Its corresponding
multiplicity index is K / row.mult. Only attainable widths need a cap check. -/
def na5G(o:Tiers)(row:Lane18)(b u a w l e p loss:ℕ):Bool:=
 decide (0<e∧0<a∧w≤a∧u≤w∧w-u≤a-b∧b*a<2130706433 ∧
  l<4000000∧0<row.mult) &&
 (valid o.z o.levels &&
  Tests.check (fun q=>decide ((Biv.massFast a w-Biv.massFast (a-b) (w-u))*o.z ≤
   o.cap+rebate a w b u o.z (q+3) o.levels)) (min u row.q-2)) &&
 nb9E row b u a w l e p loss (row.q*w/(6*row.mult)) o.z &&
 o.levels.all (fun t=>
  let k:=t.1/row.mult
  decide (t.1+1≤row.mult*(k+1)) && nb9E row b u a w l e p loss k t.2)
theorem nf4e(hp:o.na5G row b u a w l e p loss=true):
  0<e∧0<a∧w≤a∧u≤w∧w-u≤a-b∧b*a<2130706433 ∧
  l<4000000∧0<row.mult:=by
 simp only[na5G,Bool.and_eq_true,decide_eq_true_eq] at hp
 exact hp.1.1.1
theorem nr2Y(hp:o.na5G row b u a w l e p loss=true)
  (hqu:q≤u)(hqr:q≤row.q)(h3:3≤q)(hn:n≤w):
  ∃k:ℕ,q*n<6*row.mult*(k+1) ∧
   (loss=0∨(100*b*a*a<2130706433*(k+1)*(k+1) ∧
    (2130706433+1)*l≤loss*(k+1))) ∧
   Slide19.nodeTest19 row b u a w l e p k (o.rowFee w u q n)=true:=by
 simp only[na5G,nb9E,Bool.and_eq_true,decide_eq_true_eq] at hp
 obtain⟨⟨⟨⟨_,_,_,_,_,_,_,hm⟩,_⟩,hz⟩,ht⟩:=hp
 unfold rowFee
 generalize o.levels=xs at ht ⊢
 induction xs with
 | nil=>
  refine⟨row.q*w/(6*row.mult),?_,hz⟩
  exact(Nat.mul_le_mul hqr hn).trans_lt (Nat.lt_mul_div_succ _ (Nat.mul_pos (by decide) hm))
 | cons t xs ih=>
  simp only[List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at ht
  rw[feeAt]
  split
  · rename_i h
    have hx:n≤(6*t.1+5)/q:=le_trans h (min_le_right ..)
    have hy:=(Nat.le_div_iff_mul_le (by omega:0<q)).mp hx
    rw[Nat.mul_comm n] at hy
    refine⟨t.1/row.mult,?_,ht.1.2⟩
    rw[Nat.mul_assoc]
    exact(show q*n<6*(t.1+1) by omega).trans_le (Nat.mul_le_mul_left 6 ht.1.1)
  exact ih ht.2
theorem ngd2(hp:o.na5G row b u a w l e p loss=true)
  (hqu:q≤u)(hqr:q≤row.q)(h3:3≤q)
  (hf:∀t,(Banner.row (a-b) (w-u) q t).card≤(Banner.row a w 0 t).card):
  (∑t∈range (w+1),Banner.increment a w b u q t*o.rowFee w u q t)≤o.cap:=by
 simp only[na5G,Bool.and_eq_true,decide_eq_true_eq] at hp
 obtain⟨⟨⟨⟨_,_,ha,hu,hr,_⟩,hv,hc⟩,_⟩,_⟩:=hp
 have hs:=savings hf ha hr h3 hqu hu hv
 have ht:=of_decide_eq_true (Tests.checked hc (show q-3< min u row.q-2 by omega))
 rw[Nat.sub_add_cancel h3] at ht
 exact Nat.le_of_add_le_add_right (hs.trans ht)
end Aster71.Swell.Tiers
end
end
section
/-! Generic motion contradiction. The width ceiling and multiplicity are independent inputs.
    The selection and admissibility arguments follow MovePlain18 and MoveFlow18. -/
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
open MarkMove18
namespace Slide19
open Plane
open Deck
variable {δ₀:Derivation ℤ Φ Φ}
theorem plain_forbid {χ:I→ℕ} {fee:Bill}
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
  (hdeg:(row.hazard=1∧(toE H).degreeOf 3≤1)∨(row.hazard=2∧(toE H).degreeOf 3≤5))
  (hguard:Multiplicity φ δ₀ row.mult∨(row.mult=2∧Plane.Flux18.Safe φ δ₀ (width (toE H))))
  (hQ:width (toE H)≤row.q)
  (ok:Lane18.Allowed H.totalDegree (Raw.index H) row)
  (hcost:1000000*((p:ℚ)+4)<I₀.card)
  (hp:o.na5G row H.totalDegree (Raw.index H) a w l e p 0=true)
  (hμ:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i)) (hχ:∀i,χ i≤r)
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
 have hsav:=Tiers.ngd2 hp ((width_bound (toE H)).trans h.index.le) hQ
  (Plane.partial_width h.derivative) h₄
 have hv:=archive_surplus hA τ.positive (S.stable (l:=l)) hμ IRSProfile.card_index hχ hf₀
 have hr (i:ℕ):=roof_increment hφ (base_ne hA.prime.ne_zero) h₁ h₂ l i
 simp_rw [base_degree,base_index] at hr
 obtain⟨v,hv',y,hy,hy',hny⟩:=sieve (project_faithful hφ hA) archive_le (roof_start φ l a w)
  (roof_mono φ l a w) (fun _=>roof_finite) (fun i _=>hr i)
  (fun P hP=>project_cap φ (physically_le (archive_le hP))) hsav hv
 obtain⟨he',ha,_,_,_,hs',hl,_⟩:=Tiers.nf4e hp
 obtain⟨i,hw,_,hnode⟩:=Tiers.nr2Y hp
  ((width_bound (toE H)).trans h.index.le) hQ (Plane.partial_width h.derivative) hv'
 have hg:Gauge.Guarded E δ₀ y i:=by
  rcases hguard with hm|⟨h₂,hg⟩
  · exact Plane.guarded hφ hf hsep hd hb (by rwa[base_degree]) hm hw hny hy'
  rw[h₂] at hw
  exact hg ((hf₀.bounds.2.2.2.2).trans hl.le) hw hny hy'
 refine Direct18.nbv2 (ρ:=ρ) h g hrun ok hφ hf he ht₀ ht hR hd hcost
  ((roof_mono φ l a w (Nat.succ_le_succ hv')) hy') hny hg he' hl hnode τ.tight ?_
 intro z hz
 have heq:(toE H).degreeOf 3=H.degreeOf 3:=by
  rw[degreeOf,degreeOf,degrees_map_of_injective _ (IsFractionRing.injective ..)]
 rw[heq] at hdeg
 exact stair_slide19 τ hdeg hμ hη hφ hf₀.allowed rfl le_rfl hy hz (hs hz) (he _ hz)
def Burn (b u L h n s U r p:ℕ) (row:Lane18):Prop:=
 ∃(a w l m e t:ℕ) (o:Tiers) (fee:Bill),
  o.na5G row b u a w l e p 0=true ∧
  Funding b u a w l m e r t L h n o.cap s U fee
def Plan (d mult top b u N L h n s U r:ℕ):Prop:=
 ∃(p:ℕ) (row:Lane18),Lane18.Allowed b u row ∧
  Grant18 b u N p 0∧Grant18 b u N (p+1) 0 ∧
  Burn b u L h n s U r p row ∧
  row.q=top∧row.mult=mult∧row.hazard=(if d=2 then 2 else 1) ∧
  (if d=2 then 2*(b-1) else b-1)≤row.s∧(if d=2 then 2*(u-3)+1 else u-3+1)≤row.t
variable {mult top:ℕ}
variable {χ:I→ℕ} {N:ℕ}
local notation "active" => clearSet (toE H) jets (hits fam jets H)
theorem solo
  (τ:JetTrace18 ρ fam D S)
  (hh:Raw.Rich fam jets R H N) (g:MidConcrete k fam jets)
  (hφ:principal φ (toE H)) (hf:Fractions φ.toRingHom)
  (hd:Follows φ (toE H) g.d δ₀)
  (hdeg:(toE H).degreeOf 3≤(if d=2 then 5 else 1))
  (hw:width (toE H)≤top)
  (hguard:Multiplicity φ δ₀ mult∨(mult=2∧Plane.Flux18.Safe φ δ₀ (width (toE H))))
  (hμ:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hχ:∀i,χ i≤r) (hmark:Mark ρ fam χ n)
  (hplans:Plan d mult top H.totalDegree (Raw.index H) N (altitude (131071+D.natDegree) H)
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
 exact hguard
end Slide19
end Aster71.Swell
end
end
section
/-! The bundling and interpolation structure follows MarkMove18.MoveProof18. -/
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 3500000
set_option maxRecDepth 33000
namespace Aster71.Swell
open MarkMove18
def MarkMove18.Bundle.slideCheck(b u r i j m n p:ℕ)(row:Lane18)(z:Rule)
  (pack:Bundle):Bool:=
 pack.o.na5G row b u pack.v.a pack.v.w pack.v.l pack.v.e p 0 &&
  pack.v.check b u i j m n r pack.o.cap z
namespace Slide19
variable{d mult top b u N r i j m n k p:ℕ}{z:Rule}{row:Lane18}
def Scope(d mult top b u N r i j m n:ℕ)(z:Rule):Prop:=
 Range b i j m n z (fun L h x s U=>Plan d mult top b u N L h x s U r)
structure Info(d mult top b u N p:ℕ) (row:Lane18):Prop where
 ok:Lane18.Allowed b u row
 grant:Grant18 b u N p 0
 grant':Grant18 b u N (p+1) 0
 fields:row.q=top∧row.mult=mult∧row.hazard=(if d=2 then 2 else 1) ∧
   (if d=2 then 2*(b-1) else b-1)≤row.s∧(if d=2 then 2*(u-3)+1 else u-3+1)≤row.t
theorem Info.paid(h:Info d mult top b u N p row)(pack:Bundle)
  (ht:pack.slideCheck b u r i j m n p row z=true):Scope d mult top b u N r i j m n z:=by
 intro L h₀ x s U hf hh hl hr hm hn hd hg
 obtain⟨ok,h₁,h₂,he⟩:=h
 rw[Bundle.slideCheck,Bool.and_eq_true] at ht
 have hv:=DeckRow.funded ht.2 hf hh hl hr hm hn hd hg
 exact⟨p,row,ok,h₁,h₂,⟨_,_,_,_,_,_,_,_,ht.1,hv⟩,he⟩
theorem Scope.joinL(h₁:Scope d mult top b u N r i k m n z)
  (h₂:Scope d mult top b u N r (k+1) j m n z):
  Scope d mult top b u N r i j m n z:=by
 intro L h x s U hf hh hl hr hm hn hd hg
 by_cases h₀:L≤k
 · exact h₁ L h x s U hf hh hl h₀ hm hn hd hg
 exact h₂ L h x s U hf hh (by omega) hr hm hn hd hg
theorem Scope.joinN(h₁:Scope d mult top b u N r i j m k z)
  (h₂:Scope d mult top b u N r i j (k+1) n z):
  Scope d mult top b u N r i j m n z:=by
 intro L h x s U hf hh hl hr hm hn hd hg
 by_cases h₀:x≤k
 · exact h₁ L h x s U hf hh hl hr hm h₀ hd hg
 exact h₂ L h x s U hf hh hl hr (by omega) hn hd hg
end Slide19
end Aster71.Swell
end
section
/-! Motion bounds for independent multiplicity and width inputs.
    The height reduction is the same as in BoxMotion19. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 7500000
set_option maxRecDepth 34000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Disc18 High19 BoxTiny19 Koala73.Pivot7101
open Swell Swell.MarkMove18 Banner Plane Deck
open scoped Classical Pointwise
namespace SlideBounds19
variable{b u q j mult top:ℕ}
def Stock{k:Type} [Field k](ρ:K →+* k)(fam:Family)(d mult top b u W L h s:ℕ):Prop:=
 ∃(r n:ℕ) (χ:I→ℕ),(∀i,χ i≤r)∧Mark ρ fam χ n ∧
  Slide19.Plan d mult top b u W L h n s (∑i,χ i) r
def Low(d mult top b u W i j:ℕ):Prop:=
 ∀(k E:Type) [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
  (ρ:K →+* k)(fam:Family)(F H:Form k)(h:ℕ)(μ:I→ℕ),
  Atom F H→Fits fam 132178→H.totalDegree=b→Raw.index H=u →
  (∀i,Precision (grid ρ i) (word ρ fam i) H (μ i)) →
  924≤h→h≤1107→i≤altitude (131071+h) H→altitude (131071+h) H≤j →
  Stock ρ fam d mult top b u W (altitude (131071+h) H) h (∑i,μ i)
variable{d i W L:ℕ}
theorem Low.glue(hl:Low d mult top b u W i L)(hr:Low d mult top b u W (L+1) j):Low d mult top b u W i j:=by
 intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hu hm hs ht hi hj
 by_cases he:altitude (131071+h) H≤L
 · exact hl k E ρ fam F H h μ ha fit hb hu hm hs ht hi he
 exact hr k E ρ fam F H h μ ha fit hb hu hm hs ht (by omega) hj
theorem naked(p:Slide19.Scope d mult top b u W 0 i j 0 0 ⟨1,0,0,262144*(b+u),0,0⟩):
  Low d mult top b u W i j:=by
 intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hu hm hs ht hi hj
 have hsum: ∑r,μ r≤262144*(b+u):=by
  calc
   _≤ ∑_r:I,(b+u):=sum_le_sum fun r _=>
    (contact_bound ha (hm r).divides).trans (by omega)
   _=_:=by rw[sum_const,card_univ,IRSProfile.card_index,smul_eq_mul]
 refine⟨0,0,fun _=>0,fun _=>le_rfl,unmarked ρ fam,?_⟩
 apply p _ _ _ _ _ hs ht hi hj le_rfl le_rfl
 · rw[←hb]
   exact altitude_degree _ ha.prime.ne_zero
 simp[Rule.Holds,hsum]
/-- Admissibility for all equations whose degree in the last variable is at least r.
    The ambient witnesses are exposed so that a separate geometric argument can use them. -/
def Guard(r b u:ℕ):Prop:=
 ∀{k E Φ:Type} [Field k] [IsAlgClosed k] [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E][Infinite E]
  [CharP k 2130706433][CharP E 2130706433][CharP Φ 2130706433]
  {ρ:K →+* k}{fam:Family}{F H:Form k}{T:Finset K}
  {φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{δ:Derivation ℤ Φ Φ},
  let P:=MvPolynomial.map (algebraMap (Polynomial k) E) H
  Atom F H→Full fam (fieldJet E ρ fam) P H.totalDegree (Raw.index H) T →
  (g:MidConcrete k fam (fieldJet E ρ fam))→principal φ P→Fractions φ.toRingHom →
  Follows φ P g.d δ→H.totalDegree=b→Raw.index H=u→ r≤P.degreeOf 3 →
  Multiplicity φ δ 2∨Plane.Flux18.Safe φ δ (width P)
/-- A general continuation for the only branch that the ordinary double row leaves open. -/
def Residual(b u q j:ℕ):Prop:=
 ∀{k E Φ:Type} [Field k] [IsAlgClosed k] [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E][Infinite E]
  [CharP k 2130706433][CharP E 2130706433][CharP Φ 2130706433]
  {ρ:K →+* k}{fam:Family}{F H:Form k}{D:Polynomial k}{S:Axis k}
  {φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{δ:Derivation ℤ Φ Φ},
  let P:=MvPolynomial.map (algebraMap (Polynomial k) E) H
  JetTrace18 ρ fam D S→Raw.Rich fam (fieldJet E ρ fam) F H (1000000000000*q) →
  (g:MidConcrete k fam (fieldJet E ρ fam))→principal φ P→Fractions φ.toRingHom →
  Follows φ P g.d δ→H.totalDegree=b→Raw.index H=u→Fits fam 132178 →
  altitude (131071+D.natDegree) H≤j →
  ¬ Multiplicity φ δ 2→ ¬ Plane.Flux18.Safe φ δ (width P)→False
theorem discharge(hu:u≤17)(cost:BoxMotion19.High b u (1000000000000*q) j)
  (low:Low 2 2 u b u (1000000000000*q) (131995*b) j)
  (rest:Residual b u q j):naa5 b u q:=by
 intro k E _ _ _ _ _ _ _ _ ρ fam F H T ha ht g hH fit chord he he'
 subst b u
 by_contra! hn
 obtain⟨_,_,_,_,_,ch,h₁,h₂⟩:=chord
 obtain⟨D,S,τ⟩:=na2a ρ ch h₁ h₂
 have hsub:T⊆hits fam (fieldJet E ρ fam) H:=
  fun z hz=>mem_filter.mpr ⟨ht.inside hz,ht.vanishes z hz⟩
 have hr:Raw.Rich fam (fieldJet E ρ fam) F H (1000000000000*q):=
  ⟨ha,⟨⟨ht.toTypeCap,filter_subset ..,ht.nonempty.mono hsub,
   fun _ hz=>(mem_filter.mp hz).2⟩,ht.active,ht.small⟩,hn.trans_le (card_le_card hsub)⟩
 obtain⟨s,hs⟩:=cost.high
 have hj:altitude (131071+D.natDegree) H≤j:=
  (altitude_mono (by have:=τ.tight;omega:131071+D.natDegree≤132178) H).trans
  (Nat.le_of_lt_succ (High19.upper ha ht g hH fit hn cost.tall hs))
 have hi:=(Nat.mul_le_mul_right H.totalDegree
  (show 131995≤131071+D.natDegree by have:=τ.floor;omega)).trans
  (altitude_degree _ ha.prime.ne_zero)
 obtain⟨Φ,hΦ,hEΦ,φ,hφ,hf⟩:=Swell.field (E:=E) hr.full.prime
 obtain⟨δ₀,hd⟩:=has_shift hφ hf g.d
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 let P:=MvPolynomial.map (algebraMap (Polynomial k) E) H
 have hw:width P≤Raw.index H:=(width_bound _).trans hr.full.index.le
 have hdeg:P.degreeOf 3≤5:=by
  refine degreeOf_le_iff.mpr fun x hx=> ?_
  have hc:WeightCap Fin.val (Raw.index H) P:=Finset.sup_le_iff.mp hr.full.index.le
  have h₀:Contact.ord x≤Raw.index H:=hc x hx
  rw[Contact.ord_eq] at h₀
  omega
 by_cases hg:Multiplicity φ δ₀ 2∨Plane.Flux18.Safe φ δ₀ (width P)
 · choose μ hm using fun i=>precision_exists ha (grid ρ i) (word ρ fam i)
   obtain⟨r,n,χ,hχ,hmark,hp⟩:=low k E ρ fam F H D.natDegree μ ha fit rfl rfl hm
    τ.floor τ.tight hi hj
   exact Slide19.solo (d:=2) (mult:=2) τ hr g hφ hf hd hdeg hw (hg.imp_right fun h=>⟨rfl,h⟩)
    hm hχ hmark hp cost.bound hj
 exact rest τ hr g hφ hf hd rfl rfl fit hj (fun h=>hg (.inl h)) (fun h=>hg (.inr h))
theorem conclude(hu:u≤17)(cost:BoxMotion19.High b u (1000000000000*q) j)
  (low:Low 2 2 u b u (1000000000000*q) (131995*b) j)
  (guard:Guard 0 b u):naa5 b u q:=by
 refine discharge hu cost low ?_
 intro k E Φ _ _ _ _ _ _ _ _ _ _ _ ρ fam F H D S φ δ P τ hr g hφ hf hd hb hw fit hj hm hs
 exact(guard hr.toAtom hr.full g hφ hf hd hb hw (Nat.zero_le _)).elim hm hs
theorem linear(hu:u≤17)(cost:BoxMotion19.High b u (1000000000000*q) j)
  (low:Low 2 2 u b u (1000000000000*q) (131995*b) j)
  (one:Low 1 1 6 b u (1000000000000*q) (131995*b) j)
  (guard:Guard 2 b u):naa5 b u q:=by
 refine discharge hu cost low ?_
 intro k E Φ _ _ _ _ _ _ _ _ _ _ _ ρ fam F H D S φ δ P τ hr g hφ hf hd hb hw fit hj hm hs
 by_cases h2:2≤P.degreeOf 3
 · exact(guard hr.toAtom hr.full g hφ hf hd hb hw h2).elim hm hs
 have hsep:φ (pderiv 3 P)≠0:=fun h=>
  partial_out hr.full.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h))
 have hwd:width P≤6:=by
  have hw':width P≤6*P.degreeOf 3:=(Plane.degree_multiplicity hφ hsep hd).resolve_left hm
  omega
 subst b u
 choose μ hh using fun i=>precision_exists hr.toAtom (grid ρ i) (word ρ fam i)
 have hi:=(Nat.mul_le_mul_right H.totalDegree
  (show 131995≤131071+D.natDegree by have:=τ.floor;omega)).trans
  (altitude_degree _ hr.toAtom.prime.ne_zero)
 obtain⟨r,n,χ,hχ,hmark,hp⟩:=one k E ρ fam F H D.natDegree μ hr.toAtom fit rfl rfl hh
  τ.floor τ.tight hi hj
 have hdeg:P.degreeOf 3≤1:=by omega
 exact Slide19.solo (d:=1) (mult:=1) τ hr g hφ hf hd hdeg hwd (.inl (Plane.single φ δ))
  hh hχ hmark hp cost.bound hj
end SlideBounds19
end Aster71.Contact
end
end
section
/-! Complete the linear case and keep the nonlinear residue visible. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 7500000
set_option maxRecDepth 34000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Disc18 High19 BoxTiny19 Koala73.Pivot7101
open Swell Swell.MarkMove18 Banner Plane Deck
open scoped Classical Pointwise
namespace SlideBounds19
variable{b u q j mult top:ℕ}
def ResidualFrom(r b u q j:ℕ):Prop:=
 ∀{k E Φ:Type} [Field k] [IsAlgClosed k] [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E][Infinite E]
  [CharP k 2130706433][CharP E 2130706433][CharP Φ 2130706433]
  {ρ:K →+* k}{fam:Family}{F H:Form k}{D:Polynomial k}{S:Axis k}
  {φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{δ:Derivation ℤ Φ Φ},
  let P:=MvPolynomial.map (algebraMap (Polynomial k) E) H
  JetTrace18 ρ fam D S→Raw.Rich fam (fieldJet E ρ fam) F H (1000000000000*q) →
  (g:MidConcrete k fam (fieldJet E ρ fam))→principal φ P→Fractions φ.toRingHom →
  Follows φ P g.d δ→H.totalDegree=b→Raw.index H=u→Fits fam 132178 →
  altitude (131071+D.natDegree) H≤j →
  ¬ Multiplicity φ δ 2→ ¬ Plane.Flux18.Safe φ δ (width P)→ r≤P.degreeOf 3→False
theorem linear_from(hu:u≤17)(cost:BoxMotion19.High b u (1000000000000*q) j)
  (low:Low 2 2 u b u (1000000000000*q) (131995*b) j)
  (one:Low 1 1 6 b u (1000000000000*q) (131995*b) j)
  (rest:ResidualFrom 2 b u q j):naa5 b u q:=by
 refine discharge hu cost low ?_
 intro k E Φ _ _ _ _ _ _ _ _ _ _ _ ρ fam F H D S φ δ P τ hr g hφ hf hd hb hw fit hj hm hs
 by_cases h2:2≤P.degreeOf 3
 · exact rest τ hr g hφ hf hd hb hw fit hj hm hs h2
 have hsep:φ (pderiv 3 P)≠0:=fun h=>
  partial_out hr.full.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h))
 have hwd:width P≤6:=by
  have hw':width P≤6*P.degreeOf 3:=(Plane.degree_multiplicity hφ hsep hd).resolve_left hm
  omega
 subst b u
 choose μ hh using fun i=>precision_exists hr.toAtom (grid ρ i) (word ρ fam i)
 have hi:=(Nat.mul_le_mul_right H.totalDegree
  (show 131995≤131071+D.natDegree by have:=τ.floor;omega)).trans
  (altitude_degree _ hr.toAtom.prime.ne_zero)
 obtain⟨r,n,χ,hχ,hmark,hp⟩:=one k E ρ fam F H D.natDegree μ hr.toAtom fit rfl rfl hh
  τ.floor τ.tight hi hj
 have hdeg:P.degreeOf 3≤1:=by omega
 exact Slide19.solo (d:=1) (mult:=1) τ hr g hφ hf hd hdeg hwd (.inl (Plane.single φ δ))
  hh hχ hmark hp cost.bound hj
end SlideBounds19
end Aster71.Contact
end
end
section
/-! The prices, endpoint coverage and ledger rows are verified with integer arithmetic. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
namespace Aster71.Contact.SlideBounds19
open Swell Swell.MarkMove18
structure Fare where
 p:ℕ
 price:ℕ
 extra:ℕ
 steps:ℕ
 limit:ℕ
def Fare.row(d mult top b u:ℕ)(f:Fare):Lane18:=
 ⟨top,if d=2 then 2*(b-1) else b-1,if d=2 then 2*(u-3)+1 else u-3+1,
  mult,if d=2 then 2 else 1,f.price⟩
def Fare.ok(d mult top b u N:ℕ)(f:Fare):Bool:=
 let h:=f.row d mult top b u
 decide (0<h.t∧h.t<h.s∧b≤42∧2*(u-3)+1≤7*h.t ∧
  0<f.steps∧f.steps<2130706433 ∧
  b*((37207*37207+2*37207)*h.s)≤f.steps*f.limit∧3*f.limit≤49200*h.t ∧
  ((f.extra≤1240∧f.steps*1240≤f.extra*21000000) ∨
   (1240≤f.extra∧f.steps≤21000000+(f.extra-1240)*12133)) ∧
  ((1≤f.extra∧7766500000+118023*(f.extra-1)≤h.price^2) ∨
   (1240≤f.extra∧89000^2+118023*(f.extra-1240)≤h.price^2)) ∧
  720*(0+1000000*(f.p+4))+rate18 b u≤720*N ∧
  10000000000000000≤0+1000000*(f.p+4) ∧
  2379734000000*(2*(u-3)+1)^2*b≤0+1000000*(f.p+4)∧u≤19 ∧
  720*(0+1000000*(f.p+1+4))+rate18 b u≤720*N)
variable{d mult top b u N i j:ℕ}{f:Fare}
theorem Fare.info(h:f.ok d mult top b u N=true):
  Slide19.Info d mult top b u N f.p (f.row d mult top b u):=by
 simp only[ok,decide_eq_true_eq] at h
 obtain⟨ht,hs,hb,hu,hp,hq,hτ,hv,hr,hc,h₀,h₁,h₂,h₃,h₄⟩:=h
 have hm:0+1000000*(f.p+4)≤0+1000000*(f.p+1+4):=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.le_succ _) _)) _
 exact⟨⟨ht,hs,hb,hu,f.extra,f.steps,f.limit,hp,hq,hτ,hv,hr,hc⟩,
  ⟨h₀,h₁,h₂,h₃⟩,⟨h₄,h₁.trans hm,h₂.trans hm,h₃⟩,rfl,rfl,rfl,le_rfl,le_rfl⟩
abbrev Strip:=List (ℕ×Bundle)
def revenue(b u:ℕ):Rule:=⟨1,0,0,262144*(b+u),0,0⟩
def Fare.audit(d mult top b u j:ℕ)(f:Fare):ℕ→ Strip→Bool
 | _,[]=>false
 | i,t :: rest=>
  t.2.slideCheck b u 0 i t.1 0 0 f.p (f.row d mult top b u) (revenue b u) &&
   if rest.isEmpty then decide (t.1=j) else f.audit d mult top b u j (t.1+1) rest
theorem Fare.cover{xs:Strip}(h:f.ok d mult top b u N=true)
  (hx:f.audit d mult top b u j i xs=true):
  Slide19.Scope d mult top b u N 0 i j 0 0 (revenue b u):=by
 induction xs generalizing i with
 | nil=>simp[audit] at hx
 | cons t rest ih=>
  rw[audit,Bool.and_eq_true] at hx
  have ht:=(Fare.info h).paid t.2 hx.1
  split at hx
  · have he:t.1=j:=of_decide_eq_true hx.2
    rwa[←he]
  exact ht.joinL (ih hx.2)
theorem Fare.low(f:Fare)(xs:Strip)(h:f.ok d mult top b u N=true)
  (hx:f.audit d mult top b u j i xs=true):Low d mult top b u N i j:=
 naked (Fare.cover h hx)
theorem purchase{q:ℕ}(high:List Biv.Step)(f₂:Fare)(x₂:Strip)(f₁:Fare)(x₁:Strip)
  (check:u≤17∧j≤1100000000∧High19.Quote (118023^2) b u 335 145 (1000000000000*q+1) ∧
   High19.schedule b u (1000000000000*q+1) (j+1) high=true ∧
   f₂.ok 2 2 u b u (1000000000000*q)=true∧f₂.audit 2 2 u b u j (131995*b) x₂=true ∧
   f₁.ok 1 1 6 b u (1000000000000*q)=true∧f₁.audit 1 1 6 b u j (131995*b) x₁=true)
  (rest:ResidualFrom 2 b u q j):naa5 b u q:=by
 obtain⟨hu,hj,ht,hs,h₂,h₂',h₁,h₁'⟩:=check
 exact linear_from hu ⟨hj,ht,high,hs⟩ (f₂.low x₂ h₂ h₂') (f₁.low x₁ h₁ h₁') rest
end Aster71.Contact.SlideBounds19
end
section
/-! For smaller total degrees increase the horizontal speed to preserve strict spacing. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
namespace Aster71.Contact.SlideBounds19
open Swell Swell.MarkMove18
def Fare.wideRow(d mult top b u:ℕ)(f:Fare):Lane18:=
 let t:=if d=2 then 2*(u-3)+1 else u-3+1
 ⟨top,max (if d=2 then 2*(b-1) else b-1) (t+1),t,
  mult,if d=2 then 2 else 1,f.price⟩
def Fare.wideOk(d mult top b u N:ℕ)(f:Fare):Bool:=
 let h:=f.wideRow d mult top b u
 decide (0<h.t∧h.t<h.s∧b≤42∧2*(u-3)+1≤7*h.t ∧
  0<f.steps∧f.steps<2130706433 ∧
  b*((37207*37207+2*37207)*h.s)≤f.steps*f.limit∧3*f.limit≤49200*h.t ∧
  ((f.extra≤1240∧f.steps*1240≤f.extra*21000000) ∨
   (1240≤f.extra∧f.steps≤21000000+(f.extra-1240)*12133)) ∧
  ((1≤f.extra∧7766500000+118023*(f.extra-1)≤h.price^2) ∨
   (1240≤f.extra∧89000^2+118023*(f.extra-1240)≤h.price^2)) ∧
  720*(0+1000000*(f.p+4))+rate18 b u≤720*N ∧
  10000000000000000≤0+1000000*(f.p+4) ∧
  2379734000000*(2*(u-3)+1)^2*b≤0+1000000*(f.p+4)∧u≤19 ∧
  720*(0+1000000*(f.p+1+4))+rate18 b u≤720*N)
variable{d mult top b u N i j:ℕ}{f:Fare}
theorem Fare.wideInfo(h:f.wideOk d mult top b u N=true):
  Slide19.Info d mult top b u N f.p (f.wideRow d mult top b u):=by
 simp only[wideOk,decide_eq_true_eq] at h
 obtain⟨ht,hs,hb,hu,hp,hq,hτ,hv,hr,hc,h₀,h₁,h₂,h₃,h₄⟩:=h
 have hm:0+1000000*(f.p+4)≤0+1000000*(f.p+1+4):=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.le_succ _) _)) _
 exact⟨⟨ht,hs,hb,hu,f.extra,f.steps,f.limit,hp,hq,hτ,hv,hr,hc⟩,
  ⟨h₀,h₁,h₂,h₃⟩,⟨h₄,h₁.trans hm,h₂.trans hm,h₃⟩,rfl,rfl,rfl,le_max_left _ _,le_rfl⟩
def Fare.wideAudit(d mult top b u j:ℕ)(f:Fare):ℕ→ Strip→Bool
 | _,[]=>false
 | i,t :: rest=>
  t.2.slideCheck b u 0 i t.1 0 0 f.p (f.wideRow d mult top b u) (revenue b u) &&
   if rest.isEmpty then decide (t.1=j) else f.wideAudit d mult top b u j (t.1+1) rest
theorem Fare.wideCover{xs:Strip}(h:f.wideOk d mult top b u N=true)
  (hx:f.wideAudit d mult top b u j i xs=true):
  Slide19.Scope d mult top b u N 0 i j 0 0 (revenue b u):=by
 induction xs generalizing i with
 | nil=>simp[wideAudit] at hx
 | cons t rest ih=>
  rw[wideAudit,Bool.and_eq_true] at hx
  have ht:=(Fare.wideInfo h).paid t.2 hx.1
  split at hx
  · have he:t.1=j:=of_decide_eq_true hx.2
    rwa[←he]
  exact ht.joinL (ih hx.2)
theorem Fare.wideLow(f:Fare)(xs:Strip)(h:f.wideOk d mult top b u N=true)
  (hx:f.wideAudit d mult top b u j i xs=true):Low d mult top b u N i j:=
 naked (Fare.wideCover h hx)
theorem purchaseWide{q:ℕ}(high:List Biv.Step)(f₂:Fare)(x₂:Strip)(f₁:Fare)(x₁:Strip)
  (check:u≤17∧j≤1100000000∧High19.Quote (118023^2) b u 335 145 (1000000000000*q+1) ∧
   High19.schedule b u (1000000000000*q+1) (j+1) high=true ∧
   f₂.wideOk 2 2 u b u (1000000000000*q)=true∧f₂.wideAudit 2 2 u b u j (131995*b) x₂=true ∧
   f₁.wideOk 1 1 6 b u (1000000000000*q)=true∧f₁.wideAudit 1 1 6 b u j (131995*b) x₁=true)
  (rest:ResidualFrom 2 b u q j):naa5 b u q:=by
 obtain⟨hu,hj,ht,hs,h₂,h₂',h₁,h₁'⟩:=check
 exact linear_from hu ⟨hj,ht,high,hs⟩ (f₂.wideLow x₂ h₂ h₂') (f₁.wideLow x₁ h₁ h₁') rest
end Aster71.Contact.SlideBounds19
end
section
-- From SmallLin18 in the 71.18 formalization.
set_option autoImplicit false
noncomputable section
namespace Aster71.Plane.BM18
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
section
open Matrix Finset Polynomial
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000
section
variable{E Φ S:Type} [Field E][Field Φ][Algebra E Φ][CommRing S][IsDomain S]
 {d e:ℕ}{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}
 {H:MvPolynomial (Fin 4) E}{f:Polynomial Φ}
 {F G:Polynomial (MvPolynomial (Fin 4) E)}
theorem elimination_one(hp:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (hH:H≠0)(hm:f.Monic)(hn:0<f.natDegree)
  (hF:F.natDegree≤e)(hG:G.natDegree≤e)
  (hfd:∀i,(F.coeff i).totalDegree≤d)(hgd:∀i,(G.coeff i).totalDegree≤d)
  (σ:MvPolynomial (Fin 4) E →+* S)
  (hprime:Prime (F.map σ))(hnd:¬ (F.map σ)∣(G.map σ))
  (hfe:(F.map σ).natDegree=e)(hl:f.natDegree≤e)(hu:e≤f.natDegree)
  (hz:f∣F.map φ.toRingHom)(hw:f∣G.map φ.toRingHom):
  H.totalDegree≤2*d:=by
 have hd:∀i j,(syl F G e e i j).totalDegree≤d:=by
  intro i j
  change ((shifted F G e e i).coeff j.val).totalDegree≤d
  induction i using Fin.addCases with
  | left i=>
   rw[shifted_left,coeff_X_pow_mul']
   split
   · exact hfd _
   simp
  | right i=>
   rw[shifted_right,coeff_X_pow_mul']
   split
   · exact hgd _
   simp
 have hdet:(syl F G e e).det≠0:=by
  intro hz'
  apply det_nonzero hprime hnd hfe (natDegree_map_le.trans hG) (hn.trans_le hl)
  rw[←det_map,hz',map_zero]
 have hm':=minor_degree hp hf hH hm (le_trans hl (Nat.le_add_right e e)) hd hdet
 have hv:f.natDegree*H.totalDegree≤(e+e)*d:=by
  apply hm'
  intro i
  refine⟨(shifted F G e e i).map φ.toRingHom,
   lt_of_le_of_lt natDegree_map_le (degree_shifted hF hG i),?_,fun j=>coeff_map ..⟩
  induction i using Fin.addCases with
  | left i=>
   rw[shifted_left,Polynomial.map_mul]
   exact dvd_mul_of_dvd_right hz _
  | right i=>
   rw[shifted_right,Polynomial.map_mul]
   exact dvd_mul_of_dvd_right hw _
 apply Nat.le_of_mul_le_mul_left _ hn
 rw[←mul_assoc]
 exact hv.trans (Nat.mul_le_mul_right _ (by omega))
end
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}
 {f:Polynomial Φ}
theorem front_one(hp:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(hg:H.degreeOf 3=1):
  Module.Finite (Front φ) Φ∧Module.finrank (Front φ) Φ≤1:=by
 have hi:Function.Injective (toFront φ):=by
  apply Function.Injective.of_comp (f:=algebraMap (Front φ) Φ)
  exact show Function.Injective ((algebraMap (Front φ) Φ).comp (toFront φ))
   from by rw[toFront_eq];exact atFirst_inj hp hn
 let P:=(lastPoly E H).map (toFront φ)
 have hd:P.natDegree=1:=by rw[show P=_ from rfl,natDegree_map_eq_of_injective hi,lastDegree,hg]
 have hP:P≠0:=by intro h;rw[h,natDegree_zero] at hd;contradiction
 have he:Polynomial.aeval (axis φ 3) P=0:=(last_eval φ H).trans ((hp H).mpr (dvd_refl H))
 have hi':IsIntegral (Front φ) (axis φ 3):=IsAlgebraic.isIntegral ⟨P,hP,he⟩
 have hm:=IntermediateField.adjoin.finrank hi'
 have hp':0<Module.finrank (Front φ) Φ:=by
  rw[←IntermediateField.finrank_top',←front_top hf]
  letI:=IntermediateField.adjoin.finiteDimensional hi'
  exact Module.finrank_pos
 refine⟨Module.finite_of_finrank_pos hp',?_⟩
 rw[front_top hf,IntermediateField.finrank_top'] at hm
 rw[hm,←hd]
 exact natDegree_le_of_dvd (minpoly.dvd _ _ he) hP
variable[Fact (Irreducible f)]
theorem relation_one(hp:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(hg:H.degreeOf 3=1)
  (hm:f.Monic):
  ∃P:Polynomial (Three E),P≠0∧P.natDegree≤1*f.natDegree ∧
   (P.map (embed3 φ f)).eval (AdjoinRoot.root f)=0:=by
 obtain⟨hfin,hr⟩:=front_one hp hf hn hg
 letI:Module.Finite (Front φ) Φ:=hfin
 letI:=(AdjoinRoot.powerBasis hm.ne_zero).finite
 letI:Module.Finite (Front φ) (AdjoinRoot f):=Module.Finite.trans Φ _
 let t:=AdjoinRoot.root f
 let A:=minpoly (Front φ) t
 have hA:A≠0:=minpoly.ne_zero (IsIntegral.of_finite _ _)
 have ha:A.natDegree≤1*f.natDegree:=by
  apply(minpoly.natDegree_le t).trans
  rw[←Module.finrank_mul_finrank (Front φ) Φ (AdjoinRoot f),
   (AdjoinRoot.powerBasis hm.ne_zero).finrank,AdjoinRoot.powerBasis_dim]
  exact Nat.mul_le_mul_right _ hr
 obtain⟨P,c,hc,hd,he⟩:=clear_polynomial (front_fractions φ) A
 refine⟨P,?_,hd.trans ha,?_⟩
 · intro h
   rw[h,Polynomial.map_zero] at he
   exact mul_ne_zero (C_ne_zero.mpr hc) hA he.symm
 have he':embed3 φ f=(algebraMap (Front φ) (AdjoinRoot f)).comp (toFront φ):=by
  rw[IsScalarTower.algebraMap_eq (Front φ) Φ (AdjoinRoot f),
   RingHom.comp_assoc,toFront_eq]
  rfl
 rw[he',←Polynomial.map_map,he,eval_map,←aeval_def,map_mul]
 exact mul_eq_zero_of_right _ (minpoly.aeval (Front φ) t)
theorem fundamental_one(hp:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(hg:H.degreeOf 3=1)
  (hm:f.Monic):∃P,Fundamental φ f P∧P.natDegree≤f.natDegree:=by
 obtain⟨Q,hQ,hd,hz⟩:=relation_one hp hf hn hg hm
 obtain⟨P,hP,hdv,hz'⟩:=prime_vanishing (rootEval φ f) Q hQ
  ((rootEval_apply _ _ _).trans hz)
 have hne:P.map (atFirst φ)≠0:=by
  intro he
  exact hP.ne_zero (Polynomial.map_injective _ (atFirst_inj hp hn)
   (he.trans (Polynomial.map_zero _).symm))
 have hl:=(natDegree_le_of_dvd ((rootEval_iff _).mp hz') hne).trans natDegree_map_le
 have hnf:0<f.natDegree:=Irreducible.natDegree_pos (Fact.out:Irreducible f)
 have hup:=(natDegree_le_of_dvd hdv hQ).trans hd
 refine⟨P,⟨hP,hl,by omega,fun R=>⟨?_,?_⟩⟩,by omega⟩
 · intro hR
   apply divides_by_root hP (hnf.trans_le hl) _ (embed3_injective hp hn f) (AdjoinRoot.root f)
   · rwa[←rootEval_apply]
   rwa[←rootEval_apply]
 rintro ⟨S,rfl⟩
 rw[map_mul,hz',zero_mul]
end
section
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:Four E →ₐ[E] Φ}{H:Four E}{f:Polynomial Φ} [Fact (Irreducible f)]
 {i:ℕ}{P:Polynomial (Three E)}
 {τ:Three (RootBase E f) →ₐ[RootBase E f] AdjoinRoot f}
 {δ D₀:Derivation ℤ Φ Φ}{d₀:Derivation ℤ E E}
set_option maxHeartbeats 1200000
set_option maxRecDepth 9000
theorem principal_one(hp:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 H)≠0)(hg:H.degreeOf 3=1)(hm:f.Monic)
  (hi:Transcendental (base φ 2) (f.coeff i))
  (hτ:∀i:Fin 3,τ (MvPolynomial.X i)=algebraMap Φ (AdjoinRoot f) (first φ i)):
  ∃F:MvPolynomial (Fin 3) (RootBase E f),
   (F≠0∧ ∀Q,τ Q=0↔F∣Q)∧1≤F.degreeOf 2:=by
 obtain⟨P,hP,_⟩:=fundamental_one hp hf hn hg hm
 have ht:=rootValue_transcendental hm hi
 refine⟨carry (rootValue E f) P,carry_principal hτ ht hP,?_⟩
 by_contra! hx
 apply hP.prime.ne_zero
 apply vanishes_without_X hp hn (root_transcendental hm hi) ((hP.vanishes _).mpr (dvd_refl _))
 intro j
 exact Nat.eq_zero_of_le_zero ((carry_degree (P:=P) ht j 2).trans (by omega))
end
end Aster71.Plane.BM18
end
-- From LinFlex18 in the 71.18 formalization.
noncomputable section
namespace Aster71.Plane.BM18
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open MvPolynomial Koala73.Geometry
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:Four E →ₐ[E] Φ}{H:Four E}{f:Polynomial Φ} [Fact (Irreducible f)]
 {i:ℕ}{P:Polynomial (Three E)}
 {τ:Three (RootBase E f) →ₐ[RootBase E f] AdjoinRoot f}
 {δ D₀:Derivation ℤ Φ Φ}{d₀:Derivation ℤ E E}
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
theorem derivative_multiple[CharP E 2130706433](Q R:Three E)(h:Q.degreeOf 2<2130706433)
  (he:pderiv 2 Q=Q*R):Q.degreeOf 2=0:=by
 by_contra hn
 have hd:pderiv 2 Q=0:=by
  by_contra hc
  have hm:Q*R≠0:=he ▸ hc
  have ha:(pderiv 2 Q).degreeOf 2≤Q.degreeOf 2-1:=by
   rw[degreeOf_le_iff]
   intro ν hν
   have hh:ν+Finsupp.single 2 1∈Q.support:=by
    rw[mem_support_iff] at hν ⊢
    rw[coeff_pderiv] at hν
    exact left_ne_zero_of_mul hν
   have hx:=le_degreeOf_of_mem_support 2 hh
   simp only[Finsupp.add_apply,Finsupp.single_eq_same] at hx
   omega
  rw[he,degreeOf_mul_eq (left_ne_zero_of_mul hm) (right_ne_zero_of_mul hm)] at ha
  omega
 apply hn
 refine Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr fun ν hν=> ?_)
 by_contra! hx
 let μ:=ν-Finsupp.single 2 1
 have heq:μ+Finsupp.single 2 1=ν:=Finsupp.sub_add_single_one_cancel hx.ne'
 have hv:μ 2+1=ν 2:=by simpa using DFunLike.congr_fun heq 2
 have hlt:=(le_degreeOf_of_mem_support 2 hν).trans_lt h
 have hc:(ν 2:E)≠0:=by
  rw[Ne,CharP.cast_eq_zero_iff E 2130706433]
  exact fun hdv=>hlt.not_ge (Nat.le_of_dvd hx hdv)
 have ha:=coeff_pderiv (i:=2) Q μ
 rw[heq,←Nat.cast_add_one,hv,hd] at ha
 exact mul_ne_zero (mem_support_iff.mp hν) hc (by simpa using ha.symm)
theorem px_big[CharP E 2130706433](hp:Banner.principal φ H)(hn:φ (pderiv 3 H)≠0)
  (ht:Transcendental (base φ 2) (AdjoinRoot.root f))
  (hP:Fundamental φ f P)(hx:∀i,(P.coeff i).degreeOf 2<2130706433):
  rootEval φ f (partialX P)≠0:=by
 intro hz
 obtain⟨Q,hQ⟩:=(hP.vanishes _).mp hz
 have hd:Q.natDegree=0:=by
  by_cases hq:Q=0
  · rw[hq,Polynomial.natDegree_zero]
  have he:(partialX P).natDegree≤P.natDegree:=liftDer_le _ _
  rw[hQ,Polynomial.natDegree_mul hP.prime.ne_zero hq] at he
  omega
 apply hP.prime.ne_zero
 apply vanishes_without_X hp hn ht ((hP.vanishes _).mpr (dvd_refl P))
 intro j
 apply derivative_multiple _ (Q.coeff 0) (hx j)
 rw[←partialX_coeff,hQ]
 have he:=congrArg (fun t=>(P*t).coeff j) (Polynomial.eq_C_of_natDegree_eq_zero hd)
 exact he.trans (Polynomial.coeff_mul_C _ _ _)
theorem degree_flex[CharP E 2130706433]{F:MvPolynomial (Fin 3) (RootBase E f)}
  (hp:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 H)≠0)(hd:Deck.Follows φ H d₀ δ)(hg:H.degreeOf 3=1)
  (hm:f.Monic)(hs:coeffDer δ f=0)
  (hi:Transcendental (base φ 2) (f.coeff i))
  (hτ:∀i:Fin 3,τ (MvPolynomial.X i)=algebraMap Φ (AdjoinRoot f) (first φ i))
  (hF:F≠0∧ ∀Q,τ Q=0↔F∣Q)(hx:H.totalDegree≤64):
  H.totalDegree≤2*F.totalDegree:=by
 obtain⟨P,hP,hu⟩:=fundamental_one hp hf hn hg hm
 have hb:=first_bounds hm hi hτ hF hP
 have ht:=root_transcendental hm hi
 by_contra! hh
 apply hh.not_ge
 have hz:=px_big hp hn ht hP (fun j=>by
  have hv:=(degreeOf_le_totalDegree (P.coeff j) 2).trans (hb j).1
  omega)
 obtain⟨c,hc⟩:=section_separates d₀ hP hz
 have ha:∀j,((expand3 P).coeff j).totalDegree≤F.totalDegree:=by
  intro j
  rw[expand3,Polynomial.coeff_map]
  exact(totalDegree_rename_le _ _).trans (hb j).1
 have hmoving:∀j,((moving d₀ P).coeff j).totalDegree≤F.totalDegree:=by
  intro j
  rw[moving,liftDer_coeff]
  exact(along_total _ _).trans (ha j)
 have hH:H≠0:=fun he=>hn (by rw[he,map_zero,map_zero])
 have hn':0<f.natDegree:=Irreducible.natDegree_pos (Fact.out:Irreducible f)
 have he:(expand3 P).natDegree≤P.natDegree:=Polynomial.natDegree_map_le
 refine elimination_one hp hf hH hm hn' he ((liftDer_le _ _).trans he)
  ha hmoving (Projection.sectionAt c).toRingHom ?_ ?_ ?_ hP.lower hu ?_
   (divides_moving hn hd hs hP)
 · rw[expand3_section];exact hP.prime
 · rwa[expand3_section]
 · rw[expand3_section]
 rw[expand3_map,←rootEval_iff,hP.vanishes]
end Aster71.Plane.BM18
end
-- From LinCost18 in the 71.18 formalization.
noncomputable section
namespace Aster71.Banner.Brunn18
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Polynomial Finset Module Divisor18
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {N l k m i d:ℕ}{f g:Φ[X]}{S T U Q R:Submodule E Φ}
 {V:Submodule E Φ[X]}
open Census Koala73.Geometry Koala73.Loom
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}{a w a' w' b u r:ℕ}
open Plane Plane.BM18 Pool Gauge Deck
variable{x:Fin 4→E}{d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
def flexA(b u a w m:ℕ):=
 max (cutW u w m+1) (u^2*(a+3)+6*b*m-(2+3*((b+1)/2))*u*m)
def flexRaw(b u a w m d j:ℕ):=
 let A:=flexA b u a w m
 let W:=cutW u w m
 (slope b u A W (a+3) (w+3)-m*gain d j A W)^3/(216*volume b u A W^2)
def flex(b u a w m:ℕ):=
 flexRaw b u a w m ((b+1)/2) 2
theorem Limit.flexCost{b u a w m d j r:ℕ}(h:Limit b u d j m a w r)(hu:0<u):
  r≤flexRaw b u a w m d j:=by
 let W:=cutW u w m
 let A:=flexA b u a w m
 have hw:0<W:=lt_of_lt_of_le (by decide:0<1) (le_max_left _ _)
 have ha:W<A:=Nat.lt_of_succ_le (le_max_left _ _)
 have h₁:11*u*W^3<18*u*A*W^2:=by
  rw[pow_succ W 2]
  have hx:=Nat.mul_lt_mul_of_pos_right ha (show 0<11*u*W^2 by positivity)
  have hy:=Nat.mul_le_mul_right (u*A*W^2) (by decide:11≤18)
  nlinarith only[hx,hy]
 have hv:0<volume b u A W:=Nat.sub_pos_of_lt (h₁.trans_le (Nat.le_add_right _ _))
 apply(Nat.le_div_iff_mul_le (show 0<216*volume b u A W^2 by positivity)).mpr
 convert h A W hw ha using 1
 ring
theorem stationaryFlex[CharP E 2130706433][Fact (Irreducible f)]
  (hp:principal φ H)(hf:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(hd:Deck.Follows φ H d₀ δ)
  (hg:H.degreeOf 3=1)
  (hx:MvPolynomial.eval x H=0)(hs:MvPolynomial.eval x (MvPolynomial.pderiv 3 H)≠0)
  (hb:H.totalDegree≤64)(hu:0< idx H)
  (hm:f.Monic)(hz:coeffDer δ f=0)
  (hi:Transcendental (base φ 2) (f.coeff i)):
  rows φ (f^m) a w≤flex H.totalDegree (idx H) a w m:=by
 let τ:=MvPolynomial.aeval (R:=RootBase E f)
  (fun i:Fin 3=>algebraMap Φ (AdjoinRoot f) (first φ i))
 have hτ:∀i,τ (MvPolynomial.X i)=algebraMap Φ (AdjoinRoot f) (first φ i):=
  fun i=>MvPolynomial.aeval_X _ i
 obtain⟨F,hF,he⟩:=principal_one hp hf hn hg hm hi hτ
 have ht:Transcendental E (AdjoinRoot.root f):=
  Transcendental.restrictScalars (algebraMap E (base φ 2)).injective (root_transcendental hm hi)
 have hh:H≠0:=fun h=>hn (by rw[h,map_zero,map_zero])
 have h₀:=wtLast F
 have h₁:=degree_flex hp hf hn hd hg hm hz hi hτ hF hb
 refine Limit.flexCost ?_ hu
 exact limit_rows hp hh hf hx hs ht hτ hF.1 hF.2 (by omega) (by omega)
theorem flex_bound[CharP E 2130706433][Infinite E][CharP Φ 2130706433]
  (hp:principal φ H)(hf:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(hd:Deck.Follows φ H d₀ δ)
  (hg:H.degreeOf 3=1)(hx:MvPolynomial.eval x H=0)
  (hs:MvPolynomial.eval x (MvPolynomial.pderiv 3 H)≠0)
  (hb:1≤H.totalDegree)(hb':H.totalDegree≤64)(hu:0< idx H)
  (ha:w≤a)(hba:H.totalDegree≤a)(huw:idx H≤w)
  (hk:0<k)(hl:l<4000000)(ht:12*H.totalDegree*a<2130706433)
  (hv:V≤roof φ l a w (w+1))
  (hbad:∀P∈V,P≠0→ ¬Gauge.Guarded E δ P k):
  finrank E V≤(l-k)*flex H.totalDegree (idx H) a w (k+1):=by
 letI:Module.Finite E V:=Submodule.finiteDimensional_of_le hv
 have hl' (P) (hP:P∈V):natDegree P≤l:=(mem_palette.mp (hv hP)).1
 by_cases hv':∃P∈V,P≠0
 · obtain⟨P,hP,hz,hdiv⟩:=common hk (show l<2130706433 by omega) hl' hv'
   have hu':=hbad P hP hz
   unfold Guarded at hu'
   push Not at hu'
   obtain⟨f,hf',he,hm,i,hi⟩:=hu'
   obtain⟨hir,hm',_⟩:=good hz hf'
   letI:Fact (Irreducible f):=⟨hir⟩
   have hd':δ (f.coeff i)=0:=by rw[←coeffDer_coeff,he,Polynomial.coeff_zero]
   have ht':Transcendental (base φ 2) (f.coeff i):=fun ha'=>
    hi (constant_of_fixed hp hf hn hd (by omega:H.totalDegree<2130706433)
     (ribbon_total hf hz hf' (hv hP) i) (copies_pos hf') (by nlinarith) ha' hd')
   have ht₂:k<(f^(k+1)).natDegree:=by
    rw[natDegree_pow]
    have h₀:0<f.natDegree:=Irreducible.natDegree_pos hir
    nlinarith
   refine(leader_narrow (Q:=face φ a w) ht₂ hl' (hdiv f hf' hm)
    (fun P hP=>(mem_palette.mp (hv hP)).2)).trans (Nat.mul_le_mul_left _ ?_)
   exact stationaryFlex hp hf hn hd hg hx hs (by omega) hu hm' he ht'
 push Not at hv'
 have hz:V=⊥ := eq_bot_iff.mpr fun P h=>by rw[hv' P h];exact Submodule.zero_mem _
 subst V
 simp
end Aster71.Banner.Brunn18
end
-- From FlyTier18 in the 71.18 formalization.
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Banner.Ledger18
open Finset Module Contact Biv
open scoped Classical
variable{a b c d e l m n r t u w i j:ℕ}
variable{E M:Type} [Field E][AddCommGroup M][Module E M]
 {Q:Submodule E M}{W:ℕ→ Submodule E M}
 {N:ℕ→ℕ→Bool}{L:ℕ→ℕ}{P:ℕ→M→ Prop}
 {xs:List (ℕ×ℕ)}{o:Swell.Tiers}
variable{k:Type} [Field k]{H:Form k}{V:Submodule k (Labels k)}
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {z:Labels k→M}
theorem sieve_stop[Module.Finite k V][Module.Finite E Q]
  (hz:faithful H E z)(hv:V≤physically k l a w d n)
  (hQ:∀h∈V,z h∈Q)(hr:finrank E Q≤b)
  (htest:test o N L b l t=true)
  (hbound:∀i y,N i y=true→ ∀S:Submodule E M,S≤Q →
    (∀h∈S,h≠0→ ¬P i h)→finrank E S≤L i)
  (hend:L t=0)
  (hp:(l+1)*o.cap+(l+1)*columns (a-H.totalDegree) (w-Raw.index H)
   (w-Raw.index H) d (n-Raw.altitude d H)<finrank k V):
  ∃i y,N i y=true∧ ∃h∈fleet E z (layer V H l a w d n y),h∈Q∧h≠0∧P i h:=by
 let W:=fun r=>fleet E z (layer V H l a w d n r)
 have hw:Antitone W:=fun _ _ h=>slower h
 have hle (r:ℕ):W r≤Q:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨h,hh,rfl⟩
  exact hQ h hh.1
 have hfin (r:ℕ):Module.Finite E (W r):=Submodule.finiteDimensional_of_le (hle r)
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at htest
 obtain⟨⟨ht,hpath⟩,hcost⟩:=htest
 by_contra! hbad
 have hc:∀i y,N i y=true→finrank E (W y)≤L i:=
  fun i y h=>hbound i y h _ (hle y) (fun v hv he=>hbad i y h v hv (hle _ hv) he)
 have hi:=(Submodule.finrank_mono (hle 0)).trans hr
 have hsum:=(integrate hfin hw hi hpath hc).2.trans hcost
 rw[Nat.Ico_zero_eq_range] at hsum
 have h₀:∀h∈layer V H l a w d n o.z,Polynomial.C H∣h:=by
  intro h hh
  apply zero_factor hz
  have hrow:finrank E (W o.z)=0:=Nat.eq_zero_of_le_zero (hend ▸ hc _ _ ht)
  have hw₀:=Submodule.finrank_eq_zero.mp hrow
  have hmem:z h∈W o.z:=enters hh
  rwa[hw₀,Submodule.mem_bot] at hmem
 refine hp.not_ge (layer_due hz hv (bill:=fun r=>finrank E (W r)) ?_ h₀ hsum)
 intro r _ m f hf hi
 have hf₀:=hfin r
 have hs:Submodule.span E (Set.range fun j=>z (f j))≤W r:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact enters (hf i)
 have hr:=Submodule.finrank_mono hs
 rwa[finrank_span_eq_card hi,Fintype.card_fin] at hr
end Aster71.Banner.Ledger18
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Swell.Fly18
open Finset Module Biv Contact Census Plane Pool Deck Gauge MvPolynomial Koala73.Geometry Koala73.Loom
open Banner Raw Divisor18 MarkMove18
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
def price(b u a w l i:ℕ):=(l-i)*Brunn18.flex b u a w (i+1)
def test(o:Tiers)(row:Lane18)(b u a w l e p:ℕ):Bool:=
 decide (0<e∧12*b*a<2130706433∧l<4000000∧1≤b∧b≤64∧0<u∧price b u a w l (u*(w+3)/6+6)=0) &&
 Ledger18.test o (Lane18.nodeTest row b u a w l e p)
  (price b u a w l) (Direct18.initial a w b u l) l (u*(w+3)/6+6)
theorem interpolate[CharP E 2130706433]{x:Fin 4→E}(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (S:Axis k)(hlarge:w≤a)(hsmall:w-Raw.index H≤a-H.totalDegree)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hχ:∀i,χ i≤r)(hφ:principal φ (toE H))(hr:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 (toE H))≠0)(hd:Follows φ (toE H) d₀ δ₀)
  (hv:(toE H).totalDegree<2130706433)
  (hg:(toE H).degreeOf 3=1)(hx:eval x (toE H)=0)(hse:eval x (pderiv 3 (toE H))≠0)
  (hcheck:test o row H.totalDegree (Raw.index H) a w l e p=true)
  (hM:Funding H.totalDegree (Raw.index H) a w l m e r t (altitude (131071+D.natDegree) H)
   D.natDegree n o.cap (∑i,μ i) (∑i,χ i) fee):
  ∃i y,Lane18.nodeTest row H.totalDegree (Raw.index H) a w l e p i y=true ∧
   ∃h∈towerSpace φ pin msg (fun i=>m-e*(μ i+t*χ i)) H D (S.swap l) l a w (131071+D.natDegree)
   (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H+t*n) m e+D.natDegree*a) y,
   h∈roof φ l a w (w+1)∧h≠0∧Guarded E δ₀ h i:=by
 have h₁:=MarkMove18.archive_surplus hh hD (S.stable (l:=l)) hf hc hχ hM
 have hne:(toE H)≠0:=base_ne hh.prime.ne_zero
 have h₂:(toE H).totalDegree≤a:=(base_degree _).le.trans hM.bounds.1
 have h₃:idx (toE H)≤w:=(base_index _).le.trans hM.bounds.2.1
 have h₄:w-idx (toE H)≤a-(toE H).totalDegree:=by rw[base_degree,base_index];exact hsmall
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at hcheck
 obtain⟨⟨he,hc',hl,hb,hb',hu,hstop⟩,hcheck⟩:=hcheck
 have hsm':12*(toE H).totalDegree*a<2130706433:=by rwa[base_degree]
 refine Ledger18.sieve_stop (Q:=roof φ l a w (w+1)) (P:=fun i h=>Guarded E δ₀ h i)
  (project_faithful hφ hh) archive_le (fun P hP=>project_cap φ (physically_le (archive_le hP)))
  ?_ hcheck ?_ hstop h₁
 · rw[roof,palette_dim,Angle18.rank_main hφ hne h₂ h₃ hlarge h₄,base_degree,base_index]
   exact le_rfl
 intro i y hnode U hsV hbad
 have hi:0< i:=by
  simp only[Lane18.nodeTest,Bool.and_eq_true,decide_eq_true_eq] at hnode
  exact hnode.1.1.1
 have hflex:=Brunn18.flex_bound hφ hr hn hd hg hx hse
  (by rwa[base_degree]) (by rwa[base_degree]) (by rwa[base_index])
  hlarge h₂ h₃ hi hl hsm' hsV hbad
 rw[base_degree,base_index] at hflex
 exact hflex
end Aster71.Swell.Fly18
end
-- From FlyApply18 in the 71.18 formalization.
noncomputable section
namespace Aster71.Swell
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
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
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
namespace Fly18
open MarkMove18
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
  (hdg:(toE H).degreeOf 3=1)(hhz:row.hazard=1)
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
  hμ IRSProfile.card_index hχ hφ hf hsep hd hb hdg (h.vanishes _ hz) (he _ hz) hp hf₀
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at hp
 refine Direct18.reject (ρ:=ρ) h g hrun ok hφ hf he ht₀ ht hR hd hcost hr hne hg hp.1.1 hp.1.2.2.1 hnode τ.tight ?_
 intro z hz i' j' h1 h2
 have heq:(toE H).degreeOf 3=H.degreeOf 3:=by
  rw[degreeOf,degreeOf,degrees_map_of_injective _ (IsFractionRing.injective ..)]
 rw[heq] at hdg
 exact stair τ (.inl ⟨hhz,by omega⟩) hμ hη hφ hf₀.allowed rfl le_rfl hP hz (hs hz) (he _ hz) h1 h2
variable{χ:I→ℕ}{N:ℕ}{U:ℕ}
def Burn(b u L h n s U r p:ℕ)(row:Lane18):Prop:=
 ∃(a w l m e t:ℕ) (o:Tiers) (fee:Bill),
  test o row b u a w l e p=true ∧
  Funding b u a w l m e r t L h n o.cap s U fee
structure Grant(b u N p:ℕ) (row:Lane18):Prop where
 ok:Lane18.Allowed b u row
 base:Grant18 b u N p 0
 extra:Grant18 b u N (p+1) 0
 hazard:row.hazard=1
 s:b-1≤row.s
 t:u-3+1≤row.t
local notation "activeSites" => clearSet (toE H) jets (hits fam jets H)
theorem solo
    (τ : JetTrace18 ρ fam D S)
    (hh : Raw.Rich fam jets R H N) (g : MidConcrete k fam jets)
    (hφ : principal φ (toE H)) (hf : Fractions φ.toRingHom)
    (hd : Follows φ (toE H) g.d δ₀)
    (hdg : (toE H).degreeOf 3=1)
    (hμ : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hχ : ∀ i,χ i≤r) (hmark : Mark ρ fam χ n)
    (hc₀ : Grant H.totalDegree (Raw.index H) N p row)
    (hp : Burn H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree n (∑ i,μ i) (∑ i,χ i) r p row)
    (hj : j≤1100000000)
    (hh₁ : altitude (131071+D.natDegree) H ≤ j) : False := by
  obtain ⟨a,w,l,m,e,t,o,fee,hcheck,hfund⟩ := hp
  obtain ⟨hok,hc,hc',hz,hb,hu⟩ := hc₀
  have hv := hc'.regular hh.full g.toMidSetup hh.large
  have hs : activeSites ⊆ hits fam jets H := filter_subset ..
  obtain ⟨T,hT,hcard,hmark'⟩ := hmark _ (hs.trans hh.full.inside) _ hv
  have hv' : 0+1000000*(p+4)<T.card :=
    (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (show p+4<p+1+4 by omega) (by decide : 0<1000000)) 0).trans_le hcard
  have ht := hc.large.trans_lt hv'
  have h' := hh.full.restrict (hT.trans hs) (card_pos.mp (lt_trans (by decide) ht))
  have hR : ShortEq k (toE H) :=
    (polyBox_map (E:=E) (altitude_iff.mp hh₁)).short hj ((base_degree H).le.trans hh.full.small)
  have he : ∀ z∈T,eval (jets z) (pderiv 3 (toE H))≠0 :=
    fun _ hz => (mem_filter.mp (hT hz)).2
  have h₃ : pderiv 3 (pderiv 3 (toE H))=0 :=
    pderiv_eq_zero_of_degreeOf_eq_zero (by have := degreeOf_pderiv_le_sub_one 3 (toE H);omega)
  have hw : WeightCap Fin.val (Raw.index H) (toE H) := Finset.sup_le_iff.mp h'.index.le
  have hl : Law (toE H) 3 H.totalDegree (Raw.index H) := ⟨h'.degree.le,hw,fun i _ => by omega⟩
  have hrun : Runs18 (toE H) g.d jets T row.s row.t :=
    Runs18.linear (g.jets_at h'.inside) h'.vanishes he hl (hok.positive.trans hok.spacing) hb hu h₃
  rw [zero_add] at hv'
  exact forbid τ hh.toAtom h' g hR hφ hf (hT.trans hs) he ((by decide : 1<10000000000000000).trans ht)
    (hc.smooth.trans_lt (by rwa [zero_add])) hd hrun hdg hz hok (by exact_mod_cast hv')
    hcheck hμ hχ hmark' hfund
end Fly18
end Aster71.Swell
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
namespace Aster71.Contact
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Disc18 High19 BoxTiny19 Koala73.Pivot7101
open Swell Swell.MarkMove18 Banner Plane Deck
open scoped Classical Pointwise


namespace BoxFlight19
variable {a b d e h i j k l m n p q r s u v w x y N U L W : ℕ} {z : Rule} {row : Lane18}

def Flying (d b u N L h n s U r : ℕ) : Prop :=
  if d=0 then ∃ (p : ℕ) (row : Lane18), Fly18.Grant b u N p row ∧ Fly18.Burn b u L h n s U r p row
  else if d=3 then Plan b u N L h n s U r else Plain d b u N L h n s U r

def Window (d b u N r i j m n : ℕ) (z : Rule) : Prop :=
  Range b i j m n z (fun L h x s U => Flying d b u N L h x s U r)

def check (d b u r i j m n p : ℕ) (row : Lane18) (z : Rule) (pack : Bundle) : Bool :=
  if d=0 then
    Fly18.test pack.o row b u pack.v.a pack.v.w pack.v.l pack.v.e p &&
      pack.v.nEE9 b u i j m n r pack.o.cap z
  else pack.stamped19 d b u r i j m n p row z

theorem buy {m₀ : ℕ} (h : Info d b u N m₀ p row) (pack : Bundle)
    (ht : check d b u r i j m n p row z pack=true) : Window d b u N r i j m n z := by
  intro L h₀ x s U hf hh hl hr hm hn hd hg
  by_cases hq : d=0
  · subst d
    rw [check,if_pos rfl,nEH4,Bool.and_eq_true] at ht
    have hv := DeckRow.funded ht.2 hf hh hl hr hm hn hd hg
    obtain ⟨ok,h₁,h₂,he⟩ := h
    simp only [show ¬0=3 by decide,show ¬0=2 by decide,ite_false] at he
    obtain ⟨rfl,-,-,hz,hs,ht'⟩ := he
    rw [Flying,if_pos rfl]
    exact ⟨p,row,⟨ok,h₁,h₂,hz,hs,ht'⟩,⟨_,_,_,_,_,_,_,_,ht.1,hv⟩⟩
  rw [Flying,if_neg hq]
  rw [check,if_neg hq,stamped19_eq] at ht
  exact h.paid pack ht _ _ _ _ _ hf hh hl hr hm hn hd hg

theorem Window.joinL (h₁ : Window d b u N r i k m n z) (h₂ : Window d b u N r (k+1) j m n z) :
    Window d b u N r i j m n z := by
  intro L h x s U hf hh hl hr hm hn hd hg
  by_cases h₀ : L≤k
  · exact h₁ L h x s U hf hh hl h₀ hm hn hd hg
  exact h₂ L h x s U hf hh (by omega) hr hm hn hd hg

theorem Window.joinN (h₁ : Window d b u N r i j m k z) (h₂ : Window d b u N r i j (k+1) n z) :
    Window d b u N r i j m n z := by
  intro L h x s U hf hh hl hr hm hn hd hg
  by_cases h₀ : x≤k
  · exact h₁ L h x s U hf hh hl hr hm h₀ hd hg
  exact h₂ L h x s U hf hh hl hr (by omega) hn hd hg

def Stock {k : Type} [Field k] (ρ : K →+* k) (fam : Family) (d b u W L h s : ℕ) : Prop :=
  ∃ (r n : ℕ) (χ : I → ℕ), (∀ i, χ i ≤ r) ∧ Mark ρ fam χ n ∧
    Flying d b u W L h n s (∑ i, χ i) r

def Low (d b u W i j : ℕ) : Prop :=
  ∀ (k E : Type) [Field k] [Field E] [Algebra (Polynomial k) E]
    [IsFractionRing (Polynomial k) E] [Infinite E] [CharP k 2130706433] [CharP E 2130706433]
    (ρ : K →+* k) (fam : Family) (F H : Form k) (h : ℕ) (μ : I → ℕ),
    Atom F H → Fits fam 132178 → H.totalDegree=b → Raw.index H=u →
    (∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i)) →
    924 ≤ h → h ≤ 1107 → i ≤ altitude (131071+h) H → altitude (131071+h) H ≤ j →
    Stock ρ fam d b u W (altitude (131071+h) H) h (∑ i, μ i)



theorem Low.glue (hl : Low d b u W i L) (hr : Low d b u W (L+1) j) : Low d b u W i j := by
  intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hu hm hs ht hi hj
  by_cases he : altitude (131071+h) H ≤ L
  · exact hl k E ρ fam F H h μ ha fit hb hu hm hs ht hi he
  exact hr k E ρ fam F H h μ ha fit hb hu hm hs ht (by omega) hj

theorem naked (p : Window d b u W 0 i j 0 0 ⟨1,0,0,262144*(b+u),0,0⟩) :
    Low d b u W i j := by
  intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hu hm hs ht hi hj
  have hsum : ∑ r, μ r ≤ 262144*(b+u) := by
    calc
      _ ≤ ∑ _r : I, (b+u) := sum_le_sum fun r _ =>
        (contact_bound ha (hm r).divides).trans (by omega)
      _ = _ := by rw [sum_const,card_univ,IRSProfile.card_index,smul_eq_mul]
  refine ⟨0,0,fun _ => 0,fun _ => le_rfl,unmarked ρ fam,?_⟩
  apply p _ _ _ _ _ hs ht hi hj le_rfl le_rfl
  · rw [←hb]
    exact altitude_degree _ ha.prime.ne_zero
  simp [Rule.Holds,hsum]

structure Enough (b u W i j : ℕ) : Prop where
  linear : Low 0 b u W i j
  guard : 6≤u → Low 2 b u W i j
  fast : 6≤u → Low 3 b u W i j

theorem conclude (hb : 8≤b) (hb' : b≤39) (hu : u≤8)
    (cost : BoxMotion19.High b u (1000000000000*q) j)
    (low : Enough b u (1000000000000*q) (131995*b) j) :
    naa5 b u q := by
  intro k E _ _ _ _ _ _ _ _ ρ fam F H T ha ht g hH fit chord he he'
  subst b u
  by_contra! hn
  obtain ⟨_,_,_,_,_,ch,h₁,h₂⟩ := chord
  obtain ⟨D,S,τ⟩ := na2a ρ ch h₁ h₂
  have hsub : T ⊆ hits fam (fieldJet E ρ fam) H :=
    fun z hz => mem_filter.mpr ⟨ht.inside hz, ht.vanishes z hz⟩
  have hr : Raw.Rich fam (fieldJet E ρ fam) F H (1000000000000*q) :=
    ⟨ha,⟨⟨ht.toTypeCap,filter_subset ..,ht.nonempty.mono hsub,
      fun _ hz => (mem_filter.mp hz).2⟩,ht.active,ht.small⟩,hn.trans_le (card_le_card hsub)⟩
  obtain ⟨s,hs⟩ := cost.high
  have hj : altitude (131071+D.natDegree) H ≤ j :=
    (altitude_mono (by have := τ.tight;omega : 131071+D.natDegree ≤ 132178) H).trans
    (Nat.le_of_lt_succ (High19.upper ha ht g hH fit hn cost.tall hs))
  have hi := (Nat.mul_le_mul_right H.totalDegree
    (show 131995≤131071+D.natDegree by have := τ.floor;omega)).trans
    (altitude_degree _ ha.prime.ne_zero)
  choose μ hm using fun i => precision_exists ha (grid ρ i) (word ρ fam i)
  have useLow {d : ℕ}
      (hh : Low d H.totalDegree (Raw.index H) (1000000000000*q) (131995*H.totalDegree) j) :=
    hh k E ρ fam F H D.natDegree μ ha fit rfl rfl hm τ.floor τ.tight hi hj
  obtain ⟨Φ,hΦ,hEΦ,φ,hφ,hf⟩ := Swell.field (E:=E) hr.full.prime
  obtain ⟨δ₀,hd⟩ := has_shift hφ hf g.d
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  let P := MvPolynomial.map (algebraMap (Polynomial k) E) H
  have hw : width P ≤ Raw.index H := (width_bound _).trans hr.full.index.le
  have hdeg : 3*P.degreeOf 3 ≤ Raw.index H := by
    rw [mul_comm]
    rw [← Nat.le_div_iff_mul_le (by decide : 0<3)]
    refine degreeOf_le_iff.mpr fun x hx => ?_
    have hc : WeightCap Fin.val (Raw.index H) P := Finset.sup_le_iff.mp hr.full.index.le
    have h₀ : Contact.ord x ≤ Raw.index H := hc x hx
    rw [Contact.ord_eq] at h₀
    omega
  by_cases h₀ : P.degreeOf 3≤1

  · have h₃ : 3 ∈ P.vars := hr.full.active
    have hh : P.degreeOf 3 = 1 := le_antisymm h₀ (Nat.one_le_iff_ne_zero.mpr
      (mem_vars_iff_degreeOf_ne_zero.mp h₃))
    obtain ⟨r,n,χ,hχ,hmk,hs⟩ := useLow low.linear
    rw [Flying,if_pos rfl] at hs
    obtain ⟨p,row,hgrant,hburn⟩ := hs
    exact Fly18.solo τ hr g hφ hf hd hh hm hχ hmk hgrant hburn cost.bound hj
  have h₂ : P.degreeOf 3=2 := by omega
  obtain ⟨hG,hno⟩ := Aster71.Swell.Flux18.screening hr.full h₂
  rcases Padded18.run_or_guard hr.full g hφ hf hd h₂ hb' with hrun|hguard
  · obtain ⟨r,n,χ,hχ,hmk,hs⟩ := useLow (low.fast (by omega))
    exact solo_visible τ hr g hφ hf hd h₂ hb hb' (by omega) hG hno hrun
      hm hχ hmk hs cost.bound hj
  obtain ⟨r,n,χ,hχ,hmk,hs⟩ := useLow (low.guard (by omega))
  exact plain_solo (d:=2) τ hr g hφ hf hd (by change P.degreeOf 3 ≤ 5;omega) hw
    (.inr ⟨by decide,hguard⟩) hm hχ hmk hs cost.bound hj

end BoxFlight19
end Aster71.Contact
end
end
section
-- The quadratic speed lemma here uses the unconditional v=1 case of QuickBound18.quick.
/-! A bounded criterion for a fast quadratic motion or two independent vectors. -/
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck Gauge Pool MvPolynomial Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ} {H G A B C₀ Δ P Q U V W:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E} {δ:Derivation ℤ Φ Φ}
 {a b c i j m n t u:ℕ} {x y z w:Φ}
local notation "pd" => MvPolynomial.pderiv
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
namespace Flux18
variable {F J K L M N:MvPolynomial Coord E}
local notation "Script" => MvPolynomial Coord E
local notation "Z" => base φ 2
theorem nB5v [CharP E 2130706433] [CharP Φ 2130706433]
  (hp:Banner.principal φ H) (hφ:Fractions φ.toRingHom)
  (hH:φ (pd 3 H)≠0) (hd:H.degreeOf 3=2)
  (hb:H.totalDegree≤b) (hl:8≤b) (hh:b≤39)
  (hw:WeightCap Fin.val u H) (hs:6≤u)
  (hf:Flow φ d₀ δ) (hz:δ z=0) (ht:Transcendental Z z)
  (hx:axis φ 2∈IntermediateField.adjoin Z {z})
  (hr:Ribbon φ (fun _=>1) z m t) (hm:0<m) (ht₀:12*b*t<2130706433):
  ∃R V,Quick d₀ H R V (2*b-4) (2*u-9):=by
 obtain⟨c,_,hc⟩:=Slope18.affine_cost hp (Slope18.affine_integral hf ht hz hx)
 rw[hd] at hc
 have ha:active (pd 3 (pd 3 H)) 1:=by
  have cap:WeightCap (Slope18.scale (c+3)) ((c+3)*2) H:=cap_equiv.mp hc
  have cap₀:WeightCap (Slope18.scale (c+3)) 0 (pd 3 (pd 3 H)):=
   ((cap.pd 3).pd 3).mono (by simp[Slope18.scale];omega)
  intro i hi
  obtain⟨ν,hν,hi⟩:=(mem_vars_iff_mem_support i).mp hi
  have hv:=cap₀ ν hν
  rw[Slope18.scale_eq] at hv
  have hi':=Finsupp.mem_support_iff.mp hi
  by_contra hg
  have:i=2∨i=3:=by omega
  rcases this with rfl|rfl
  · omega
  rw[add_mul] at hv
  omega
 have hv:=quick hp hφ hH hd (second_ne_zero hd) ha hb hl hh hw (by omega) hf hz ht hx hr hm ht₀
  (v:=1) (.inl rfl)
 rwa[show 2*u-8-1=2*u-9 by omega] at hv
theorem nB5x [CharP E 2130706433] [CharP Φ 2130706433]
  (hp:Banner.principal φ H) (hφ:Fractions φ.toRingHom)
  (hn:φ (pd 3 H)≠0) (hd:Follows φ H d₀ δ) (hdeg:H.degreeOf 3=2)
  (hb:H.totalDegree≤b) (hl:8≤b) (hh:b≤39)
  (hw:WeightCap Fin.val u H) (hs:6≤u):
  (∃R V,Quick d₀ H R V (2*b-4) (2*u-9))∨BoundedDouble φ δ b:=by
 by_cases hq:∃R V,Quick d₀ H R V (2*b-4) (2*u-9)
 · exact .inl hq
 right
 intro z m t hz ht hr hm ht₀
 obtain⟨D,hD,hf⟩:=has_flow hd hn
 refine⟨fun i=>if i=0 then axis φ 2 else 1,linearIndependent_fin2.mpr ?_⟩
 simp only[one_ne_zero,↓reduceIte]
 refine⟨one_ne_zero,fun a ha=>hq (nB5v hp hφ hn hdeg hb hl hh hw hs hD (hf _ hz) ht ?_ hr hm ht₀)⟩
 rw[←ha,Algebra.smul_def,mul_one]
 exact a.property
end Flux18
end Aster71.Plane
end
/-! A weighted guard obtained from the two independent vectors alternative. -/
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck Gauge Pool MvPolynomial Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ} {H G A B C₀ Δ P Q U V W:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E} {δ:Derivation ℤ Φ Φ}
 {a b c i j m n t u:ℕ} {x y z w:Φ}
local notation "pd" => MvPolynomial.pderiv
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
namespace Flux18
variable {F J K L M N:MvPolynomial Coord E}
local notation "Script" => MvPolynomial Coord E
local notation "Z" => base φ 2
variable {r k l p:ℕ} {h:Polynomial Φ}
theorem nB5y [CharP E 2130706433] [CharP Φ 2130706433]
  (hp:Banner.principal φ H) (hφ:Fractions φ.toRingHom)
  (hn:φ (pd 3 H)≠0) (hd:Follows φ H d₀ δ) (hdeg:H.degreeOf 3=2)
  (hb:H.totalDegree≤b) (hl:8≤b) (hh:b≤39)
  (hw:WeightCap Fin.val u H) (hs:6≤u):
  (∃R V,Quick d₀ H R V (2*b-4) (2*u-9))∨Safe φ δ (Banner.width H):=
 (nB5x hp hφ hn hd hdeg hb hl hh hw hs).imp_right
  (BoundedDouble.guard hp hφ hn hd hb hh)
end Flux18
end Aster71.Plane
end
/-! Pad only the speedSix19 upper bounds. The screening budget and all
coefficient counts use the actual b and u. -/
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
 {μ:I→ℕ} {J:Finset I}
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
 [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
 [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Lane18
variable {I₀:Finset K} {row:Lane18} {loss:ℕ} {o:Tiers}
open Deck
namespace Padded18
variable {δ₀:Derivation ℤ Φ Φ}
 {P:MvPolynomial Coord E} {J₀:K→ Coord→E}
local notation "G₂" => pderiv 3 (pderiv 3 P)
local notation "screen" => visible P G₂ J₀ I₀
theorem nz8d
  (hp:Full fam J₀ P b u I₀) (g:MidConcrete k fam J₀)
  (hφ:principal φ P) (hf:Fractions φ.toRingHom)
  (hd:Follows φ P g.d δ₀) (hdg:P.degreeOf 3=2)
  (hh:b≤39):
  Runs18 P g.d J₀ screen (2*max b 8-4) (2*max u 6-9)∨Plane.Flux18.Safe φ δ₀ (width P):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hn:φ (pderiv 3 P)≠0:=fun h=>
  partial_out hp.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h))
 have hw:WeightCap Fin.val u P:=Finset.sup_le_iff.mp hp.index.le
 rcases Plane.Flux18.nB5y hφ hf hn hd hdg (b:=max b 8)
   (u:=max u 6) (hp.degree.le.trans (le_max_left ..)) (le_max_right ..) (by omega)
   (hw.mono (le_max_left ..)) (le_max_right ..) with ⟨R,V,hq⟩|h
 · have hs:screen⊆I₀:=(filter_subset _ _).trans (filter_subset _ _)
   exact .inl (Runs18.fast (g.jets_at (hs.trans hp.inside)) (fun z hz=>hp.vanishes z (hs hz))
    (fun _ hz=>(mem_filter.mp (mem_filter.mp hz).1).2) hq (fun _ hz=>(mem_filter.mp hz).2))
 exact .inr h
end Padded18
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
namespace MarkMove18
open BMSmall18
open Deck
variable {δ₀:Derivation ℤ Φ Φ}
def nc0w (b u N L h n s U r:ℕ):Prop:=
 ∃(m₀ p:ℕ) (row:Lane18),720*m₀+Angular18.screenRate b u≤720*N ∧
  Lane18.Allowed b u row∧Grant18 b u m₀ p 0∧Grant18 b u m₀ (p+1) 0 ∧
  Burn b u L h n s U r p row∧row.hazard=2∧row.q=u ∧
  row.s=2*max b 8-4∧row.t=2*max u 6-9
variable {G:MvPolynomial Coord E} {χ:I→ℕ} {N:ℕ}
local notation "screen" => visible (toE H) G jets (hits fam jets H)
theorem nB36
  (τ:JetTrace18 ρ fam D S)
  (hh:Raw.Rich fam jets R H N) (g:MidConcrete k fam jets)
  (hφ:principal φ (toE H)) (hf:Fractions φ.toRingHom)
  (hd:Follows φ (toE H) g.d δ₀)
  (hdg:(toE H).degreeOf 3=2)
  (hbl:8≤H.totalDegree) (hbh:H.totalDegree≤39) (hu:0<Raw.index H)
  (hG:G∈flat.frame E (H.totalDegree-2) (Raw.index H-6)) (hno:¬ (toE H)∣G)
  (hrun:Runs18 (toE H) g.d jets screen (2*max H.totalDegree 8-4) (2*max (Raw.index H) 6-9))
  (hμ:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hχ:∀i,χ i≤r) (hmark:Mark ρ fam χ n)
  (hplans:nc0w H.totalDegree (Raw.index H) N (altitude (131071+D.natDegree) H)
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
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 7500000
set_option maxRecDepth 34000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Disc18 High19 BoxTiny19 Koala73.Pivot7101
open Swell Swell.MarkMove18 Banner Plane Deck
open scoped Classical Pointwise


namespace BoxSix19
open Swell.MarkMove18
variable {a b d e h i j k l m n p q r s u v w x y N U L W : ℕ} {z : Rule} {row : Lane18}

def Flying (d b u N L h n s U r : ℕ) : Prop :=
  if d=0 then ∃ (p : ℕ) (row : Lane18), Fly18.Grant b u N p row ∧ Fly18.Burn b u L h n s U r p row
  else if d=3 then nc0w b u N L h n s U r else Plain d b u N L h n s U r

def Window (d b u N r i j m n : ℕ) (z : Rule) : Prop :=
  Range b i j m n z (fun L h x s U => Flying d b u N L h x s U r)

def check (d b u r i j m n p : ℕ) (row : Lane18) (z : Rule) (pack : Bundle) : Bool :=
  if d=0 then
    Fly18.test pack.o row b u pack.v.a pack.v.w pack.v.l pack.v.e p &&
      pack.v.nEE9 b u i j m n r pack.o.cap z
  else pack.stamped19 d b u r i j m n p row z

structure InfoSix19 (d b u N m₀ p : ℕ) (row : Lane18) : Prop where
  ok : Lane18.Allowed b u row
  grant : Grant18 b u m₀ p 0
  grant' : Grant18 b u m₀ (p+1) 0
  fields : if d=3 then
      720*m₀+Angular18.screenRate b u≤720*N ∧
      row.hazard=2 ∧ row.q=u ∧ row.s=2*max b 8-4 ∧ row.t=2*max u 6-9
    else m₀=N ∧ row.q=(if d=0 then min u 6 else u) ∧ row.mult=(if d=0 then 1 else 2) ∧
      row.hazard=(if d=2 then 2 else 1) ∧
      (if d=2 then 2*(b-1) else b-1)≤row.s ∧ (if d=2 then 2*(u-3)+1 else u-3+1)≤row.t

theorem buy {m₀ : ℕ} (h : InfoSix19 d b u N m₀ p row) (pack : Bundle)
    (ht : check d b u r i j m n p row z pack=true) : Window d b u N r i j m n z := by
  intro L h₀ x s U hf hh hl hr hm hn hd hg
  by_cases hq : d=0
  · subst d
    rw [check,if_pos rfl,nEH4,Bool.and_eq_true] at ht
    have hv := DeckRow.funded ht.2 hf hh hl hr hm hn hd hg
    obtain ⟨ok,h₁,h₂,he⟩ := h
    simp only [show ¬0=3 by decide,show ¬0=2 by decide,ite_false] at he
    obtain ⟨rfl,-,-,hz,hs,ht'⟩ := he
    rw [Flying,if_pos rfl]
    exact ⟨p,row,⟨ok,h₁,h₂,hz,hs,ht'⟩,⟨_,_,_,_,_,_,_,_,ht.1,hv⟩⟩
  rw [Flying,if_neg hq]
  rw [check,if_neg hq,stamped19_eq] at ht
  obtain ⟨ok,h₁,h₂,he⟩ := h
  rw [Bundle.check,Bool.and_eq_true] at ht
  have hv := DeckRow.funded ht.2 hf hh hl hr hm hn hd hg
  by_cases hq : d=3
  · simp only [hq,ite_true] at he ht ⊢
    exact ⟨m₀,p,row,he.1,ok,h₁,h₂,⟨_,_,_,_,_,_,_,_,ht.1,hv⟩,he.2⟩
  simp only [hq,ite_false] at he ht ⊢
  obtain ⟨rfl,he⟩ := he
  exact ⟨p,row,ok,h₁,h₂,⟨_,_,_,_,_,_,_,_,ht.1,hv⟩,he⟩


theorem Window.joinL (h₁ : Window d b u N r i k m n z) (h₂ : Window d b u N r (k+1) j m n z) :
    Window d b u N r i j m n z := by
  intro L h x s U hf hh hl hr hm hn hd hg
  by_cases h₀ : L≤k
  · exact h₁ L h x s U hf hh hl h₀ hm hn hd hg
  exact h₂ L h x s U hf hh (by omega) hr hm hn hd hg

theorem Window.joinN (h₁ : Window d b u N r i j m k z) (h₂ : Window d b u N r i j (k+1) n z) :
    Window d b u N r i j m n z := by
  intro L h x s U hf hh hl hr hm hn hd hg
  by_cases h₀ : x≤k
  · exact h₁ L h x s U hf hh hl hr hm h₀ hd hg
  exact h₂ L h x s U hf hh hl hr (by omega) hn hd hg

def Stock {k : Type} [Field k] (ρ : K →+* k) (fam : Family) (d b u W L h s : ℕ) : Prop :=
  ∃ (r n : ℕ) (χ : I → ℕ), (∀ i, χ i ≤ r) ∧ Mark ρ fam χ n ∧
    Flying d b u W L h n s (∑ i, χ i) r

def Low (d b u W i j : ℕ) : Prop :=
  ∀ (k E : Type) [Field k] [Field E] [Algebra (Polynomial k) E]
    [IsFractionRing (Polynomial k) E] [Infinite E] [CharP k 2130706433] [CharP E 2130706433]
    (ρ : K →+* k) (fam : Family) (F H : Form k) (h : ℕ) (μ : I → ℕ),
    Atom F H → Fits fam 132178 → H.totalDegree=b → Raw.index H=u →
    (if d=0 then (MvPolynomial.map (σ:=Fin 4) (algebraMap (Polynomial k) E) H).degreeOf 3 ≤ 1 else (MvPolynomial.map (σ:=Fin 4) (algebraMap (Polynomial k) E) H).degreeOf 3 = 2) →
    (∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i)) →
    924 ≤ h → h ≤ 1107 → i ≤ altitude (131071+h) H → altitude (131071+h) H ≤ j →
    Stock ρ fam d b u W (altitude (131071+h) H) h (∑ i, μ i)



theorem Low.glue (hl : Low d b u W i L) (hr : Low d b u W (L+1) j) : Low d b u W i j := by
  intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hu hdeg hm hs ht hi hj
  by_cases he : altitude (131071+h) H ≤ L
  · exact hl k E ρ fam F H h μ ha fit hb hu hdeg hm hs ht hi he
  exact hr k E ρ fam F H h μ ha fit hb hu hdeg hm hs ht (by omega) hj

theorem naked (p : Window d b u W 0 i j 0 0 ⟨1,0,0,262144*(b+u),0,0⟩) :
    Low d b u W i j := by
  intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hu hdeg hm hs ht hi hj
  have hsum : ∑ r, μ r ≤ 262144*(b+u) := by
    calc
      _ ≤ ∑ _r : I, (b+u) := sum_le_sum fun r _ =>
        (contact_bound ha (hm r).divides).trans (by omega)
      _ = _ := by rw [sum_const,card_univ,IRSProfile.card_index,smul_eq_mul]
  refine ⟨0,0,fun _ => 0,fun _ => le_rfl,unmarked ρ fam,?_⟩
  apply p _ _ _ _ _ hs ht hi hj le_rfl le_rfl
  · rw [←hb]
    exact altitude_degree _ ha.prime.ne_zero
  simp [Rule.Holds,hsum]

structure Enough (b u W i j : ℕ) : Prop where
  linear : Low 0 b u W i j
  guard : 6≤u → Low 2 b u W i j
  fast : 6≤u → Low 3 b u W i j

theorem conclude (hb : 8≤b) (hb' : b≤39) (hu : u≤8)
    (cost : BoxMotion19.High b u (1000000000000*q) j)
    (low : Enough b u (1000000000000*q) (131995*b) j) :
    naa5 b u q := by
  intro k E _ _ _ _ _ _ _ _ ρ fam F H T ha ht g hH fit chord he he'
  subst b u
  by_contra! hn
  obtain ⟨_,_,_,_,_,ch,h₁,h₂⟩ := chord
  obtain ⟨D,S,τ⟩ := na2a ρ ch h₁ h₂
  have hsub : T ⊆ hits fam (fieldJet E ρ fam) H :=
    fun z hz => mem_filter.mpr ⟨ht.inside hz, ht.vanishes z hz⟩
  have hr : Raw.Rich fam (fieldJet E ρ fam) F H (1000000000000*q) :=
    ⟨ha,⟨⟨ht.toTypeCap,filter_subset ..,ht.nonempty.mono hsub,
      fun _ hz => (mem_filter.mp hz).2⟩,ht.active,ht.small⟩,hn.trans_le (card_le_card hsub)⟩
  obtain ⟨s,hs⟩ := cost.high
  have hj : altitude (131071+D.natDegree) H ≤ j :=
    (altitude_mono (by have := τ.tight;omega : 131071+D.natDegree ≤ 132178) H).trans
    (Nat.le_of_lt_succ (High19.upper ha ht g hH fit hn cost.tall hs))
  have hi := (Nat.mul_le_mul_right H.totalDegree
    (show 131995≤131071+D.natDegree by have := τ.floor;omega)).trans
    (altitude_degree _ ha.prime.ne_zero)
  choose μ hm using fun i => precision_exists ha (grid ρ i) (word ρ fam i)
  have useLow {d : ℕ}
      (hh : Low d H.totalDegree (Raw.index H) (1000000000000*q) (131995*H.totalDegree) j)
      (hdeg : (if d=0 then (MvPolynomial.map (σ:=Fin 4) (algebraMap (Polynomial k) E) H).degreeOf 3 ≤ 1 else (MvPolynomial.map (σ:=Fin 4) (algebraMap (Polynomial k) E) H).degreeOf 3 = 2)) :=
    hh k E ρ fam F H D.natDegree μ ha fit rfl rfl hdeg hm τ.floor τ.tight hi hj
  obtain ⟨Φ,hΦ,hEΦ,φ,hφ,hf⟩ := Swell.field (E:=E) hr.full.prime
  obtain ⟨δ₀,hd⟩ := has_shift hφ hf g.d
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  let P := MvPolynomial.map (algebraMap (Polynomial k) E) H
  have hw : width P ≤ Raw.index H := (width_bound _).trans hr.full.index.le
  have hdeg : 3*P.degreeOf 3 ≤ Raw.index H := by
    rw [mul_comm]
    rw [← Nat.le_div_iff_mul_le (by decide : 0<3)]
    refine degreeOf_le_iff.mpr fun x hx => ?_
    have hc : WeightCap Fin.val (Raw.index H) P := Finset.sup_le_iff.mp hr.full.index.le
    have h₀ : Contact.ord x ≤ Raw.index H := hc x hx
    rw [Contact.ord_eq] at h₀
    omega
  by_cases h₀ : P.degreeOf 3≤1

  · have h₃ : 3 ∈ P.vars := hr.full.active
    have hh : P.degreeOf 3 = 1 := le_antisymm h₀ (Nat.one_le_iff_ne_zero.mpr
      (mem_vars_iff_degreeOf_ne_zero.mp h₃))
    obtain ⟨r,n,χ,hχ,hmk,hs⟩ := useLow low.linear h₀
    rw [Flying,if_pos rfl] at hs
    obtain ⟨p,row,hgrant,hburn⟩ := hs
    exact Fly18.solo τ hr g hφ hf hd hh hm hχ hmk hgrant hburn cost.bound hj
  have h₂ : P.degreeOf 3=2 := by omega
  obtain ⟨hG,hno⟩ := Aster71.Swell.Flux18.screening hr.full h₂
  rcases Padded18.nz8d hr.full g hφ hf hd h₂ hb' with hrun|hguard
  · obtain ⟨r,n,χ,hχ,hmk,hs⟩ := useLow (low.fast (by omega)) h₂
    exact nB36 τ hr g hφ hf hd h₂ hb hb' (by omega) hG hno hrun
      hm hχ hmk hs cost.bound hj
  obtain ⟨r,n,χ,hχ,hmk,hs⟩ := useLow (low.guard (by omega)) h₂
  exact plain_solo (d:=2) τ hr g hφ hf hd (by change P.degreeOf 3 ≤ 5;omega) hw
    (.inr ⟨by decide,hguard⟩) hm hχ hmk hs cost.bound hj

end BoxSix19
end Aster71.Contact
end
end
section
/-! Common-label slant estimate with the three-axis degree cut.
The ledger proof follows EightWindow18, MoveInterpolate18, MoveApply18,
and MovePlan18. The slant bound is from SlideMotion19 / SlideSelect19. -/
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
noncomputable section
namespace Aster71.Swell.SailLedger19
open Contact Banner
variable {b u g p i j:ℕ} {row:Lane18}
def test (o:Tiers) (row:Lane18) (b u a w l e p:ℕ):Bool:=
 decide (0<e∧12*b*a<2130706433∧l<4000000) &&
 Ledger18.test o (Slide19.nodeTest19 row b u a w l e p)
  (fun k=>(l-k)*Brunn18.degreeCut b u a w (k+1))
  (Direct18.initial a w b u l) l (Angular18.last 6 row.q u w)
end Aster71.Swell.SailLedger19
end
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Swell.MarkMove18
open Finset Module Biv Contact Census Plane Pool Deck Gauge MvPolynomial Koala73.Geometry Koala73.Loom
open Banner Raw Divisor18 SailLedger19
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
variable {χ:ι→ℕ} {r t:ℕ} {fee:Bill}
theorem sail_interpolate {x:Fin 4→E} (hh:Raw.Atom R H) (hD:0<D.natDegree)
  (S:Axis k) (hlarge:w≤a) (hsmall:w-Raw.index H≤a-H.totalDegree)
  (hf:∀i,Precision (pin i) (msg i) H (μ i)) (hc:Fintype.card ι=262144)
  (hχ:∀i,χ i≤r) (hφ:principal φ (toE H)) (hr:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 (toE H))≠0) (hd:Follows φ (toE H) d₀ δ₀)
  (hv:(toE H).totalDegree<2130706433)
  (hg:(toE H).degreeOf 3=2) (hx:eval x (toE H)=0) (hse:eval x (pderiv 3 (toE H))≠0)
  (hb:8≤H.totalDegree) (hb':H.totalDegree≤39) (hu:0<Raw.index H)
  (hQ:width (toE H)≤row.q) (hcheck:test o row H.totalDegree (Raw.index H) a w l e p=true)
  (hM:Funding H.totalDegree (Raw.index H) a w l m e r t (altitude (131071+D.natDegree) H)
   D.natDegree n o.cap (∑i,μ i) (∑i,χ i) fee):
  ∃i y,Slide19.nodeTest19 row H.totalDegree (Raw.index H) a w l e p i y=true ∧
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
 have htest:Slide19.nodeTest19 row H.totalDegree (Raw.index H) a w l e p
   (Angular18.last 6 row.q (Raw.index H) w) o.z=true:=by
  have htest:=hcheck
  simp only[Ledger18.test,Bool.and_eq_true] at htest
  exact htest.1.1
 have hpos:0<Angular18.last 6 row.q (Raw.index H) w:=by
  simp only[Slide19.nodeTest19,Bool.and_eq_true,decide_eq_true_eq] at htest
  exact htest.1.1
 refine Flux18.trimmed (P:=fun i h=>Guarded E δ₀ h i)
  ?_ hcheck ?_ ?_ h₁
 · rw[roof,palette_dim,Angle18.rank_main hφ hne h₂ h₃ hlarge h₄,base_degree,base_index]
   exact le_rfl
 · intro i y hnode S hs hbad
   have hi:0< i:=by
    simp only[Slide19.nodeTest19,Bool.and_eq_true,decide_eq_true_eq] at hnode
    exact hnode.1.1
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
open SailLedger19
open Deck
variable {δ₀:Derivation ℤ Φ Φ}
theorem sail_forbid {χ:I→ℕ} {fee:Bill}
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
  (hdg:(toE H).degreeOf 3=2) (hhz:row.hazard=2)
  (hbl:8≤H.totalDegree) (hbh:H.totalDegree≤39) (hu:0<Raw.index H)
  (hQ:width (toE H)≤row.q)
  (ok:Lane18.Allowed H.totalDegree (Raw.index H) row)
  (hcost:1000000*((p:ℚ)+4)<I₀.card)
  (hp:test o row H.totalDegree (Raw.index H) a w l e p=true)
  (hμ:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i)) (hχ:∀i,χ i≤r)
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
 obtain⟨j,y,hnode,P,hP,hr,hne,hg⟩:=sail_interpolate hA τ.positive S hlarge hsmall
  hμ IRSProfile.card_index hχ hφ hf hsep hd hb hdg (h.vanishes _ hz) (he _ hz) hbl hbh hu hQ hp hf₀
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at hp
 refine Direct18.nbv2 (ρ:=ρ) h g hrun ok hφ hf he ht₀ ht hR hd hcost hr hne hg hp.1.1 hp.1.2.2 hnode τ.tight ?_
 intro z hz
 have heq:(toE H).degreeOf 3=H.degreeOf 3:=by
  rw[degreeOf,degreeOf,degrees_map_of_injective _ (IsFractionRing.injective ..)]
 rw[heq] at hdg
 exact stair_slide19 τ (.inr ⟨hhz,by omega⟩) hμ hη hφ hf₀.allowed rfl le_rfl hP hz (hs hz) (he _ hz)
end MarkMove18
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
namespace MarkMove18
open SailLedger19
open Deck
variable {δ₀:Derivation ℤ Φ Φ}
def SailBurn (b u L h n s U r p:ℕ) (row:Lane18):Prop:=
 ∃(a w l m e t:ℕ) (o:Tiers) (fee:Bill),
  SailLedger19.test o row b u a w l e p=true ∧
  Funding b u a w l m e r t L h n o.cap s U fee
def SailPlan (b u N L h n s U r:ℕ):Prop:=
 ∃(m₀ p:ℕ) (row:Lane18),720*m₀+Angular18.screenRate b u≤720*N ∧
  Lane18.Allowed b u row∧Grant18 b u m₀ p 0∧Grant18 b u m₀ (p+1) 0 ∧
  SailBurn b u L h n s U r p row∧row.hazard=2∧row.q=u ∧
  row.s=2*max b 8-4∧row.t=2*max u 7-10
variable {G:MvPolynomial Coord E} {χ:I→ℕ} {N:ℕ}
local notation "screen" => visible (toE H) G jets (hits fam jets H)
theorem sail_solo_visible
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
  (hplans:SailPlan H.totalDegree (Raw.index H) N (altitude (131071+D.natDegree) H)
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
 exact sail_forbid τ hh.toAtom h' g hR hφ hf (hT.trans hs) he ((by decide:1<10000000000000000).trans ht)
  (hc.smooth.trans_lt (by rwa[zero_add])) hd hrun' hdg hz hbl hbh hu hQ hok (by exact_mod_cast hv')
  hcheck hμ hχ hmark' hfund
end MarkMove18
end Aster71.Swell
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
namespace Aster71.Contact
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Disc18 High19 BoxTiny19 Koala73.Pivot7101
open Swell Swell.MarkMove18 Banner Plane Deck
open scoped Classical Pointwise


namespace BoxSail19
variable {a b d e h i j k l m n p q r s u v w x y N U L W : ℕ} {z : Rule} {row : Lane18}

def Flying (d b u N L h n s U r : ℕ) : Prop :=
  if d=0 then ∃ (p : ℕ) (row : Lane18), Fly18.Grant b u N p row ∧ Fly18.Burn b u L h n s U r p row
  else if d=3 then SailPlan b u N L h n s U r else
    Swell.Slide19.Plan d (if d=0 then 1 else 2) (if d=0 then min u 6 else u) b u N L h n s U r

def Window (d b u N r i j m n : ℕ) (z : Rule) : Prop :=
  Range b i j m n z (fun L h x s U => Flying d b u N L h x s U r)

def check (d b u r i j m n p : ℕ) (row : Lane18) (z : Rule) (pack : Bundle) : Bool :=
  if d=0 then
    Fly18.test pack.o row b u pack.v.a pack.v.w pack.v.l pack.v.e p &&
      pack.v.nEE9 b u i j m n r pack.o.cap z
  else
    (if d=3 then SailLedger19.test pack.o row b u pack.v.a pack.v.w pack.v.l pack.v.e p
      else pack.o.na5G row b u pack.v.a pack.v.w pack.v.l pack.v.e p 0) &&
    pack.v.nEE9 b u i j m n r pack.o.cap z

theorem buy {m₀ : ℕ} (h : Info d b u N m₀ p row) (pack : Bundle)
    (ht : check d b u r i j m n p row z pack=true) : Window d b u N r i j m n z := by
  intro L h₀ x s U hf hh hl hr hm hn hd hg
  by_cases hq : d=0
  · subst d
    rw [check,if_pos rfl,nEH4,Bool.and_eq_true] at ht
    have hv := DeckRow.funded ht.2 hf hh hl hr hm hn hd hg
    obtain ⟨ok,h₁,h₂,he⟩ := h
    simp only [show ¬0=3 by decide,show ¬0=2 by decide,ite_false] at he
    obtain ⟨rfl,-,-,hz,hs,ht'⟩ := he
    rw [Flying,if_pos rfl]
    exact ⟨p,row,⟨ok,h₁,h₂,hz,hs,ht'⟩,⟨_,_,_,_,_,_,_,_,ht.1,hv⟩⟩
  rw [Flying,if_neg hq]
  rw [check,if_neg hq,nEH4] at ht
  obtain ⟨ok,h₁,h₂,he⟩ := h
  rw [Bool.and_eq_true] at ht
  have hv := DeckRow.funded ht.2 hf hh hl hr hm hn hd hg
  by_cases heq : d=3
  · simp only [heq,ite_true] at he ht ⊢
    exact ⟨m₀,p,row,he.1,ok,h₁,h₂,⟨_,_,_,_,_,_,_,_,ht.1,hv⟩,he.2⟩
  simp only [heq,ite_false] at he ht ⊢
  obtain ⟨rfl,he⟩ := he
  exact ⟨p,row,ok,h₁,h₂,⟨_,_,_,_,_,_,_,_,ht.1,hv⟩,he⟩

theorem Window.joinL (h₁ : Window d b u N r i k m n z) (h₂ : Window d b u N r (k+1) j m n z) :
    Window d b u N r i j m n z := by
  intro L h x s U hf hh hl hr hm hn hd hg
  by_cases h₀ : L≤k
  · exact h₁ L h x s U hf hh hl h₀ hm hn hd hg
  exact h₂ L h x s U hf hh (by omega) hr hm hn hd hg

theorem Window.joinN (h₁ : Window d b u N r i j m k z) (h₂ : Window d b u N r i j (k+1) n z) :
    Window d b u N r i j m n z := by
  intro L h x s U hf hh hl hr hm hn hd hg
  by_cases h₀ : x≤k
  · exact h₁ L h x s U hf hh hl hr hm h₀ hd hg
  exact h₂ L h x s U hf hh hl hr (by omega) hn hd hg

def Stock {k : Type} [Field k] (ρ : K →+* k) (fam : Family) (d b u W L h s : ℕ) : Prop :=
  ∃ (r n : ℕ) (χ : I → ℕ), (∀ i, χ i ≤ r) ∧ Mark ρ fam χ n ∧
    Flying d b u W L h n s (∑ i, χ i) r

def Low (d b u W i j : ℕ) : Prop :=
  ∀ (k E : Type) [Field k] [Field E] [Algebra (Polynomial k) E]
    [IsFractionRing (Polynomial k) E] [Infinite E] [CharP k 2130706433] [CharP E 2130706433]
    (ρ : K →+* k) (fam : Family) (F H : Form k) (h : ℕ) (μ : I → ℕ),
    Atom F H → Fits fam 132178 → H.totalDegree=b → Raw.index H=u →
    (∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i)) →
    924 ≤ h → h ≤ 1107 → i ≤ altitude (131071+h) H → altitude (131071+h) H ≤ j →
    Stock ρ fam d b u W (altitude (131071+h) H) h (∑ i, μ i)



theorem Low.glue (hl : Low d b u W i L) (hr : Low d b u W (L+1) j) : Low d b u W i j := by
  intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hu hm hs ht hi hj
  by_cases he : altitude (131071+h) H ≤ L
  · exact hl k E ρ fam F H h μ ha fit hb hu hm hs ht hi he
  exact hr k E ρ fam F H h μ ha fit hb hu hm hs ht (by omega) hj

theorem naked (p : Window d b u W 0 i j 0 0 ⟨1,0,0,262144*(b+u),0,0⟩) :
    Low d b u W i j := by
  intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hu hm hs ht hi hj
  have hsum : ∑ r, μ r ≤ 262144*(b+u) := by
    calc
      _ ≤ ∑ _r : I, (b+u) := sum_le_sum fun r _ =>
        (contact_bound ha (hm r).divides).trans (by omega)
      _ = _ := by rw [sum_const,card_univ,IRSProfile.card_index,smul_eq_mul]
  refine ⟨0,0,fun _ => 0,fun _ => le_rfl,unmarked ρ fam,?_⟩
  apply p _ _ _ _ _ hs ht hi hj le_rfl le_rfl
  · rw [←hb]
    exact altitude_degree _ ha.prime.ne_zero
  simp [Rule.Holds,hsum]

structure Enough (b u W i j : ℕ) : Prop where
  linear : Low 0 b u W i j
  guard : 6≤u → Low 2 b u W i j
  fast : 6≤u → Low 3 b u W i j

theorem conclude (hb : 8≤b) (hb' : b≤39) (hu : u≤8)
    (cost : BoxMotion19.High b u (1000000000000*q) j)
    (low : Enough b u (1000000000000*q) (131995*b) j) :
    naa5 b u q := by
  intro k E _ _ _ _ _ _ _ _ ρ fam F H T ha ht g hH fit chord he he'
  subst b u
  by_contra! hn
  obtain ⟨_,_,_,_,_,ch,h₁,h₂⟩ := chord
  obtain ⟨D,S,τ⟩ := na2a ρ ch h₁ h₂
  have hsub : T ⊆ hits fam (fieldJet E ρ fam) H :=
    fun z hz => mem_filter.mpr ⟨ht.inside hz, ht.vanishes z hz⟩
  have hr : Raw.Rich fam (fieldJet E ρ fam) F H (1000000000000*q) :=
    ⟨ha,⟨⟨ht.toTypeCap,filter_subset ..,ht.nonempty.mono hsub,
      fun _ hz => (mem_filter.mp hz).2⟩,ht.active,ht.small⟩,hn.trans_le (card_le_card hsub)⟩
  obtain ⟨s,hs⟩ := cost.high
  have hj : altitude (131071+D.natDegree) H ≤ j :=
    (altitude_mono (by have := τ.tight;omega : 131071+D.natDegree ≤ 132178) H).trans
    (Nat.le_of_lt_succ (High19.upper ha ht g hH fit hn cost.tall hs))
  have hi := (Nat.mul_le_mul_right H.totalDegree
    (show 131995≤131071+D.natDegree by have := τ.floor;omega)).trans
    (altitude_degree _ ha.prime.ne_zero)
  choose μ hm using fun i => precision_exists ha (grid ρ i) (word ρ fam i)
  have useLow {d : ℕ}
      (hh : Low d H.totalDegree (Raw.index H) (1000000000000*q) (131995*H.totalDegree) j) :=
    hh k E ρ fam F H D.natDegree μ ha fit rfl rfl hm τ.floor τ.tight hi hj
  obtain ⟨Φ,hΦ,hEΦ,φ,hφ,hf⟩ := Swell.field (E:=E) hr.full.prime
  obtain ⟨δ₀,hd⟩ := has_shift hφ hf g.d
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  let P := MvPolynomial.map (algebraMap (Polynomial k) E) H
  have hw : width P ≤ Raw.index H := (width_bound _).trans hr.full.index.le
  have hdeg : 3*P.degreeOf 3 ≤ Raw.index H := by
    rw [mul_comm]
    rw [← Nat.le_div_iff_mul_le (by decide : 0<3)]
    refine degreeOf_le_iff.mpr fun x hx => ?_
    have hc : WeightCap Fin.val (Raw.index H) P := Finset.sup_le_iff.mp hr.full.index.le
    have h₀ : Contact.ord x ≤ Raw.index H := hc x hx
    rw [Contact.ord_eq] at h₀
    omega
  by_cases h₀ : P.degreeOf 3≤1

  · have h₃ : 3 ∈ P.vars := hr.full.active
    have hh : P.degreeOf 3 = 1 := le_antisymm h₀ (Nat.one_le_iff_ne_zero.mpr
      (mem_vars_iff_degreeOf_ne_zero.mp h₃))
    obtain ⟨r,n,χ,hχ,hmk,hs⟩ := useLow low.linear
    rw [Flying,if_pos rfl] at hs
    obtain ⟨p,row,hgrant,hburn⟩ := hs
    exact Fly18.solo τ hr g hφ hf hd hh hm hχ hmk hgrant hburn cost.bound hj
  have h₂ : P.degreeOf 3=2 := by omega
  obtain ⟨hG,hno⟩ := Aster71.Swell.Flux18.screening hr.full h₂
  rcases Padded18.run_or_guard hr.full g hφ hf hd h₂ hb' with hrun|hguard
  · obtain ⟨r,n,χ,hχ,hmk,hs⟩ := useLow (low.fast (by omega))
    exact sail_solo_visible τ hr g hφ hf hd h₂ hb hb' (by omega) hG hno hrun
      hm hχ hmk hs cost.bound hj
  obtain ⟨r,n,χ,hχ,hmk,hs⟩ := useLow (low.guard (by omega))
  exact Swell.Slide19.solo (d:=2) (mult:=2) τ hr g hφ hf hd (by change P.degreeOf 3 ≤ 5;omega) hw
    (.inr ⟨by decide,hguard⟩) hm hχ hmk hs cost.bound hj

end BoxSail19
end Aster71.Contact
end
end
end
section
/-! Common-label slant estimate with the three-axis degree cut.
The ledger proof follows EightWindow18, MoveInterpolate18, MoveApply18,
and MovePlan18. The slant bound is from SlideMotion19 / SlideSelect19. -/
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
noncomputable section
namespace Aster71.Swell.BroadLedger19
open Contact Banner
variable {b u g p i j:ℕ} {row:Lane18}
def test (o:Tiers) (row:Lane18) (b u a w l e p:ℕ):Bool:=
 decide (0<e∧12*b*a<2130706433∧l<4000000) &&
 Ledger18.test o (Slide19.nodeTest19 row b u a w l e p)
  (fun k=>(l-k)*Brunn18.wideCut b u a w (k+1))
  (Direct18.initial a w b u l) l (Angular18.last 6 row.q u w)
end Aster71.Swell.BroadLedger19
end
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Swell.MarkMove18
open Finset Module Biv Contact Census Plane Pool Deck Gauge MvPolynomial Koala73.Geometry Koala73.Loom
open Banner Raw Divisor18 BroadLedger19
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
variable {χ:ι→ℕ} {r t:ℕ} {fee:Bill}
theorem broad_interpolate {x:Fin 4→E} (hh:Raw.Atom R H) (hD:0<D.natDegree)
  (S:Axis k) (hlarge:w≤a) (hsmall:w-Raw.index H≤a-H.totalDegree)
  (hf:∀i,Precision (pin i) (msg i) H (μ i)) (hc:Fintype.card ι=262144)
  (hχ:∀i,χ i≤r) (hφ:principal φ (toE H)) (hr:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 (toE H))≠0) (hd:Follows φ (toE H) d₀ δ₀)
  (hv:(toE H).totalDegree<2130706433)
  (hg:(toE H).degreeOf 3=2) (hx:eval x (toE H)=0) (hse:eval x (pderiv 3 (toE H))≠0)
  (hb:8≤H.totalDegree) (hb':H.totalDegree≤42) (hu:0<Raw.index H)
  (hQ:width (toE H)≤row.q) (hcheck:test o row H.totalDegree (Raw.index H) a w l e p=true)
  (hM:Funding H.totalDegree (Raw.index H) a w l m e r t (altitude (131071+D.natDegree) H)
   D.natDegree n o.cap (∑i,μ i) (∑i,χ i) fee):
  ∃i y,Slide19.nodeTest19 row H.totalDegree (Raw.index H) a w l e p i y=true ∧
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
 have htest:Slide19.nodeTest19 row H.totalDegree (Raw.index H) a w l e p
   (Angular18.last 6 row.q (Raw.index H) w) o.z=true:=by
  have htest:=hcheck
  simp only[Ledger18.test,Bool.and_eq_true] at htest
  exact htest.1.1
 have hpos:0<Angular18.last 6 row.q (Raw.index H) w:=by
  simp only[Slide19.nodeTest19,Bool.and_eq_true,decide_eq_true_eq] at htest
  exact htest.1.1
 refine Flux18.trimmed (P:=fun i h=>Guarded E δ₀ h i)
  ?_ hcheck ?_ ?_ h₁
 · rw[roof,palette_dim,Angle18.rank_main hφ hne h₂ h₃ hlarge h₄,base_degree,base_index]
   exact le_rfl
 · intro i y hnode S hs hbad
   have hi:0< i:=by
    simp only[Slide19.nodeTest19,Bool.and_eq_true,decide_eq_true_eq] at hnode
    exact hnode.1.1
   have hh':=Brunn18.wideBound hφ hr hn hd hg hx hse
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
open BroadLedger19
open Deck
variable {δ₀:Derivation ℤ Φ Φ}
theorem broad_forbid {χ:I→ℕ} {fee:Bill}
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
  (hdg:(toE H).degreeOf 3=2) (hhz:row.hazard=2)
  (hbl:8≤H.totalDegree) (hbh:H.totalDegree≤42) (hu:0<Raw.index H)
  (hQ:width (toE H)≤row.q)
  (ok:Lane18.Allowed H.totalDegree (Raw.index H) row)
  (hcost:1000000*((p:ℚ)+4)<I₀.card)
  (hp:test o row H.totalDegree (Raw.index H) a w l e p=true)
  (hμ:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i)) (hχ:∀i,χ i≤r)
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
 obtain⟨j,y,hnode,P,hP,hr,hne,hg⟩:=broad_interpolate hA τ.positive S hlarge hsmall
  hμ IRSProfile.card_index hχ hφ hf hsep hd hb hdg (h.vanishes _ hz) (he _ hz) hbl hbh hu hQ hp hf₀
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at hp
 refine Direct18.nbv2 (ρ:=ρ) h g hrun ok hφ hf he ht₀ ht hR hd hcost hr hne hg hp.1.1 hp.1.2.2 hnode τ.tight ?_
 intro z hz
 have heq:(toE H).degreeOf 3=H.degreeOf 3:=by
  rw[degreeOf,degreeOf,degrees_map_of_injective _ (IsFractionRing.injective ..)]
 rw[heq] at hdg
 exact stair_slide19 τ (.inr ⟨hhz,by omega⟩) hμ hη hφ hf₀.allowed rfl le_rfl hP hz (hs hz) (he _ hz)
end MarkMove18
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
namespace MarkMove18
open BroadLedger19
open Deck
variable {δ₀:Derivation ℤ Φ Φ}
def BroadBurn (b u L h n s U r p:ℕ) (row:Lane18):Prop:=
 ∃(a w l m e t:ℕ) (o:Tiers) (fee:Bill),
  BroadLedger19.test o row b u a w l e p=true ∧
  Funding b u a w l m e r t L h n o.cap s U fee
def BroadPlan (b u N L h n s U r:ℕ):Prop:=
 ∃(m₀ p:ℕ) (row:Lane18),720*m₀+Angular18.screenRate b u≤720*N ∧
  Lane18.Allowed b u row∧Grant18 b u m₀ p 0∧Grant18 b u m₀ (p+1) 0 ∧
  BroadBurn b u L h n s U r p row∧row.hazard=2∧row.q=u ∧
  row.s=2*max b 8-4∧row.t=2*max u 7-10
variable {G:MvPolynomial Coord E} {χ:I→ℕ} {N:ℕ}
local notation "screen" => visible (toE H) G jets (hits fam jets H)
theorem broad_solo_visible
  (τ:JetTrace18 ρ fam D S)
  (hh:Raw.Rich fam jets R H N) (g:MidConcrete k fam jets)
  (hφ:principal φ (toE H)) (hf:Fractions φ.toRingHom)
  (hd:Follows φ (toE H) g.d δ₀)
  (hdg:(toE H).degreeOf 3=2)
  (hbl:8≤H.totalDegree) (hbh:H.totalDegree≤42) (hu:0<Raw.index H)
  (hG:G∈flat.frame E (H.totalDegree-2) (Raw.index H-6)) (hno:¬ (toE H)∣G)
  (hrun:Runs18 (toE H) g.d jets screen (2*max H.totalDegree 8-4) (2*max (Raw.index H) 7-10))
  (hμ:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hχ:∀i,χ i≤r) (hmark:Mark ρ fam χ n)
  (hplans:BroadPlan H.totalDegree (Raw.index H) N (altitude (131071+D.natDegree) H)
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
 exact broad_forbid τ hh.toAtom h' g hR hφ hf (hT.trans hs) he ((by decide:1<10000000000000000).trans ht)
  (hc.smooth.trans_lt (by rwa[zero_add])) hd hrun' hdg hz hbl hbh hu hQ hok (by exact_mod_cast hv')
  hcheck hμ hχ hmark' hfund
end MarkMove18
end Aster71.Swell
end
end
section
/-! The fast quadratic continuation for SlideConclude19.
    The height partition follows the restricted argument in BoxSail19.
    The final degree equality is supplied by the caller. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 7500000
set_option maxRecDepth 34000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Disc18 High19 BoxTiny19 Koala73.Pivot7101
open Swell Swell.MarkMove18 Banner Plane Deck
open scoped Classical Pointwise


namespace Broad19
variable {a b d e h i j k l m n p q r s u v w x y N U L W : ℕ} {z : Rule} {row : Lane18}

def Window (b u N r i j m n : ℕ) (z : Rule) : Prop :=
  Range b i j m n z (fun L h x s U => BroadPlan b u N L h x s U r)

def check (b u r i j m n p : ℕ) (row : Lane18) (z : Rule) (pack : Bundle) : Bool :=
  BroadLedger19.test pack.o row b u pack.v.a pack.v.w pack.v.l pack.v.e p &&
    pack.v.nEE9 b u i j m n r pack.o.cap z

theorem buy {m₀ : ℕ} (h : Info 3 b u N m₀ p row) (pack : Bundle)
    (ht : check b u r i j m n p row z pack=true) : Window b u N r i j m n z := by
  intro L h₀ x s U hf hh hl hr hm hn hd hg
  obtain ⟨ok,h₁,h₂,he⟩ := h
  rw [check,nEH4,Bool.and_eq_true] at ht
  have hv := DeckRow.funded ht.2 hf hh hl hr hm hn hd hg
  simp only [ite_true] at he
  exact ⟨m₀,p,row,he.1,ok,h₁,h₂,⟨_,_,_,_,_,_,_,_,ht.1,hv⟩,he.2⟩

theorem Window.joinL (h₁ : Window b u N r i k m n z) (h₂ : Window b u N r (k+1) j m n z) :
    Window b u N r i j m n z := by
  intro L h x s U hf hh hl hr hm hn hd hg
  by_cases h₀ : L≤k
  · exact h₁ L h x s U hf hh hl h₀ hm hn hd hg
  exact h₂ L h x s U hf hh (by omega) hr hm hn hd hg

theorem Window.joinN (h₁ : Window b u N r i j m k z) (h₂ : Window b u N r i j (k+1) n z) :
    Window b u N r i j m n z := by
  intro L h x s U hf hh hl hr hm hn hd hg
  by_cases h₀ : x≤k
  · exact h₁ L h x s U hf hh hl hr hm h₀ hd hg
  exact h₂ L h x s U hf hh hl hr (by omega) hn hd hg

def Stock {k : Type} [Field k] (ρ : K →+* k) (fam : Family) (b u W L h s : ℕ) : Prop :=
  ∃ (r n : ℕ) (χ : I → ℕ), (∀ i, χ i ≤ r) ∧ Mark ρ fam χ n ∧
    BroadPlan b u W L h n s (∑ i, χ i) r

def Low (b u W i j : ℕ) : Prop :=
  ∀ (k E : Type) [Field k] [Field E] [Algebra (Polynomial k) E]
    [IsFractionRing (Polynomial k) E] [Infinite E] [CharP k 2130706433] [CharP E 2130706433]
    (ρ : K →+* k) (fam : Family) (F H : Form k) (h : ℕ) (μ : I → ℕ),
    Atom F H → Fits fam 132178 → H.totalDegree=b → Raw.index H=u → H.degreeOf 3=2 →
    (∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i)) →
    924 ≤ h → h ≤ 1107 → i ≤ altitude (131071+h) H → altitude (131071+h) H ≤ j →
    Stock ρ fam b u W (altitude (131071+h) H) h (∑ i, μ i)



theorem Low.glue (hl : Low b u W i L) (hr : Low b u W (L+1) j) : Low b u W i j := by
  intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hu hdeg hm hs ht hi hj
  by_cases he : altitude (131071+h) H ≤ L
  · exact hl k E ρ fam F H h μ ha fit hb hu hdeg hm hs ht hi he
  exact hr k E ρ fam F H h μ ha fit hb hu hdeg hm hs ht (by omega) hj

theorem naked (p : Window b u W 0 i j 0 0 ⟨1,0,0,262144*(b+u),0,0⟩) :
    Low b u W i j := by
  intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hu hdeg hm hs ht hi hj
  have hsum : ∑ r, μ r ≤ 262144*(b+u) := by
    calc
      _ ≤ ∑ _r : I, (b+u) := sum_le_sum fun r _ =>
        (contact_bound ha (hm r).divides).trans (by omega)
      _ = _ := by rw [sum_const,card_univ,IRSProfile.card_index,smul_eq_mul]
  refine ⟨0,0,fun _ => 0,fun _ => le_rfl,unmarked ρ fam,?_⟩
  apply p _ _ _ _ _ hs ht hi hj le_rfl le_rfl
  · rw [←hb]
    exact altitude_degree _ ha.prime.ne_zero
  simp [Rule.Holds,hsum]

def Item (b u q j : ℕ) : Prop :=
  ∀ {k E Φ : Type} [Field k] [IsAlgClosed k] [Field E] [Field Φ] [Algebra E Φ]
    [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E] [Infinite E]
    [CharP k 2130706433] [CharP E 2130706433] [CharP Φ 2130706433]
    {ρ : K →+* k} {fam : Family} {F H : Form k} {D : Polynomial k} {S : Axis k}
    {φ : MvPolynomial (Fin 4) E →ₐ[E] Φ} {δ : Derivation ℤ Φ Φ},
    let P := MvPolynomial.map (algebraMap (Polynomial k) E) H
    JetTrace18 ρ fam D S → Raw.Rich fam (fieldJet E ρ fam) F H (1000000000000*q) →
    (g : MidConcrete k fam (fieldJet E ρ fam)) → principal φ P → Fractions φ.toRingHom →
    Follows φ P g.d δ → H.totalDegree=b → Raw.index H=u → Fits fam 132178 →
    altitude (131071+D.natDegree) H ≤ j →
    ¬ Multiplicity φ δ 2 → ¬ Plane.Flux18.Safe φ δ (width P) → P.degreeOf 3=2 → False

theorem conclude (hb₀ : 8≤b) (hb₁ : b≤42)
    (cost : j≤1100000000)
    (hcert : Low b u (1000000000000*q) (131995*b) j) : Item b u q j := by
  intro k E Φ _ _ _ _ _ _ _ _ _ _ _ ρ fam F H D S φ δ P τ hr g hφ hf hd hb hu fit hj _ hs hdeg
  subst b u
  choose μ hh using fun i => precision_exists hr.toAtom (grid ρ i) (word ρ fam i)
  have hi := (Nat.mul_le_mul_right H.totalDegree
    (show 131995≤131071+D.natDegree by have := τ.floor;omega)).trans
    (altitude_degree _ hr.toAtom.prime.ne_zero)
  have hdeg' : H.degreeOf 3=2 := by
    unfold P at hdeg
    rwa [degreeOf,degrees_map_of_injective _ (IsFractionRing.injective ..)] at hdeg
  obtain ⟨r,n,χ,hχ,hmark,hp⟩ := hcert k E ρ fam F H D.natDegree μ hr.toAtom fit rfl rfl
    hdeg' hh τ.floor τ.tight hi hj
  obtain ⟨hG,hno⟩ := Aster71.Swell.Flux18.screening hr.full hdeg
  have hrun := (Padded18.nz8c hr.full g hφ hf hd hdeg hb₁).resolve_right hs
  exact broad_solo_visible τ hr g hφ hf hd hdeg hb₀ hb₁
    (by have := hr.full.low;omega) hG hno hrun hh hχ hmark hp cost hj

end Broad19
end Aster71.Contact
end
end
section
section
/-! A quadratic majorant for the six local orders of SixEnergy18.
    The price comes from SixRate18.Pitch. Degrees at or above the supplied
    threshold are certified by checking three coefficients of a polynomial. -/
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 7500000
set_option maxRecDepth 32000
namespace Aster71.Disc18.Hexa18
open Finset
namespace Shift19
def mass(a b p o f g:ℕ):=a+b+2*p+o+3*f+g
def variance(b p o f g:ℕ):=
 (b+p+o+f+g)^2+(p+f)^2+(o+g)^2+f^2+g^2
private theorem squares(T w n B P O F G x y q r s l:ℕ):
  4*w*T*(n*x+B*y+P*q+O*r+F*s+G*l) ≤
   4*w^2*(x*(x-1)+y^2+q^2+s^2+r^2+l^2) +
    ((w+T*n)^2+T^2*(B^2+P^2+O^2+F^2+G^2)):=by
 have hh:x*(x-1)+x=x^2:=by cases x<;>simp<;>ring
 have h:=add_le_add (two_mul_le_add_sq (2*w*x) (w+T*n))
  (add_le_add (two_mul_le_add_sq (2*w*y) (T*B))
   (add_le_add (two_mul_le_add_sq (2*w*q) (T*P))
    (add_le_add (two_mul_le_add_sq (2*w*r) (T*O))
     (add_le_add (two_mul_le_add_sq (2*w*s) (T*F)) (two_mul_le_add_sq (2*w*l) (T*G))))))
 apply Nat.le_of_add_le_add_right (b:=4*w^2*x)
 convert h using 1
 · ring
 · rw[show 4*w^2*(x*(x-1)+y^2+q^2+s^2+r^2+l^2) +
     ((w+T*n)^2+T^2*(B^2+P^2+O^2+F^2+G^2))+4*w^2*x =
     4*w^2*((x*(x-1)+x)+y^2+q^2+s^2+r^2+l^2) +
     ((w+T*n)^2+T^2*(B^2+P^2+O^2+F^2+G^2)) by ring,hh]
   ring
def Ready(D n V w c t:ℕ):Prop:=
 0<w ∧
 4*w^2*D+4*262144*(n^2+V)≤8*w*c ∧
 4*w^2*D*(2*t+1)+262144*(4*n*(w+2*t*n)+8*t*V)≤8*w*c*(2*t+1) ∧
 4*w^2*(D*(t+1)*t)+262144*((w+2*t*n)^2+(2*t)^2*V)≤4*w*(2*t)*(c*(t+1))
instance (D n V w c t:ℕ):Decidable (Ready D n V w c t):=by unfold Ready;infer_instance
theorem pitch{a b p o f g w c t D d:ℕ}
  (hc:Ready D (mass a b p o f g) (variance b p o f g) w c t)
  (hd:2≤d)(ht:t+1≤d):∃u r v z,Pitch D d a b p o f g w c u r v z:=by
 let n:=mass a b p o f g
 let V:=variance b p o f g
 have hw:=hc.1
 obtain⟨k,hk⟩:=Nat.exists_eq_add_of_le ht
 have he:d=t+k+1:=by omega
 have hu:0<t+k:=by omega
 let T:=2*(t+k)
 refine⟨4*w^2,0,(w+T*n)^2+T^2*V,4*w*T,?_,?_,?_,?_⟩
 · unfold T;positivity
 · rw[show 2*d-2=T by unfold T;omega];exact le_of_eq (by ring)
 · rw[he,Nat.add_sub_cancel]
   have h:=add_le_add hc.2.2.2
    (add_le_add (Nat.mul_le_mul_left k hc.2.2.1) (Nat.mul_le_mul_left (k^2) hc.2.1))
   unfold T n V
   convert h using 1<;>ring
 intro x _ y _ hxy _ q hq r hr s hs l hl
 obtain⟨y₁,hy⟩:=Nat.exists_eq_add_of_le hxy
 obtain⟨q₁,hq⟩:=Nat.exists_eq_add_of_le (mem_Icc.mp hq).1
 obtain⟨r₁,hr⟩:=Nat.exists_eq_add_of_le (mem_Icc.mp hr).1
 obtain⟨s₁,hs⟩:=Nat.exists_eq_add_of_le (mem_Icc.mp hs).1
 obtain⟨l₁,hl⟩:=Nat.exists_eq_add_of_le (mem_Icc.mp hl).1
 have hZ:=squares T w n (b+p+o+f+g) (p+f) (o+g) f g x y₁ q₁ r₁ s₁ l₁
 simp only[zero_mul,add_zero,density,Triad18.density,hl,hs,hr,hq,hy,Nat.add_sub_cancel_left]
 convert hZ using 1
 · unfold n mass;ring
 · rfl
end Shift19
end Aster71.Disc18.Hexa18
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Contact.Harvest
open Finset
-- This specializes the moment argument from the Harvest18 contributors to weights nine and ten.
def nd8K(m:ℕ)(g:ℕ→ℤ)(x:Tri):ℤ:=
 if wt x≤ m then g (x.1+11*x.2.1+66*x.2.2) else 0
def nc0e:List Tri:=[(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,0),(0,1,1),(0,1,2),(0,2,0),(0,2,1),(0,2,2),(0,3,0),(0,3,1),(0,4,0),(0,5,0),(1,0,0),(1,0,1),(1,0,2),(1,0,3),(1,1,0),(1,1,1),(1,1,2),(1,2,0),(1,2,1),(1,3,0),(1,3,1),(1,4,0),(2,0,0),(2,0,1),(2,0,2),(2,1,0),(2,1,1),(2,1,2),(2,2,0),(2,2,1),(2,3,0),(2,4,0),(3,0,0),(3,0,1),(3,0,2),(3,1,0),(3,1,1),(3,2,0),(3,2,1),(3,3,0),(4,0,0),(4,0,1),(4,0,2),(4,1,0),(4,1,1),(4,2,0),(4,3,0),(5,0,0),(5,0,1),(5,1,0),(5,1,1),(5,2,0),(6,0,0),(6,0,1),(6,1,0),(6,2,0),(7,0,0),(7,0,1),(7,1,0),(8,0,0),(8,1,0),(9,0,0),(10,0,0)]
theorem nc9s{x:Tri}(hx:wt x≤10):x∈nc0e:=by
 rcases x with ⟨a,b,c⟩
 change a+2*b+3*c≤10 at hx
 have ha:a≤10:=by omega
 have hb:b≤5:=by omega
 have hc:c≤3:=by omega
 interval_cases a<;>interval_cases b<;>interval_cases c<;>first | decide | omega
def highRules(T:Tri→ℕ→ℤ)(u k n loss:ℕ):Bool:=
 nc0e.all fun v=>if wt v=u∧n≤size v then
  nc0e.all fun x=>if wt x≤u∧u≤wt x+k∧(wt x=u→n≤size x) then
   decide (moment x (nd8K (u-loss) (T v))=(if x=v then 4 else 0))
   else true
  else true
theorem recover_high{T:Tri→ℕ→ℤ}{u k n r:ℕ}(hu:u≤10)
  {v:Tri}(hv:wt v=u)(hn:n≤size v)(hr:highRules T u k n r=true):
  ∃f:Tri→ℤ,(∀x,u-r<wt x→f x=0) ∧
   (∀x,wt x≤u→u≤wt x+k→(wt x=u→n≤size x) →
    moment x f=if x=v then 4 else 0):=by
 refine⟨nd8K (u-r) (T v),fun _ he=>if_neg (not_le.mpr he),?_⟩
 intro x hx hk hm
 have h₀:=List.all_eq_true.mp hr v (nc9s (by omega))
 simp only[if_pos (And.intro hv hn)] at h₀
 have h₁:=List.all_eq_true.mp h₀ x (nc9s (by omega))
 simpa only[if_pos (And.intro hx (And.intro hk hm)),decide_eq_true_eq] using h₁
end Aster71.Contact.Harvest
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Harvest
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{u m t j i b:ℕ}{x y ν:Shape}{α β:k}{G H:Form k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "Poly" => Scalar7109.Discs.Biv k
variable{n r:ℕ}
theorem special_bound_high[CharP k 2130706433]{h:Poly}
  {T:Tri→ℕ→ℤ}{l:ℕ}(hu:u≤10)(hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hm:Precision α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0)
  (hmin:∀x∈H.support,ord x=u→n≤size (pos x))
  (hr:highRules T u l n r=true)(hr':r≤u)
  (hz:Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)≤l∨u≤l):
  m+r≤ν.degree+Polynomial.rootMultiplicity α
   ((Polynomial.taylor (Polynomial.C β) h).coeff j)+j:=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have h₀:wt (pos ν)=u:=(pos_ord ν).trans hw
 obtain⟨G,hg,hG⟩:=clear_index α (full_box.mpr ⟨le_rfl,hH.le⟩)
 have hh:lineX α^(m+u)∣tube α β (dilation α 0 G):=by
  rw[hG,map_mul,map_pow,lineX,tube_C,add_comm,pow_add]
  exact mul_dvd_mul dvd_rfl hm.divides
 have he' (r:ℕ):h.coeff r=G.coeff (ν+Finsupp.single 0 r):=by
  rw[cleared hg hG _ (by rw[head_pos,h₀]),head_pos,h₀,Nat.sub_self,pow_zero,one_mul,he]
 have hne:h≠0:=fun ha=>hj (by rw[ha,map_zero,Polynomial.coeff_zero])
 have hn:n≤size (pos ν):=by
  have hq:=Polynomial.leadingCoeff_ne_zero.mpr hne
  rw[←Polynomial.coeff_natDegree,he] at hq
  have hw':ord (ν+Finsupp.single 0 h.natDegree)=u:=by
   rw[←pos_ord,head_pos,h₀]
  simpa only[head_pos] using hmin _ (MvPolynomial.mem_support_iff.mpr hq) hw'
 obtain⟨f,hf,hf'⟩:=recover_high hu h₀ hn hr
 have h₁:=probe_plus_diff (b:=z) hν h₀ he' hg hG (fun x he hk=>hf' x he (by unfold z at hk;omega)) hmin β j
 have h₂:m+u<(size (pos ν)+j)+(u-r)+(z+1):=by
  by_contra! hneg
  have hh':=probe_bound hf (scaled_dvd hh) hneg
  have hp:=dvd_sub hh' h₁
  rw[sub_sub_cancel] at hp
  obtain⟨x,hx⟩:=isUnit_iff_exists_inv.mp (scalar_unit4 (k:=k) (pos ν))
  have hp':=dvd_mul_of_dvd_left hp x
  rw[mul_assoc,hx,mul_one] at hp'
  exact Polynomial.pow_rootMultiplicity_not_dvd hj α hp'
 have h₃:=pos_degree ν
 change m+r≤ν.degree+z+j
 omega
end Aster71.Contact.Harvest
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
namespace Aster71.Contact.Harvest
/- A seven-bit index selects a signed coefficient. Index zero is
   reserved for absent keys in the weight-ten restriction. -/
def nab4(w x y:ℕ):ℤ:=
 let i:=if y<200 then ((0x70a8000000000000000000000000000000000000000000000000000000000000000000000000000d800000000000001d2c4000000000003d5e8cc91000000000000000000000000000000000000000000000000000000395600000000000078b9118000000000fd8a5364c60000020b34e74a8e1214000000000000000006e00000000000000ed6a100000000001f30486890000000406498e141a2000084d141e2c3c506070daa93e5c80b0e10101:ℕ) >>> (7*y))%128 else 0
 let v:=(x >>> (w*i))%(1 <<< w)
 if v%2=0 then Int.ofNat (v/2) else -(Int.ofNat (v/2))
end Aster71.Contact.Harvest
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 36000000
set_option maxRecDepth 30000
namespace Aster71.Contact.Harvest
def nn9N:Tri→ℕ→ℤ
 | (2,4,0),y=>nab4 10 0x80401008018020200002002408060200e030160400804800028140501e060280700a0682a098320983a078321183c1183c14064148621c07e2308c2d0d2000 y
 | (3,2,1),y=>nab4 12 0x80090110190310390310810711090100000090210490510a10a10911310180190490610c10c11691590000610d10e11911812a10510f11b91b92d10f11e13193011f93495093815415a1871000 y
 | (4,0,2),y=>nab4 9 0x480012000c8240019048c412090c82432091886412310c864621918864a231188c4a231288c4f251289e4a2793c9e5527954aa5c2e170c86d200 y
 | (4,3,0),y=>nab4 10 0x40180c0301002804021184f100028180602207020040000790e0903a0d0380a01e00030130601403c07810590781e05a050a0258680e0d22300e380382a000000 y
 | (5,1,1),y=>nab4 13 0x4804406203104881e40c2121070896400002103081841b20c10e086042822d101882442721211108784782349060860458228121c8f04d821e119094a49627511e096851427e1348a4c5ab2a81700bf06d02000 y
 | (6,2,0),y=>nab4 12 0x180180300300100080000c10d92b90080300600600580500490610792410480900a80a00180001991c90c00f00900781211514a11400f00790a94111680003313810a82a18891c17e16c1f79000 y
 | (7,0,1),y=>nab4 12 0x90090190190410390310810691090000110310310690610d10b90a11510190490990911090f11c91990610c11591412111e13410f11912892593991e12d14413f13494996995417017e1b41000 y
 | (8,1,0),y=>nab4 12 0x80080100100110110110a10a12090000100200200080080810810811e10180300200200610611b91b90400380410411911914410500211691694110001413e13e11193b18513818197e1f01000 y
 | (10,0,0),y=>nab4 10 0x2409024290a4790000000000024090a4290a47900000024090a4291e479000090a4291e479464090a4791e5190a479465191e5198c5198c631fc400 y
 | _,_=>0
theorem ncY1:highRules nn9N 10 5 6 1=true:=by decide+kernel
def nn9R:Tri→ℕ→ℤ
 | (6,2,0),y=>nab4 9 0x10000484442291c904926134a2410090c88472412c984d2890006462392c9850289088c4a25940a256229289e502b1249e552b138aa5c2a170b663200 y
 | (7,0,1),y=>nab4 7 0x4892224889324449922848913244c9142648a1326509942654a142854a152858a952c54b162c5cb172e60c18326880 y
 | (8,1,0),y=>nab4 10 0x200006419104411e4791e4c13051900019104411e479304c130519064411e479304c14651910479304c1465196047930519465813051960581465817e5817e5f9a0400 y
 | (10,0,0),y=>nab4 9 0x48243219188c46251289e400090c864623128944a27904864623128944f2790c8c4a2513c9e55231289e4f2a9289e552a93caa5c2a970b864200 y
 | _,_=>0
theorem ncY3:highRules nn9R 10 7 8 1=true:=by decide+kernel
end Aster71.Contact.Harvest
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 36000000
set_option maxRecDepth 30000
namespace Aster71.Contact.Harvest
def nn99:Tri→ℕ→ℤ
 | (0,3,1),y=>nab4 10 0x2000080080241000008080100c01018020060301c0401e0302a060220f0240c83a110620e86c1b0802a08c380fc000 y
 | (1,1,2),y=>nab4 11 0x48000520440004100002410811072064488510320c43c849152184a8861122484609711e2505189913c2965e0b497e3507f0800 y
 | (1,4,0),y=>nab4 11 0x800008004000020012040240200c00805c0400601a0780801d0180980d82407a08c1704008a1781b0720d01c85407e1a4360000 y
 | (2,2,1),y=>nab4 13 0x108044032081008002001200001480841820a100c000009203106c830451200002484841e22b903484c46722e90c08d84f323f13f0a3062e2000 y
 | (3,0,2),y=>nab4 12 0x90000210110000390090110290190410210910590310490910610c10791610910c11510f11a11411912811e12592d14393f1499621901000 y
 | (3,3,0),y=>nab4 12 0x280000800280000100110280a00500d00501300600700f01f81201a80b01201e02703a02201c04404404902607105583009303f08c0300000 y
 | (4,1,1),y=>nab4 14 0x44000014402900640c10040009010402102240510644121006406104840c1080418112640c105a433109c455109243b11d2460915048113a84a813f0534184c4000 y
 | (5,2,0),y=>nab4 12 0x200000600200000210090200800400a00400a80200600c01800e01080600611801e02701680203402f02000a04f82a02115401511c0901000 y
 | (6,0,1),y=>nab4 12 0x90000210110090410000090210110390210910690190310790510c10911990610991390f11e90f91712a92392113015313f15b1701bd1000 y
 | (7,1,0),y=>nab4 11 0x40000300200002100002010010050040080110300c030038050000588600f0200200911a028010871240021508a84e2707f0800 y
 | (9,0,0),y=>nab4 9 0x9000000000000001209000000000048246200000241231000246231048c5523154aa78200 y
 | _,_=>0
theorem nem7:highRules nn99 9 3 4 1=true:=by decide+kernel
def noa3:Tri→ℕ→ℤ
 | (3,3,0),y=>nab4 7 0x8202040900658b9206101010448b150a141012a5cc06080031a0a0029a0220b87203080 y
 | (4,1,1),y=>nab4 10 0x9064110a4191443908469044211043116441244710c4491e4612647938461204c1284e9284c9464f13c52160551625c190400 y
 | (5,2,0),y=>nab4 11 0x10020040088190c21c440911030080040000a218474901060060188411b23c4e88300422c4649c1000284c89b10f2605749515b2a8640800 y
 | (6,0,1),y=>nab4 10 0x904411084191043108459044210e43114441204690c4491c4612447934461204b9284e1284c9444f13c5215e551625c190400 y
 | (7,1,0),y=>nab4 11 0x80100200c8190e21c438919020040088110d21a488911030024308612124250c8000b240480a110a23e504a091e2805c89f9712e06d0800 y
 | (9,0,0),y=>nab4 9 0x120910884425100000120910884a25100024422128945420910944a2a11094542a128a8632a18cc678200 y
 | _,_=>0
theorem ncY5:highRules noa3 9 5 6 1=true:=by decide+kernel
def noa7:Tri→ℕ→ℤ
 | (9,0,0),y=>nab4 4 0x888888888888888888888888888888888888888880 y
 | _,_=>0
theorem nz72:highRules noa7 9 8 9 1=true:=by decide+kernel
end Aster71.Contact.Harvest
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 36000000
set_option maxRecDepth 30000
namespace Aster71.Contact.Harvest
def nn9D:Tri→ℕ→ℤ
 | (0,2,2),y=>nab4 11 0x80100000000901206010018012064000280a0080088511500e0488b11a03c4948b94f30e61c800 y
 | (0,5,0),y=>nab4 8 0x80009000000000809190000191921005921219121919100 y
 | (1,0,3),y=>nab4 10 0x90440900011020190e4310c43100029204a11e4693e5292c4f1945893071184611b4400 y
 | (1,3,1),y=>nab4 12 0x110000000000090090410210390000000290711010710611091891d10c13692d12716c13c1901b41000 y
 | (2,1,2),y=>nab4 13 0x800800000000190048060070020008812400002803401200720e106c010025220109809247221a13c0a8861c2000 y
 | (2,4,0),y=>nab4 11 0x100000c80000000000000032184000000c2184648002c2324a4af929332784800 y
 | (3,2,1),y=>nab4 13 0x480000000000000000032011018800000000001882840c209903084444321311088d44a026613d0ba87842000 y
 | (4,0,2),y=>nab4 11 0x900000000000012064000000000240c849000064248a90322a49c8a9512a2784800 y
 | (4,3,0),y=>nab4 12 0x90000000000000000090390000000210390d10000c10d1231291231691e11000 y
 | (5,1,1),y=>nab4 13 0x480000000000000044022041000008412208101883c45221611f096861c2000 y
 | (6,2,0),y=>nab4 12 0x90000000000090490000190491590b91593199d9000 y
 | (7,0,1),y=>nab4 10 0x90000002411000111841124491b4400 y
 | (8,1,0),y=>nab4 10 0x2400000091641116491b4400 y
 | (10,0,0),y=>nab4 7 0x4801226480 y
 | _,_=>0
theorem nem1:highRules nn9D 10 1 4 3=true:=by decide+kernel
def nn9Q:Tri→ℕ→ℤ
 | (4,3,0),y=>nab4 8 0x911090908001830385870111921110910103050682929291108283860413121003058805129002878510940703938a800a060f000 y
 | (5,1,1),y=>nab4 10 0x8060100a0181403808068120a804020100301604024070140b00c0481e06026078380b818080300a03a0c0500a0321183c1483c12060150541887e1c080240b4000 y
 | (6,2,0),y=>nab4 11 0x11022044080180c01c0401102508400c821012000280601d04008c200062064180401b03c0e81f0062080580c838078198000140640d83200f0601743102a0b62682a098120384000 y
 | (7,0,1),y=>nab4 10 0x80401008018100300805810090040200e0301404020068140a00c0481c06024078340b0180802e0a0380c04c0a0321103c1403c1205e150541887c1c080240b4000 y
 | (8,1,0),y=>nab4 12 0x90090090180180700700701181182280110110100100680681101101102200190080600601081082182180000581001002102103a00500f82082083980f02003903901f83885b03805a85a0870000 y
 | (10,0,0),y=>nab4 10 0x20080802008050140a000000020080802014050140a0000080802014050280a00202014050280a046020140a028118140a0461182811870118701c0a8000 y
 | _,_=>0
theorem ncY2:highRules nn9Q 10 6 7 1=true:=by decide+kernel
end Aster71.Contact.Harvest
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 36000000
set_option maxRecDepth 30000
namespace Aster71.Contact.Harvest
def nn9L:Tri→ℕ→ℤ
 | (2,4,0),y=>nab4 11 0x4410811082044080000300842c8511020c4548110322a49c8d11f20c45c9013729c4ac8f95a2c45a8949a82fc550f71623f8640800 y
 | (3,2,1),y=>nab4 14 0x1001c012003c02a007c01700e0008403402900ac058011409e01dc00a01300a302340f102f417001a80e7064414b07c014b07fc30309dc2d10e8c4f314205cc1f80b2e0000 y
 | (4,0,2),y=>nab4 11 0xc00c0000700002c078190100080500b02207c1483b0280140582b0a619c5881405617c4390102e26c9995b13665d739c1702fc7de800 y
 | (4,3,0),y=>nab4 14 0x20011000001000c007002401400080019006401101c00d006c0270000004900600a00a803901ac008100602180e008f002c42b82280b200540a805e808c06e41a40ee80000 y
 | (5,1,1),y=>nab4 14 0x400200160040034008001400d0004405003c00d006801200b001c002001a00d4029010602d016002a0124077016407601c4095033409603800f5047c16c05401f809480000 y
 | (6,2,0),y=>nab4 15 0x18001001c00340190031005e01e0001000500420074033006301f003c400700320142026c0ba816b05c0013806c81ff03e60f5008f828109ce132418b85e1144a1c005e80dc830cc0000 y
 | (7,0,1),y=>nab4 11 0x100200c01007008008030000060240380e01205c0680601e0780b02202a0a80d0290820b81c0420a21a82387e0fc2106209a1f83f0000 y
 | (8,1,0),y=>nab4 14 0x2000800a0020020006801600f0000001801a005804000d809001e800c00a807201880d602e8188011009a051811e08200de06582da0a282220d9856a118064a1f80ccc0000 y
 | (10,0,0),y=>nab4 12 0x200200800601801200e02800000601601203002606805200c02405a04a09a07e11003c07a0f60ce1680b61322121c21aa2763c63484605b08dc000 y
 | _,_=>0
theorem nby5:highRules nn9L 10 3 6 2=true:=by decide+kernel
def nn97:Tri→ℕ→ℤ
 | (0,3,1),y=>nab4 9 0x120908824220900064722918864223130a24b23958b257269b4c24b3f954f040000 y
 | (1,1,2),y=>nab4 12 0x80080180100380280000180480380780580e80300780f80c01600d01582581e02202f84c04605b07e0d20000 y
 | (1,4,0),y=>nab4 11 0x8800000000100000320440c800040000440490320a0100880c20a08008800040150150540fc3f0000 y
 | (2,2,1),y=>nab4 13 0x10011008804402001001000440220310040040200020020800002213001080c42a01500188540c301503481c02a00000 y
 | (3,0,2),y=>nab4 12 0x80100100200200090100280300580500a00100580a80a01100801081b81901802583a8348498620a80000 y
 | (3,3,0),y=>nab4 13 0x3200000000000a00000108064032000028000032006100c82600a019003082605f01900600be10a04604283103480000 y
 | (4,1,1),y=>nab4 13 0x100090048024000018008002401201900800a01a0010010802003013000880202701880040620bb01883641c02a00000 y
 | (5,2,0),y=>nab4 13 0x12000000000006000000480240120000180000270021004818006013801081804401380440880e003103802682f40000 y
 | (6,0,1),y=>nab4 11 0x8000000000000100401800000002008050000040280700201c0b8070380702a0000 y
 | (7,1,0),y=>nab4 11 0x4000000000000000100002c0000000400405800004040058030201140a8450a83f0000 y
 | (9,0,0),y=>nab4 8 0x8000000000800000808000838083838e000 y
 | _,_=>0
theorem nby6:highRules nn97 9 2 4 2=true:=by decide+kernel
end Aster71.Contact.Harvest
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 36000000
set_option maxRecDepth 30000
namespace Aster71.Contact.Harvest
def noa1:Tri→ℕ→ℤ
 | (1,4,0),y=>nab4 10 0x904411084190242102009064210e4311644100029144511e461284291a4a9264c91e4c9464f13c5416458970631b4400 y
 | (2,2,1),y=>nab4 11 0x12020080180600e01808002200004020090140500a003206024060180300b40000c0340701900a03c0dc1b81e07818c1f8690e02d0000 y
 | (3,0,2),y=>nab4 9 0x400010000c02000180402030080c02060180c060601818060a03018140605028140f0503c1e150a8543824000 y
 | (3,3,0),y=>nab4 10 0x44190c4311042904420000291846122471204410e4913a4d1384a11e4c14c581504f1645e178569a0659687498c781a8400 y
 | (4,1,1),y=>nab4 12 0x80100300300900780601200000200600600d80c01c01800300901381202201e03c00c01802c02804381e03205284b03c05a08a0690930a80fc0000 y
 | (5,2,0),y=>nab4 11 0x3206418831022024000c00120c4308610b214424060092244548a1032000cc0c11e22443c9202823c43c0a82d2001980a954070360000 y
 | (6,0,1),y=>nab4 11 0x100200c0180800e018080000040180300d0180680b80301204c0902103c0e4060180560a02101e0641442583c0b4220348931503f0000 y
 | (7,1,0),y=>nab4 11 0x1202408811020040080a000004410821012024400800320c4108210c0180dc041072100201900a2080b4168000501f0118760e03f0000 y
 | (9,0,0),y=>nab4 10 0x2008020280000000000020080a02800000020080a0281e000020280a078020281e0780a07846078461188c000 y
 | _,_=>0
theorem ncY4:highRules noa1 9 4 5 1=true:=by decide+kernel
def nn92:Tri→ℕ→ℤ
 | (0,3,1),y=>nab4 10 0x80200002400000200401104419100191a43100091284f13c64190400 y
 | (1,1,2),y=>nab4 11 0x240880902204400021052104188410e21e454899202484a09f9462e06a0800 y
 | (1,4,0),y=>nab4 10 0x44000000000009044390000010439184003046120561205d190400 y
 | (2,2,1),y=>nab4 12 0x80100000190000000200100290310610400591410c10611e12e9301451841d81000 y
 | (3,0,2),y=>nab4 10 0x90000000000024190000906441024412a44148521f0400 y
 | (3,3,0),y=>nab4 11 0x4800000000000000120c4000000420c44c800142264b09d12c3007c0800 y
 | (4,1,1),y=>nab4 12 0x90000000000000110110390000210810710310d12011312f1441b41000 y
 | (5,2,0),y=>nab4 11 0x240000000002420800032104888a122298760800 y
 | (6,0,1),y=>nab4 10 0x9000000241100011164112048190400 y
 | (7,1,0),y=>nab4 10 0x240000009144111448190400 y
 | (9,0,0),y=>nab4 7 0x4801226080 y
 | _,_=>0
theorem nem5:highRules nn92 9 1 4 3=true:=by decide+kernel
def nn93:Tri→ℕ→ℤ
 | (3,3,0),y=>nab4 11 0x400005400000000054348000821a490921242c6730800 y
 | (4,1,1),y=>nab4 11 0x200802800015020038020290600445e83024233688800 y
 | (5,2,0),y=>nab4 11 0x240000000002420800032104888a122298760800 y
 | (6,0,1),y=>nab4 10 0x9000000241100011164112048190400 y
 | (7,1,0),y=>nab4 10 0x240000009144111448190400 y
 | (9,0,0),y=>nab4 7 0x4801226080 y
 | _,_=>0
theorem nem6:highRules nn93 9 1 6 4=true:=by decide+kernel
end Aster71.Contact.Harvest
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 36000000
set_option maxRecDepth 30000
namespace Aster71.Contact.Harvest
def nn9v:Tri→ℕ→ℤ
 | (0,2,2),y=>nab4 7 0x80000000300080060e0010f0e007871e3c00 y
 | (0,5,0),y=>nab4 5 0x800000800008001004200 y
 | (1,0,3),y=>nab4 7 0x2000000004000020020108002070e2800 y
 | (1,3,1),y=>nab4 9 0x40000000100600000340a000b01c3e28000 y
 | (2,1,2),y=>nab4 9 0x10000004000200c120007054423c000 y
 | (2,4,0),y=>nab4 8 0x8000000200000480080c800 y
 | (3,2,1),y=>nab4 10 0x80000006028000801c170c8000 y
 | (4,0,2),y=>nab4 8 0x8000800083838c800 y
 | (4,3,0),y=>nab4 9 0x40000030002832000 y
 | (5,1,1),y=>nab4 9 0x2000101c1e3c000 y
 | (6,2,0),y=>nab4 9 0x8001023000 y
 | (7,0,1),y=>nab4 7 0x1022800 y
 | (8,1,0),y=>nab4 7 0x22800 y
 | (10,0,0),y=>if y=0 then 4 else 0
 | _,_=>0
theorem nz7C:highRules nn9v 10 0 4 4=true :=Kq
def nn9E:Tri→ℕ→ℤ
 | (2,4,0),y=>nab4 11 0x88000000000000902212400000092124548002122a494a692530e73c800 y
 | (3,2,1),y=>nab4 13 0x1001800000a8000000010006005405206901801042420d101887647722b92d8a766c72000 y
 | (4,0,2),y=>nab4 10 0x20180402800000080482a060180c04c200302a0c0281a03d2d090000 y
 | (4,3,0),y=>nab4 12 0x90000000000000000090390000000210390d10000c10d1231291231691e11000 y
 | (5,1,1),y=>nab4 13 0x480000000000000044022041000008412208101883c45221611f096861c2000 y
 | (6,2,0),y=>nab4 12 0x90000000000090490000190491590b91593199d9000 y
 | (7,0,1),y=>nab4 10 0x90000002411000111841124491b4400 y
 | (8,1,0),y=>nab4 10 0x2400000091641116491b4400 y
 | (10,0,0),y=>nab4 7 0x4801226480 y
 | _,_=>0
theorem nem2:highRules nn9E 10 1 6 4=true :=Kq
def noa0:Tri→ℕ→ℤ
 | (3,3,0),y=>nab4 11 0x2a0440680002008016040072074000200b82005c055000150461180821d0941780705e15c150690d2330000 y
 | (4,1,1),y=>nab4 11 0x2c07017020068080270300a8188480681241805e0c61b04886b10c2e05e8ea15c4988e1443485e911288000 y
 | (5,2,0),y=>nab4 13 0x4800004002003001801900c000001001800c00c4060054006009009404903e00c00c40a805201ec1a013e07e05e83802d00000 y
 | (6,0,1),y=>nab4 10 0x180c05810070100b8180903214038148301b0661e0aa1d894340da450bc571485c1f869284b4000 y
 | (7,1,0),y=>nab4 13 0x3003004c02002a012015c09001201481800a80a5048045809609008883cc3240d80b2892841c1e616610807384da3092520000 y
 | (9,0,0),y=>nab4 11 0x401005008028040150200180581802809c1004202a090218390bc0e02b88e0f41e8560fc1c8498bd238000 y
 | _,_=>0
theorem nb5K:highRules noa0 9 3 6 2=true :=Kq
def noa6:Tri→ℕ→ℤ
 | (7,1,0),y=>nab4 7 0x49132650a152a54b122650a152a58b132854a962c5ca152c58b952c5cb962e60b98306480 y
 | (9,0,0),y=>nab4 7 0x92244c9942850a91244c9942854a922650a152a589942a54b142a58b152c5cb172e6080 y
 | _,_=>0
theorem nem9:highRules noa6 9 7 8 1=true :=Kq
def nn94:Tri→ℕ→ℤ
 | (7,1,0),y=>nab4 10 0x240000009144111448190400 y
 | (9,0,0),y=>nab4 7 0x4801226080 y
 | _,_=>0
theorem nz7X:highRules nn94 9 1 8 5=true :=Kq
end Aster71.Contact.Harvest
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 36000000
set_option maxRecDepth 30000
namespace Aster71.Contact.Harvest
def noa5:Tri→ℕ→ℤ
 | (5,2,0),y=>nab4 8 0x90008102028384048600908182038405860001830385860801030505880285078804878a870a8a0d800 y
 | (6,0,1),y=>nab4 7 0x408202080830404182040c1030410183061018406142040a102850a182860c1c387102400 y
 | (7,1,0),y=>nab4 9 0x12000c06080403c1e0f0c00006080403c1e180c00c100f0786030230403c30181183c3023118604630118c0603f000 y
 | (9,0,0),y=>nab4 8 0x8081818303030500008181830305050081830305050781830505078305078785078a878a8a8e000 y
 | _,_=>0
theorem ncY6:highRules noa5 9 6 7 1=true :=Kq
def nn9w:Tri→ℕ→ℤ
 | (0,5,0),y=>nab4 5 0x800000800008001004200 y
 | (1,3,1),y=>nab4 9 0x40000000100600000340a000b01c3e28000 y
 | (2,1,2),y=>nab4 9 0x10000004000200c120007054423c000 y
 | (2,4,0),y=>nab4 8 0x8000000200000480080c800 y
 | (3,2,1),y=>nab4 10 0x80000006028000801c170c8000 y
 | (4,0,2),y=>nab4 8 0x8000800083838c800 y
 | (4,3,0),y=>nab4 9 0x40000030002832000 y
 | (5,1,1),y=>nab4 9 0x2000101c1e3c000 y
 | (6,2,0),y=>nab4 9 0x8001023000 y
 | (7,0,1),y=>nab4 7 0x1022800 y
 | (8,1,0),y=>nab4 7 0x22800 y
 | (10,0,0),y=>if y=0 then 4 else 0
 | _,_=>0
theorem nz7D:highRules nn9w 10 0 5 5=true :=Kq
def nn9V:Tri→ℕ→ℤ
 | (0,3,1),y=>nab4 7 0x1000000404000090400482122400 y
 | (1,1,2),y=>nab4 8 0x80000100018183800586098d800 y
 | (1,4,0),y=>nab4 7 0x1000000300002800e2400 y
 | (2,2,1),y=>nab4 9 0x2000000c0800068243c36000 y
 | (3,0,2),y=>nab4 8 0x80008000830309000 y
 | (3,3,0),y=>nab4 8 0x80000280070f000 y
 | (4,1,1),y=>nab4 9 0x200010181a2d000 y
 | (5,2,0),y=>nab4 8 0x80038d800 y
 | (6,0,1),y=>nab4 7 0x1022400 y
 | (7,1,0),y=>nab4 7 0x22400 y
 | (9,0,0),y=>if y=0 then 4 else 0
 | _,_=>0
theorem nz7Q:highRules nn9V 9 0 4 4=true :=Kq
def nn9x:Tri→ℕ→ℤ
 | (2,4,0),y=>nab4 8 0x8000000200000480080c800 y
 | (3,2,1),y=>nab4 10 0x80000006028000801c170c8000 y
 | (4,0,2),y=>nab4 8 0x8000800083838c800 y
 | (4,3,0),y=>nab4 9 0x40000030002832000 y
 | (5,1,1),y=>nab4 9 0x2000101c1e3c000 y
 | (6,2,0),y=>nab4 9 0x8001023000 y
 | (7,0,1),y=>nab4 7 0x1022800 y
 | (8,1,0),y=>nab4 7 0x22800 y
 | (10,0,0),y=>if y=0 then 4 else 0
 | _,_=>0
theorem nz7E:highRules nn9x 10 0 6 6=true :=Kq
def nn9W:Tri→ℕ→ℤ
 | (1,4,0),y=>nab4 7 0x1000000300002800e2400 y
 | (2,2,1),y=>nab4 9 0x2000000c0800068243c36000 y
 | (3,0,2),y=>nab4 8 0x80008000830309000 y
 | (3,3,0),y=>nab4 8 0x80000280070f000 y
 | (4,1,1),y=>nab4 9 0x200010181a2d000 y
 | (5,2,0),y=>nab4 8 0x80038d800 y
 | (6,0,1),y=>nab4 7 0x1022400 y
 | (7,1,0),y=>nab4 7 0x22400 y
 | (9,0,0),y=>if y=0 then 4 else 0
 | _,_=>0
theorem nz7R:highRules nn9W 9 0 5 5=true :=Kq
def nn9F:Tri→ℕ→ℤ
 | (6,2,0),y=>nab4 12 0x90000000000090490000190491590b91593199d9000 y
 | (7,0,1),y=>nab4 10 0x90000002411000111841124491b4400 y
 | (8,1,0),y=>nab4 10 0x2400000091641116491b4400 y
 | (10,0,0),y=>nab4 7 0x4801226480 y
 | _,_=>0
theorem nz7K:highRules nn9F 10 1 8 5=true :=Kq
def nn9H:Tri→ℕ→ℤ
 | (10,0,0),y=>nab4 9 0x1000000000008000001008000208008201024000 y
 | _,_=>0
theorem nz7M:highRules nn9H 10 2 10 4=true :=Kq
end Aster71.Contact.Harvest
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 36000000
set_option maxRecDepth 30000
namespace Aster71.Contact.Harvest
def noa2:Tri→ℕ→ℤ
 | (7,1,0),y=>nab4 10 0x4018080200a0280c0300c04014050180601c0601e090240a8280c0380e03c11850150601c090000 y
 | (9,0,0),y=>nab4 10 0x201006018080200a02808030100401405018048180781e090200a0300c0320f0461205418880000 y
 | _,_=>0
theorem nem8:highRules noa2 9 4 8 2=true :=Kq
def nn9P:Tri→ℕ→ℤ
 | (10,0,0),y=>nab4 7 0x40810204081020408204081020408103060c183060c20408102050a142860c18387102400 y
 | _,_=>0
theorem nz7N:highRules nn9P 10 6 10 2=true :=Kq
def nn9y:Tri→ℕ→ℤ
 | (4,3,0),y=>nab4 9 0x40000030002832000 y
 | (5,1,1),y=>nab4 9 0x2000101c1e3c000 y
 | (6,2,0),y=>nab4 9 0x8001023000 y
 | (7,0,1),y=>nab4 7 0x1022800 y
 | (8,1,0),y=>nab4 7 0x22800 y
 | (10,0,0),y=>if y=0 then 4 else 0
 | _,_=>0
theorem nz7F:highRules nn9y 10 0 7 7=true :=Kq
def nn9X:Tri→ℕ→ℤ
 | (3,3,0),y=>nab4 8 0x80000280070f000 y
 | (4,1,1),y=>nab4 9 0x200010181a2d000 y
 | (5,2,0),y=>nab4 8 0x80038d800 y
 | (6,0,1),y=>nab4 7 0x1022400 y
 | (7,1,0),y=>nab4 7 0x22400 y
 | (9,0,0),y=>if y=0 then 4 else 0
 | _,_=>0
theorem nz7S:highRules nn9X 9 0 6 6=true :=Kq
def noa4:Tri→ℕ→ℤ
 | (9,0,0),y=>nab4 7 0x12244891224489224489122448993264c9942850a152a54b162e6080 y
 | _,_=>0
theorem nz71:highRules noa4 9 5 9 2=true :=Kq
def nn9G:Tri→ℕ→ℤ
 | (8,1,0),y=>nab4 10 0x2400000091641116491b4400 y
 | (10,0,0),y=>nab4 7 0x4801226480 y
 | _,_=>0
theorem nz7L:highRules nn9G 10 1 9 6=true :=Kq
def nn98:Tri→ℕ→ℤ
 | (9,0,0),y=>nab4 8 0x8000000000800000808000838083838e000 y
 | _,_=>0
theorem nz70:highRules nn98 9 2 9 3=true :=Kq
def nn9z:Tri→ℕ→ℤ
 | (6,2,0),y=>nab4 9 0x8001023000 y
 | (7,0,1),y=>nab4 7 0x1022800 y
 | (8,1,0),y=>nab4 7 0x22800 y
 | (10,0,0),y=>if y=0 then 4 else 0
 | _,_=>0
theorem nz7G:highRules nn9z 10 0 8 8=true :=Kq
def nn9Y:Tri→ℕ→ℤ
 | (5,2,0),y=>nab4 8 0x80038d800 y
 | (6,0,1),y=>nab4 7 0x1022400 y
 | (7,1,0),y=>nab4 7 0x22400 y
 | (9,0,0),y=>if y=0 then 4 else 0
 | _,_=>0
theorem nz7T:highRules nn9Y 9 0 7 7=true :=Kq
def nn9C:Tri→ℕ→ℤ
 | (10,0,0),y=>nab4 7 0x4801226480 y
 | _,_=>0
theorem nz7J:highRules nn9C 10 1 10 7=true :=Kq
def nn95:Tri→ℕ→ℤ
 | (9,0,0),y=>nab4 7 0x4801226080 y
 | _,_=>0
theorem nz7Y:highRules nn95 9 1 9 6=true :=Kq
end Aster71.Contact.Harvest
end
end
section
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 36000000
set_option maxRecDepth 30000
namespace Aster71.Contact.Harvest
def nn9K:Tri→ℕ→ℤ
 | (0,2,2),y=>nab4 10 0x20000000002419000000200002000060000241902008080080600006019080201201806019104501206806041260680e04138038384e038400b4400 y
 | (0,5,0),y=>nab4 8 0x911090909000909092121211911190019513921291931117141113931693909593939390071009100 y
 | (1,0,3),y=>nab4 10 0x2400000090002100000024000240008409000210240908409084091442108421144211442128451144a1144a1284a1464a146519705c1706a1f0400 y
 | (1,3,1),y=>nab4 12 0x200000000000110610000100480180400180700180090510600780f80780b00480700291501501e81080c80181212d02682781380c14983181480495e81f8429540381000e11000 y
 | (2,1,2),y=>nab4 14 0x64000000002100440a9000000900c401100e4019028405100c410100e4051032406903c40910844169038411108441510a841e115042310a444810d0462111c454923c47112064a114364e0149857a19d84000 y
 | (2,4,0),y=>nab4 13 0x10000000000000001840000190000064010019020006403207901480c407002900801240520a9014804413003903883c44d205001c01c01a22c909400243b23410c409a51f20714d09f872a2000 y
 | (3,2,1),y=>nab4 15 0x2000000000021005205440000020009000c0020003000000044010819100e0028006800a0009000c00d881a102c0058007800c003020604430828003400484090889105c00204484889100e02304ea888c13b827e067608000 y
 | (4,0,2),y=>nab4 13 0x880000000110048124000009010804405201903080e4052091014810411205905481e42820f105083442d21090e485a46521910f48c244d24011948f44bc24f12d89c055729a1620bf072a2000 y
 | (4,3,0),y=>nab4 15 0x800000000000000000404000001900500064014001900e0006400c81190000002405c000900800124068814900e001c00a4000902320644360819001d000600bc872105900184354879903f01ce4ccc8541348269064188000 y
 | (5,1,1),y=>nab4 15 0x2200000000021004203c4000001000100060004001800a200a40148151004000e00040038008200640f0819900a0014003c8019042207243b0805000720b24114882101120b244dc88c907722924d3c8c4138027e063288000 y
 | (6,2,0),y=>nab4 15 0x50000000000000000036400000090040002401000090090002400480e10020004004400100070006406080f100e001c0074002001b204242e88140019000a407c85f1041001442f8861902301884b4485412d825e860588000 y
 | (7,0,1),y=>nab4 13 0x4800000000900480c4000000004800001200001080440220510048024042009014806410207101080840b2031050824438205103083c418221105884445122610c48b64cc23813809f861c2000 y
 | (8,1,0),y=>nab4 13 0x4000000000000001240000000040000010000008000000004900400200400080080000082049010008007001002081243e205001c00640821f104000643e21f101c07c4f521c13d49f86d02000 y
 | (10,0,0),y=>nab4 10 0x90000000000000000000000009000000000000000024090000000000024090e4000000902439000090e4390243938439384e1a8400 y
 | _,_=>0
theorem nem3:highRules nn9K 10 3 4 1=true :=Kq
def nn9T:Tri→ℕ→ℤ
 | (10,0,0),y=>nab4 4 0x999999999999999999999999999999999999999999999999999990 y
 | _,_=>0
theorem nz7O:highRules nn9T 10 9 10 1=true :=Kq
def nn9A:Tri→ℕ→ℤ
 | (8,1,0),y=>nab4 7 0x22800 y
 | (10,0,0),y=>if y=0 then 4 else 0
 | _,_=>0
theorem nz7H:highRules nn9A 10 0 9 9=true :=Kq
def nn9Z:Tri→ℕ→ℤ
 | (7,1,0),y=>nab4 7 0x22400 y
 | (9,0,0),y=>if y=0 then 4 else 0
 | _,_=>0
theorem nz7U:highRules nn9Z 9 0 8 8=true :=Kq
def nn9u:Tri→ℕ→ℤ
 | (10,0,0),y=>if y=0 then 4 else 0
 | _,_=>0
theorem nz7B:highRules nn9u 10 0 10 10=true :=Kq
def nn90:Tri→ℕ→ℤ
 | (9,0,0),y=>if y=0 then 4 else 0
 | _,_=>0
theorem nz7V:highRules nn90 9 0 9 9=true :=Kq
end Aster71.Contact.Harvest
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 36000000
set_option maxRecDepth 30000
namespace Aster71.Contact.Harvest
def nn9M:Tri→ℕ→ℤ
 | (0,5,0),y=>nab4 11 0x90000440c8210521040000802000004821042104288790300600c011072184448b1080060088511723a4b0858042264749b1060304d8a010e27e5c09c17e2fc790800 y
 | (1,3,1),y=>nab4 10 0x2408084080801010040000110c4110a41010420180600c449224311043008480284a138441044a0281413c4f1000c8784f1144f08c439621c170000f0000 y
 | (2,1,2),y=>nab4 12 0x80000280100000400180a80000080200100380180900500200c00180300780480a80601500d80600901200c01700f02800f01402301902a81e02583c02d03483f05e85406207e0b40000 y
 | (2,4,0),y=>nab4 14 0x44021010405101840a102441010020010002402102040a104e4141050421100c000902440c107241e10d4432100a00c108a425911444311ae40a10aa455115448490b4464129449d91c04bd14444d914d056818524000 y
 | (3,2,1),y=>nab4 14 0x18008004001800e003c02a0004402100a40000100080048016006403800184049000006006001e01080460030400005401e013805402a800a106405001680be003c05a032a0d201500dc86900e007001d40d5c0000 y
 | (4,0,2),y=>nab4 12 0x80000200100000380180900080100280180400200900580280c00300480900600c00781600f00900c01500f01a01202a81401902801e02f82582d04383483f0498690620700900ca8000 y
 | (4,3,0),y=>nab4 13 0x5203104082241220d105c818402000802081442021110f887843a222901001842d218117c8bc48a23f1030878480240130896e4dc2231280a084fa29892f8a765a42c315e8bf06293341a80ea87de2000 y
 | (5,1,1),y=>nab4 15 0x8001800a00160030012002100cc000880110020008005000b003e007800e804800062006006c00f005500a8031805d0000004801b003600ef01c8076001400820244046010c0096029409d812c017a056a12b418805080b4025f80000 y
 | (6,2,0),y=>nab4 12 0x210210610610610610590e00080000410410c10c11291211190610000611211211e91e11c11a10811812b12a93012e10a11e13714614412814395a14b14617016910e18c13816c1348000 y
 | (7,0,1),y=>nab4 13 0x10008010008004006002c0400000000008004008004005802a014018000000600c006007c03c044020001002002901401500a00a000a00c80d006405c80f00f00dc06902301ea19c08c07003f03480000 y
 | (8,1,0),y=>nab4 12 0x90090190190190000000c80000000110110310310310310310780000190490490610610280280210610910910290291e00790c10790791680f10c90f00f01190785400004983f0d20000 y
 | (10,0,0),y=>nab4 10 0x80203000000000000000002008020300000000000020080c03000000020080c0302a000020300c0a8020302a0a80c0a8700a8701c0fc000 y
 | _,_=>0
theorem nb5I:highRules nn9M 10 4 5 1=true:=by decide+kernel
def nn9O:Tri→ℕ→ℤ
 | (8,1,0),y=>nab4 10 0x4419084210a4290c4310c4390c44114451184611c47118479244912a4a9304a1304e1385013c51950541545816c5c17e641b4400 y
 | (10,0,0),y=>nab4 10 0x241106419084210a4290a43108431104411445118461124611e479244912a481284c1304e1324f146519485516058970601a2400 y
 | _,_=>0
theorem nb5J:highRules nn9O 10 5 9 2=true:=by decide+kernel
end Aster71.Contact.Harvest
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 36000000
set_option maxRecDepth 30000
namespace Aster71.Contact.Harvest
def noa9:Tri→ℕ→ℤ
 | (0,3,1),y=>if y=99 then 4 else 0
 | (1,1,2),y=>if y=144 then 4 else 0
 | (1,4,0),y=>if y=45 then -4 else 0
 | (2,2,1),y=>if y=90 then -4 else 0
 | (3,0,2),y=>if y=135 then -4 else 0
 | (3,3,0),y=>if y=36 then 4 else 0
 | (4,1,1),y=>if y=81 then 4 else 0
 | (5,2,0),y=>if y=27 then -4 else 0
 | (6,0,1),y=>if y=72 then -4 else 0
 | (7,1,0),y=>if y=18 then 4 else 0
 | (9,0,0),y=>if y=9 then -4 else 0
 | _,_=>0
theorem nz74:highRules noa9 9 9 4 0=true:=by decide+kernel
def nn9S:Tri→ℕ→ℤ
 | (8,1,0),y=>nab4 7 0x410306102050a143060e0818408142860c1838308142860c1c3840a183070e202860e1c4060e204071024409122800 y
 | (10,0,0),y=>nab4 7 0x82040c18408102850c0410306102050a1430206102050a1830308142860c1c2050c183850c1c3860e20388102400 y
 | _,_=>0
theorem nem4:highRules nn9S 10 8 9 1=true:=by decide+kernel
end Aster71.Contact.Harvest
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 36000000
set_option maxRecDepth 30000
namespace Aster71.Contact.Harvest
def nn9I:Tri→ℕ→ℤ
 | (0,2,2),y=>nab4 12 0x90000190000080100000090290110290000210200210410910390290300900a10b90e90310b81991110290e0291029390221400240e10000 y
 | (0,5,0),y=>nab4 10 0x200002400000000200000009044000200008021044000202010400100200c4402c0402c12090000 y
 | (1,0,3),y=>nab4 12 0x80000200080000180000080280100380100780300200400a80500a80481100a00d81980d81601c01e82e81b03983604786005208a0b40000 y
 | (1,3,1),y=>nab4 14 0x44000008400000000200044019012402100e400000800400184081034405100a00600880141046409900c02980a040c10b003100a8431032c01c03800fc0b400000 y
 | (2,1,2),y=>nab4 14 0x2000000800100040050002001000c0018014003003800b80100060038009005e01380f000f005402c808a05300a403b81ec06c018409904e80d805c81d40f780000 y
 | (2,4,0),y=>nab4 13 0x1000000000000080000000000010000016000000400000b0020058000039000002c07001601c805007009c01c819013812808d04a04803840000 y
 | (3,2,1),y=>nab4 15 0xc800000a2000000000500022008403c803100d2000000000a0010203040bc8081009003c025801e1038204e40480618080204442dc078008821c80f280480448090038400000 y
 | (4,0,2),y=>nab4 13 0x100000100020010020000002005001001c0060100050010010015005806402403300a007006e02402480e408c07a03101f0130108076050036032a0000 y
 | (4,3,0),y=>nab4 14 0x80000000000000200000000000008000003600000000000018002003600000b80000018022803602e003002281c002e00fc07004280c404281ce0e100000 y
 | (5,1,1),y=>nab4 15 0x480000042000000000300000002401480110052000000000600042010404880310060024015000a1015201e40300388030201441900470034210408d002c0288051021c00000 y
 | (6,2,0),y=>nab4 14 0x2000000000000000000000000000200000140000000000000600080140000068000000600c001401a000c00c00d201a005403482a005402a00fc09d80000 y
 | (7,0,1),y=>nab4 12 0x80000000000000000000080100000000000000100180700000000100180980000180980c00180c02e80c0360360b40000 y
 | (8,1,0),y=>nab4 12 0x80000000000000000080000600000000100080600000100900600180902b80c02b8360b40000 y
 | (10,0,0),y=>nab4 9 0x1000000000008000001008000208008201024000 y
 | _,_=>0
theorem ncX9:highRules nn9I 10 2 4 2=true:=by decide+kernel
def nn9J:Tri→ℕ→ℤ
 | (4,3,0),y=>nab4 14 0x28012006001a0098009403801f00f005e01c8077001105502480c8045404c045018e079c1380a203300c184d4174096c0000 y
 | (5,1,1),y=>nab4 12 0x90000310000050090250110410000b502103d0b90510bd0910e12090c51c12313f14293f17e1bd1000 y
 | (6,2,0),y=>nab4 14 0x140090030011004c004401c00f007803300e4064000902a014006802cc024024410704700a406102b8076038a11709480000 y
 | (7,0,1),y=>nab4 11 0x40080200680c00a010000100080901e809018064100110220103e82c082104b08e91d29c688800 y
 | (8,1,0),y=>nab4 12 0x80000000000000000080000600000000100080600000100900600180902b80c02b8360b40000 y
 | (10,0,0),y=>nab4 9 0x1000000000008000001008000208008201024000 y
 | _,_=>0
theorem ncY0:highRules nn9J 10 2 7 3=true:=by decide+kernel
end Aster71.Contact.Harvest
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 36000000
set_option maxRecDepth 30000
namespace Aster71.Contact.Harvest
def nn9B:Tri→ℕ→ℤ
 | (0,2,2),y=>if y=154 then 4 else 0
 | (0,5,0),y=>if y=55 then -4 else 0
 | (1,0,3),y=>if y=199 then 4 else 0
 | (1,3,1),y=>if y=100 then -4 else 0
 | (2,1,2),y=>if y=145 then -4 else 0
 | (2,4,0),y=>if y=46 then 4 else 0
 | (3,2,1),y=>if y=91 then 4 else 0
 | (4,0,2),y=>if y=136 then 4 else 0
 | (4,3,0),y=>if y=37 then -4 else 0
 | (5,1,1),y=>if y=82 then -4 else 0
 | (6,2,0),y=>if y=28 then 4 else 0
 | (7,0,1),y=>if y=73 then 4 else 0
 | (8,1,0),y=>if y=19 then -4 else 0
 | (10,0,0),y=>if y=10 then 4 else 0
 | _,_=>0
theorem nz7I:highRules nn9B 10 10 4 0=true:=by decide+kernel
end Aster71.Contact.Harvest
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 31000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Harvest
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{u m t j i b:ℕ}{x y ν:Shape}{α β:k}{G H:Form k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "Poly" => Scalar7109.Discs.Biv k
variable{n r:ℕ}
open Scalar7109.Discs Disc18.Triad18
open Disc18.Hexa18
def naF4:ℕ→ℕ→ℕ
 | 9,4=>4
 | 9,5=>4
 | 9,6=>4
 | 9,7=>4
 | 9,8=>4
 | 9,9=>5
 | 10,4=>4
 | 10,5=>4
 | 10,6=>4
 | 10,7=>5
 | 10,8=>5
 | 10,9=>5
 | 10,10=>5
 | _,_=>0
def naM8:ℕ→ℕ→ℕ
 | 9,4=>4
 | 9,5=>5
 | 9,6=>6
 | 9,7=>6
 | 9,8=>6
 | 9,9=>7
 | 10,4=>4
 | 10,5=>5
 | 10,6=>6
 | 10,7=>6
 | 10,8=>6
 | 10,9=>7
 | 10,10=>7
 | _,_=>0
def naM9:ℕ→ℕ→ℕ
 | 9,4=>4
 | 9,5=>5
 | 9,6=>6
 | 9,7=>6
 | 9,8=>6
 | 9,9=>7
 | 10,4=>4
 | 10,5=>5
 | 10,6=>6
 | 10,7=>6
 | 10,8=>7
 | 10,9=>7
 | 10,10=>8
 | _,_=>0
def naN0:ℕ→ℕ→ℕ
 | 9,4=>4
 | 9,5=>5
 | 9,6=>6
 | 9,7=>7
 | 9,8=>8
 | 9,9=>9
 | 10,4=>4
 | 10,5=>5
 | 10,6=>6
 | 10,7=>7
 | 10,8=>7
 | 10,9=>9
 | 10,10=>9
 | _,_=>0
def naN1:ℕ→ℕ→ℕ
 | 9,4=>4
 | 9,5=>5
 | 9,6=>6
 | 9,7=>7
 | 9,8=>8
 | 9,9=>9
 | 10,4=>4
 | 10,5=>5
 | 10,6=>6
 | 10,7=>7
 | 10,8=>8
 | 10,9=>9
 | 10,10=>10
 | _,_=>0
theorem raised_single[CharP k 2130706433]{h:Poly}
  (hu:u=9∨u=10)(hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hm:Precision α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0)
  (hn:4≤n)(hn':n≤u)
  (hmin:∀x∈H.support,ord x=u→n≤size (pos x)):
  let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
  m≤ν.degree+z+j∧m+naF4 u n≤ν.degree+2*z+j∧2*m+naM8 u n≤2*(ν.degree+j)+3*z∧m+naM9 u n≤ν.degree+3*z+j∧3*m+naN0 u n≤3*(ν.degree+j)+4*z∧m+naN1 u n≤ν.degree+4*z+j:=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have liftRow {p l r:ℕ} {T:Tri→ℕ→ℤ} (ht:highRules T u l p r=true) (hp:p≤n) (hr:r≤u)
   (hx:z≤l∨u≤l):m+r≤ν.degree+z+j:=
  special_bound_high (by omega:u≤10) hν hw hH he hm hj (fun x h h'=>hp.trans (hmin x h h')) ht hr hx
 change m≤ν.degree+z+j∧m+naF4 u n≤ν.degree+2*z+j∧2*m+naM8 u n≤2*(ν.degree+j)+3*z∧m+naM9 u n≤ν.degree+3*z+j∧3*m+naN0 u n≤3*(ν.degree+j)+4*z∧m+naN1 u n≤ν.degree+4*z+j
 rcases hu with rfl|rfl
 · have h₀:=liftRow nz74 hn Dp (by omega)
   interval_cases n
   · norm_num[naF4,naM8,naM9,naN0,naN1]
     by_cases h0:z=0
     · have hx:=liftRow nz7Q Dp Dp (by omega)
       omega
     by_cases h1:z=1
     · have hx:=liftRow nem5 Dp Dp (by omega)
       omega
     by_cases h2:z=2
     · have hx:=liftRow nby6 Dp Dp (by omega)
       omega
     by_cases h3:z=3
     · have hx:=liftRow nem7 Dp Dp (by omega)
       omega
     omega
   · norm_num[naF4,naM8,naM9,naN0,naN1]
     by_cases h0:z=0
     · have hx:=liftRow nz7R Dp Dp (by omega)
       omega
     by_cases h1:z=1
     · have hx:=liftRow nem5 Dp Dp (by omega)
       omega
     by_cases h2:z=2
     · have hx:=liftRow nby6 Dp Dp (by omega)
       omega
     by_cases h3:z=3
     · have hx:=liftRow nem7 Dp Dp (by omega)
       omega
     by_cases h4:z=4
     · have hx:=liftRow ncY4 Dp Dp (by omega)
       omega
     omega
   · norm_num[naF4,naM8,naM9,naN0,naN1]
     by_cases h0:z=0
     · have hx:=liftRow nz7S Dp Dp (by omega)
       omega
     by_cases h1:z=1
     · have hx:=liftRow nem6 Dp Dp (by omega)
       omega
     by_cases h2:z=2
     · have hx:=liftRow nby6 Dp Dp (by omega)
       omega
     by_cases h3:z=3
     · have hx:=liftRow nb5K Dp Dp (by omega)
       omega
     by_cases h4:z=4
     · have hx:=liftRow ncY4 Dp Dp (by omega)
       omega
     by_cases h5:z=5
     · have hx:=liftRow ncY5 Dp Dp (by omega)
       omega
     omega
   · norm_num[naF4,naM8,naM9,naN0,naN1]
     by_cases h0:z=0
     · have hx:=liftRow nz7T Dp Dp (by omega)
       omega
     by_cases h1:z=1
     · have hx:=liftRow nem6 Dp Dp (by omega)
       omega
     by_cases h2:z=2
     · have hx:=liftRow nby6 Dp Dp (by omega)
       omega
     by_cases h3:z=3
     · have hx:=liftRow nb5K Dp Dp (by omega)
       omega
     by_cases h4:z=4
     · have hx:=liftRow ncY4 Dp Dp (by omega)
       omega
     by_cases h5:z=5
     · have hx:=liftRow ncY5 Dp Dp (by omega)
       omega
     by_cases h6:z=6
     · have hx:=liftRow ncY6 Dp Dp (by omega)
       omega
     omega
   · norm_num[naF4,naM8,naM9,naN0,naN1]
     by_cases h0:z=0
     · have hx:=liftRow nz7U Dp Dp (by omega)
       omega
     by_cases h1:z=1
     · have hx:=liftRow nz7X Dp Dp (by omega)
       omega
     by_cases h2:z=2
     · have hx:=liftRow nby6 Dp Dp (by omega)
       omega
     by_cases h3:z=3
     · have hx:=liftRow nb5K Dp Dp (by omega)
       omega
     by_cases h4:z=4
     · have hx:=liftRow nem8 Dp Dp (by omega)
       omega
     by_cases h5:z=5
     · have hx:=liftRow ncY5 Dp Dp (by omega)
       omega
     by_cases h6:z=6
     · have hx:=liftRow ncY6 Dp Dp (by omega)
       omega
     by_cases h7:z=7
     · have hx:=liftRow nem9 Dp Dp (by omega)
       omega
     omega
   · norm_num[naF4,naM8,naM9,naN0,naN1]
     by_cases h0:z=0
     · have hx:=liftRow nz7V Dp Dp (by omega)
       omega
     by_cases h1:z=1
     · have hx:=liftRow nz7Y Dp Dp (by omega)
       omega
     by_cases h2:z=2
     · have hx:=liftRow nz70 Dp Dp (by omega)
       omega
     by_cases h3:z=3
     · have hx:=liftRow nb5K Dp Dp (by omega)
       omega
     by_cases h4:z=4
     · have hx:=liftRow nem8 Dp Dp (by omega)
       omega
     by_cases h5:z=5
     · have hx:=liftRow nz71 Dp Dp (by omega)
       omega
     by_cases h6:z=6
     · have hx:=liftRow ncY6 Dp Dp (by omega)
       omega
     by_cases h7:z=7
     · have hx:=liftRow nem9 Dp Dp (by omega)
       omega
     by_cases h8:z=8
     · have hx:=liftRow nz72 Dp Dp (by omega)
       omega
     omega
 · have h₀:=liftRow nz7I hn Dp (by omega)
   interval_cases n
   · norm_num[naF4,naM8,naM9,naN0,naN1]
     by_cases h0:z=0
     · have hx:=liftRow nz7C Dp Dp (by omega)
       omega
     by_cases h1:z=1
     · have hx:=liftRow nem1 Dp Dp (by omega)
       omega
     by_cases h2:z=2
     · have hx:=liftRow ncX9 Dp Dp (by omega)
       omega
     by_cases h3:z=3
     · have hx:=liftRow nem3 Dp Dp (by omega)
       omega
     omega
   · norm_num[naF4,naM8,naM9,naN0,naN1]
     by_cases h0:z=0
     · have hx:=liftRow nz7D Dp Dp (by omega)
       omega
     by_cases h1:z=1
     · have hx:=liftRow nem1 Dp Dp (by omega)
       omega
     by_cases h2:z=2
     · have hx:=liftRow ncX9 Dp Dp (by omega)
       omega
     by_cases h3:z=3
     · have hx:=liftRow nem3 Dp Dp (by omega)
       omega
     by_cases h4:z=4
     · have hx:=liftRow nb5I Dp Dp (by omega)
       omega
     omega
   · norm_num[naF4,naM8,naM9,naN0,naN1]
     by_cases h0:z=0
     · have hx:=liftRow nz7E Dp Dp (by omega)
       omega
     by_cases h1:z=1
     · have hx:=liftRow nem2 Dp Dp (by omega)
       omega
     by_cases h2:z=2
     · have hx:=liftRow ncX9 Dp Dp (by omega)
       omega
     by_cases h3:z=3
     · have hx:=liftRow nby5 Dp Dp (by omega)
       omega
     by_cases h4:z=4
     · have hx:=liftRow nb5I Dp Dp (by omega)
       omega
     by_cases h5:z=5
     · have hx:=liftRow ncY1 Dp Dp (by omega)
       omega
     omega
   · norm_num[naF4,naM8,naM9,naN0,naN1]
     by_cases h0:z=0
     · have hx:=liftRow nz7F Dp Dp (by omega)
       omega
     by_cases h1:z=1
     · have hx:=liftRow nem2 Dp Dp (by omega)
       omega
     by_cases h2:z=2
     · have hx:=liftRow ncY0 Dp Dp (by omega)
       omega
     by_cases h3:z=3
     · have hx:=liftRow nby5 Dp Dp (by omega)
       omega
     by_cases h4:z=4
     · have hx:=liftRow nb5I Dp Dp (by omega)
       omega
     by_cases h5:z=5
     · have hx:=liftRow ncY1 Dp Dp (by omega)
       omega
     by_cases h6:z=6
     · have hx:=liftRow ncY2 Dp Dp (by omega)
       omega
     omega
   · norm_num[naF4,naM8,naM9,naN0,naN1]
     by_cases h0:z=0
     · have hx:=liftRow nz7G Dp Dp (by omega)
       omega
     by_cases h1:z=1
     · have hx:=liftRow nz7K Dp Dp (by omega)
       omega
     by_cases h2:z=2
     · have hx:=liftRow ncY0 Dp Dp (by omega)
       omega
     by_cases h3:z=3
     · have hx:=liftRow nby5 Dp Dp (by omega)
       omega
     by_cases h4:z=4
     · have hx:=liftRow nb5I Dp Dp (by omega)
       omega
     by_cases h5:z=5
     · have hx:=liftRow ncY1 Dp Dp (by omega)
       omega
     by_cases h6:z=6
     · have hx:=liftRow ncY2 Dp Dp (by omega)
       omega
     by_cases h7:z=7
     · have hx:=liftRow ncY3 Dp Dp (by omega)
       omega
     omega
   · norm_num[naF4,naM8,naM9,naN0,naN1]
     by_cases h0:z=0
     · have hx:=liftRow nz7H Dp Dp (by omega)
       omega
     by_cases h1:z=1
     · have hx:=liftRow nz7L Dp Dp (by omega)
       omega
     by_cases h2:z=2
     · have hx:=liftRow ncY0 Dp Dp (by omega)
       omega
     by_cases h3:z=3
     · have hx:=liftRow nby5 Dp Dp (by omega)
       omega
     by_cases h4:z=4
     · have hx:=liftRow nb5J Dp Dp (by omega)
       omega
     by_cases h5:z=5
     · have hx:=liftRow nb5J Dp Dp (by omega)
       omega
     by_cases h6:z=6
     · have hx:=liftRow ncY2 Dp Dp (by omega)
       omega
     by_cases h7:z=7
     · have hx:=liftRow ncY3 Dp Dp (by omega)
       omega
     by_cases h8:z=8
     · have hx:=liftRow nem4 Dp Dp (by omega)
       omega
     omega
   · norm_num[naF4,naM8,naM9,naN0,naN1]
     by_cases h0:z=0
     · have hx:=liftRow nz7B Dp Dp (by omega)
       omega
     by_cases h1:z=1
     · have hx:=liftRow nz7J Dp Dp (by omega)
       omega
     by_cases h2:z=2
     · have hx:=liftRow nz7M Dp Dp (by omega)
       omega
     by_cases h3:z=3
     · have hx:=liftRow nby5 Dp Dp (by omega)
       omega
     by_cases h4:z=4
     · have hx:=liftRow nb5J Dp Dp (by omega)
       omega
     by_cases h5:z=5
     · have hx:=liftRow nb5J Dp Dp (by omega)
       omega
     by_cases h6:z=6
     · have hx:=liftRow nz7N Dp Dp (by omega)
       omega
     by_cases h7:z=7
     · have hx:=liftRow ncY3 Dp Dp (by omega)
       omega
     by_cases h8:z=8
     · have hx:=liftRow nem4 Dp Dp (by omega)
       omega
     by_cases h9:z=9
     · have hx:=liftRow nz7O Dp Dp (by omega)
       omega
     omega
theorem raised_local[CharP k 2130706433]{h:Poly}
  (hu:u=9∨u=10)(hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))(hne:h≠0)
  (hm:Precision α β H m)
  (hn:4≤n)(hn':n≤u)
  (hmin:∀x∈H.support,ord x=u→n≤size (pos x)):
  m≤ν.degree+level α β 1 h∧m+naF4 u n≤ν.degree+level α β 2 h ∧
  2*m+naM8 u n≤2*ν.degree+mid α β h ∧
  m+naM9 u n≤ν.degree+level α β 3 h∧3*m+naN0 u n≤3*ν.degree+narrow α β h ∧
  m+naN1 u n≤ν.degree+level α β 4 h:=by
 refine⟨?_,?_,?_,?_,?_,?_⟩
 · obtain⟨j,hj,hh⟩:=attained hne α β 1
   rw[hh]
   have ht:=(raised_single hu hν hw hH he hm hj hn hn' hmin).1
   omega
 · obtain⟨j,hj,hh⟩:=attained hne α β 2
   rw[hh]
   have ht:=(raised_single hu hν hw hH he hm hj hn hn' hmin).2.1
   omega
 · obtain⟨j,hj,hh⟩:=mid_attain hne α β
   rw[hh]
   have ht:=(raised_single hu hν hw hH he hm hj hn hn' hmin).2.2.1
   omega
 · obtain⟨j,hj,hh⟩:=attained hne α β 3
   rw[hh]
   have ht:=(raised_single hu hν hw hH he hm hj hn hn' hmin).2.2.2.1
   omega
 · obtain⟨j,hj,hh⟩:=narrow_attain hne α β
   rw[hh]
   have ht:=(raised_single hu hν hw hH he hm hj hn hn' hmin).2.2.2.2.1
   omega
 · obtain⟨j,hj,hh⟩:=attained hne α β 4
   rw[hh]
   have ht:=(raised_single hu hν hw hH he hm hj hn hn' hmin).2.2.2.2.2
   omega
end Aster71.Contact.Harvest
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Broad19
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Disc18 High19 Koala73.Pivot7101
open scoped Classical Pointwise
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{H:Form k}{ν:Shape}{μ:I→ℕ}
 {u b j q n d a r p w c:ℕ}
def minOrder(H:Form k)(u n:ℕ):=
 ∀x∈H.support,ord x=u→n≤Harvest.size (Harvest.pos x)
theorem exists_minimal(hH:H≠0)(hu:Raw.index H=u)(hr:u=9∨u=10)(hx₃:H.degreeOf 3=2):
  ∃ν:Shape,ν 0=0∧ord ν=u∧fiber H ν≠0 ∧
   4≤ν.degree∧ν.degree≤u∧ν.degree≤H.totalDegree∧minOrder H u ν.degree:=by
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (MvPolynomial.support_nonempty.mpr hH) ord
 have hw:ord x=u:=he.symm.trans hu
 let T:=H.support.filter (fun y=>ord y=u)
 obtain⟨y,hy,hmin⟩:=exists_min_image T (fun y=>Harvest.size (Harvest.pos y))
  ⟨x,mem_filter.mpr ⟨hx,hw⟩⟩
 obtain⟨hy,hv⟩:=mem_filter.mp hy
 have ht:(y.erase 0).degree=Harvest.size (Harvest.pos y):=by
  simp[deg_eq,Harvest.size,Harvest.pos]
 refine⟨y.erase 0,Finsupp.erase_same ..,by simpa[ord_eq] using hv,erase_ne hy,?_⟩
 rw[ht]
 have hr:minOrder H u (Harvest.size (Harvest.pos y)):=
  fun z hz ht=>hmin z (mem_filter.mpr ⟨hz,ht⟩)
 have hc:y 3≤H.degreeOf 3:=MvPolynomial.degreeOf_le_iff.mp le_rfl y hy
 rw[ord_eq] at hv
 have hm:y.degree≤H.totalDegree:=MvPolynomial.le_totalDegree hy
 rw[deg_eq] at hm
 refine⟨?_,?_,?_,hr⟩<;>simp only[Harvest.size,Harvest.pos]<;>omega
open Harvest (naF4 naM8 naM9 naN0 naN1)
open BoxOrder19 (norm)
def bar(b u n a r p o f g w c:ℕ):AffineBar:=
 ⟨norm a r p o f g,(r*naF4 u n+p*naM8 u n+o*naM9 u n+f*naN0 u n+g*naN1 u n)*262144+w*(132178*b),w,
  norm a r p o f g*n*262144+c*(b-n)⟩
def Handles(ρ:K →+* k)(fam:Family)(H:Form k)(μ:I→ℕ)(u:ℕ)(ν:Shape):Prop:=
 ∀{d a r p o f g w c:ℕ},Hexa18.Net 132178 d a r p o f g w c →
  H.totalDegree≤d+ν.degree →
  Hexa18.Line (grid ρ) (word ρ fam) 132178 a r p o f g w c (fiber H ν) →
  w*132178≤c→(bar H.totalDegree u ν.degree a r p o f g w c).Pays (altitude 132178 H) (∑i,μ i)
include E in
theorem basis(hh:H≠0)(hy:Raw.index H=u)(hu:u=9∨u=10)(hx₃:H.degreeOf 3=2)
  (hm:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i)):
  ∃ν:Shape,4≤ν.degree∧ν.degree≤u∧ν.degree≤H.totalDegree∧Handles ρ fam H μ u ν:=by
 obtain⟨ν,hν,hw,hf,hn,hn',hb,hmin⟩:=exists_minimal hh hy hu hx₃
 refine⟨ν,hn,hn',hb,?_⟩
 intro d a r p o f g w c h hd hl hc
 have hx (i:I):=Harvest.raised_local hu hν hw hy (fiber_coeff H ν) hf (hm i) hn hn' hmin
 have htwo:(3*naF4 u ν.degree+2)/3=naF4 u ν.degree:=by omega
 have hh:LocalLaw (grid ρ) (word ρ fam) μ H ν (3*naF4 u ν.degree):=by
  intro i
  rw[htwo]
  exact⟨(hx i).1,(hx i).2.1⟩
 have ht:=Hexa18.disc_total_rate E (grid_inj ρ) IRSProfile.card_index h hf hd hl hc hh
  (fun i=>(hx i).2.2.1) (fun i=>(hx i).2.2.2.1)
  (fun i=>(hx i).2.2.2.2.1) (fun i=>(hx i).2.2.2.2.2)
 simpa only[bar,AffineBar.Pays,BoxOrder19.norm,htwo,add_assoc] using ht
end Aster71.Contact.Broad19
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 36000000
set_option maxRecDepth 30000
namespace Aster71.Contact.Harvest
def nn9U:Tri→ℕ→ℤ
 | (0,0,3),y=>if y=0 then 12 else if y=1 then 12 else if y=11 then 12 else if y=2 then 12 else if y=12 then 12 else if y=3 then 4 else if y=22 then 12 else if y=13 then 4 else if y=23 then 4 else if y=33 then 4 else 0
 | (0,3,1),y=>if y=0 then 36 else if y=1 then 36 else if y=11 then 8 else if y=2 then 36 else if y=12 then 8 else if y=3 then 36 else if y=13 then 8 else if y=4 then 16 else if y=14 then 4 else 0
 | (1,1,2),y=>if y=0 then 108 else if y=1 then 76 else if y=11 then 48 else if y=2 then 44 else if y=12 then 28 else if y=3 then 12 else if y=22 then 12 else if y=13 then 8 else if y=23 then 4 else 0
 | (1,4,0),y=>if y=0 then 36 else if y=1 then 28 else if y=2 then 20 else if y=3 then 12 else if y=4 then 4 else 0
 | (2,2,1),y=>if y=0 then 216 else if y=1 then 120 else if y=11 then 36 else if y=2 then 52 else if y=12 then 16 else if y=3 then 12 else if y=13 then 4 else 0
 | (3,0,2),y=>if y=0 then 72 else if y=1 then 24 else if y=11 then 24 else if y=2 then 4 else if y=12 then 4 else if y=22 then 4 else 0
 | (3,3,0),y=>if y=0 then 120 else if y=1 then 56 else if y=2 then 20 else if y=3 then 4 else 0
 | (4,1,1),y=>if y=0 then 180 else if y=1 then 52 else if y=11 then 24 else if y=2 then 8 else if y=12 then 4 else 0
 | (5,2,0),y=>if y=0 then 108 else if y=1 then 28 else if y=2 then 4 else 0
 | (6,0,1),y=>if y=0 then 36 else if y=1 then 4 else if y=11 then 4 else 0
 | (7,1,0),y=>if y=0 then 36 else if y=1 then 4 else 0
 | (9,0,0),y=>if y=0 then 4 else 0
 | _,_=>0
theorem nz7P:highRules nn9U 9 0 3 3=true:=by decide+kernel
def nn91:Tri→ℕ→ℤ
 | (0,0,3),y=>if y=0 then -96 else if y=1 then -96 else if y=11 then -96 else if y=2 then -40 else if y=66 then -36 else if y=12 then -40 else if y=3 then -8 else if y=22 then -40 else if y=67 then -20 else if y=13 then -8 else if y=77 then -20 else if y=23 then -8 else if y=68 then -4 else if y=33 then -8 else if y=78 then -4 else if y=88 then -4 else 0
 | (0,3,1),y=>if y=0 then -288 else if y=1 then -288 else if y=11 then -120 else if y=2 then -120 else if y=66 then -80 else if y=12 then -72 else if y=22 then -24 else if y=67 then -52 else if y=13 then -12 else if y=4 then 32 else if y=77 then -12 else if y=23 then -8 else if y=68 then -8 else if y=14 then 8 else if y=5 then 16 else if y=78 then -4 else if y=69 then 4 else if y=15 then 4 else 0
 | (1,1,2),y=>if y=0 then -864 else if y=1 then -640 else if y=11 then -472 else if y=2 then -332 else if y=66 then -232 else if y=12 then -224 else if y=3 then -144 else if y=22 then -156 else if y=67 then -124 else if y=13 then -76 else if y=4 then -56 else if y=77 then -72 else if y=23 then -40 else if y=68 then -40 else if y=14 then -20 else if y=5 then -16 else if y=33 then -24 else if y=78 then -16 else if y=24 then -4 else if y=69 then -8 else if y=15 then -4 else if y=88 then -8 else 0
 | (1,4,0),y=>if y=0 then -288 else if y=1 then -232 else if y=11 then -64 else if y=2 then -176 else if y=66 then -64 else if y=12 then -48 else if y=3 then -96 else if y=67 then -48 else if y=13 then -28 else if y=4 then -32 else if y=68 then -28 else if y=14 then -8 else if y=5 then -4 else if y=69 then -8 else 0
 | (2,2,1),y=>if y=0 then -1728 else if y=1 then -1056 else if y=11 then -552 else if y=2 then -384 else if y=66 then -372 else if y=12 then -240 else if y=3 then -48 else if y=22 then -96 else if y=67 then -160 else if y=13 then -44 else if y=4 then 32 else if y=77 then -48 else if y=23 then -24 else if y=68 then -20 else if y=14 then 8 else if y=5 then 16 else if y=78 then -12 else if y=69 then 8 else if y=15 then 4 else 0
 | (3,0,2),y=>if y=0 then -576 else if y=1 then -240 else if y=11 then -240 else if y=2 then -72 else if y=66 then -120 else if y=12 then -72 else if y=3 then -12 else if y=22 then -72 else if y=67 then -32 else if y=13 then -12 else if y=77 then -32 else if y=23 then -12 else if y=68 then -4 else if y=33 then -12 else if y=78 then -4 else if y=88 then -4 else 0
 | (3,3,0),y=>if y=0 then -960 else if y=1 then -512 else if y=11 then -176 else if y=2 then -232 else if y=66 then -176 else if y=12 then -76 else if y=3 then -80 else if y=67 then -76 else if y=13 then -24 else if y=4 then -16 else if y=68 then -24 else if y=14 then -4 else if y=69 then -4 else 0
 | (4,1,1),y=>if y=0 then -1440 else if y=1 then -544 else if y=11 then -376 else if y=2 then -152 else if y=66 then -256 else if y=12 then -104 else if y=3 then -24 else if y=22 then -56 else if y=67 then -64 else if y=13 then -16 else if y=77 then -28 else if y=23 then -8 else if y=68 then -8 else if y=78 then -4 else 0
 | (5,2,0),y=>if y=0 then -864 else if y=1 then -304 else if y=11 then -136 else if y=2 then -80 else if y=66 then -136 else if y=12 then -32 else if y=3 then -12 else if y=67 then -32 else if y=13 then -4 else if y=68 then -4 else 0
 | (6,0,1),y=>if y=0 then -288 else if y=1 then -64 else if y=11 then -64 else if y=2 then -8 else if y=66 then -44 else if y=12 then -8 else if y=22 then -8 else if y=67 then -4 else if y=77 then -4 else 0
 | (7,1,0),y=>if y=0 then -288 else if y=1 then -64 else if y=11 then -40 else if y=2 then -8 else if y=66 then -40 else if y=12 then -4 else if y=67 then -4 else 0
 | (9,0,0),y=>if y=0 then -32 else if y=1 then -4 else if y=11 then -4 else if y=66 then -4 else 0
 | _,_=>0
theorem nz7W:highRules nn91 9 1 3 2=true:=by decide+kernel
def nn96:Tri→ℕ→ℤ
 | (0,0,3),y=>if y=0 then 336 else if y=1 then 112 else if y=11 then 112 else if y=2 then 28 else if y=66 then 112 else if y=12 then 28 else if y=3 then 4 else if y=22 then 28 else if y=67 then 28 else if y=13 then 4 else if y=77 then 28 else if y=23 then 4 else if y=68 then 4 else if y=132 then 28 else if y=33 then 4 else if y=78 then 4 else if y=88 then 4 else if y=133 then 4 else if y=143 then 4 else 0
 | (0,3,1),y=>if y=1 then -224 else if y=11 then -84 else if y=2 then -252 else if y=66 then -44 else if y=12 then -132 else if y=3 then -180 else if y=22 then -52 else if y=67 then -92 else if y=13 then -100 else if y=4 then -88 else if y=77 then -28 else if y=23 then -44 else if y=68 then -68 else if y=14 then -48 else if y=5 then -24 else if y=132 then -8 else if y=33 then -12 else if y=78 then -24 else if y=24 then -20 else if y=69 then -28 else if y=15 then -12 else if y=88 then -4 else if y=133 then -8 else if y=34 then -4 else if y=79 then -8 else if y=25 then -4 else if y=70 then -4 else 0
 | (1,1,2),y=>if y=0 then 3024 else if y=1 then 1456 else if y=11 then 1176 else if y=2 then 672 else if y=66 then 1056 else if y=12 then 492 else if y=3 then 288 else if y=22 then 352 else if y=67 then 412 else if y=13 then 188 else if y=4 then 104 else if y=77 then 288 else if y=23 then 112 else if y=68 then 140 else if y=14 then 60 else if y=5 then 24 else if y=132 then 228 else if y=33 then 60 else if y=78 then 76 else if y=24 then 28 else if y=69 then 36 else if y=15 then 12 else if y=88 then 36 else if y=133 then 44 else if y=34 then 8 else if y=79 then 12 else if y=25 then 4 else if y=70 then 4 else if y=143 then 16 else 0
 | (1,4,0),y=>if y=0 then 1008 else if y=1 then 504 else if y=11 then 336 else if y=2 then 168 else if y=66 then 336 else if y=12 then 128 else if y=22 then 68 else if y=67 then 128 else if y=13 then 20 else if y=4 then -48 else if y=77 then 68 else if y=23 then 16 else if y=68 then 20 else if y=14 then -12 else if y=5 then -36 else if y=132 then 68 else if y=78 then 16 else if y=69 then -12 else if y=15 then -8 else if y=6 then -12 else if y=133 then 16 else if y=70 then -8 else 0
 | (2,2,1),y=>if y=0 then 4032 else if y=1 then 1344 else if y=11 then 1288 else if y=2 then 280 else if y=66 then 1228 else if y=12 then 280 else if y=3 then -8 else if y=22 then 280 else if y=67 then 280 else if y=13 then -8 else if y=4 then -16 else if y=77 then 264 else if y=23 then 8 else if y=68 then 16 else if y=14 then -32 else if y=5 then 16 else if y=132 then 240 else if y=33 then 24 else if y=78 then 20 else if y=24 then -24 else if y=69 then -8 else if y=15 then -8 else if y=6 then 16 else if y=88 then 24 else if y=133 then 24 else if y=34 then -8 else if y=79 then -8 else if y=25 then -8 else if y=70 then 4 else if y=143 then 16 else 0
 | (3,0,2),y=>if y=0 then 2016 else if y=1 then 1008 else if y=11 then 812 else if y=2 then 476 else if y=66 then 692 else if y=12 then 356 else if y=3 then 200 else if y=22 then 256 else if y=67 then 276 else if y=13 then 140 else if y=4 then 64 else if y=77 then 192 else if y=23 then 88 else if y=68 then 92 else if y=14 then 44 else if y=5 then 8 else if y=132 then 136 else if y=33 then 48 else if y=78 then 52 else if y=24 then 24 else if y=69 then 20 else if y=15 then 8 else if y=6 then -4 else if y=88 then 24 else if y=133 then 24 else if y=34 then 8 else if y=79 then 8 else if y=25 then 4 else if y=143 then 8 else 0
 | (3,3,0),y=>if y=0 then 3360 else if y=1 then 1568 else if y=11 then 1064 else if y=2 then 560 else if y=66 then 1064 else if y=12 then 380 else if y=3 then 96 else if y=22 then 200 else if y=67 then 380 else if y=13 then 76 else if y=4 then -48 else if y=77 then 200 else if y=23 then 40 else if y=68 then 76 else if y=14 then -12 else if y=5 then -48 else if y=132 then 200 else if y=78 then 40 else if y=69 then -12 else if y=15 then -12 else if y=6 then -16 else if y=133 then 40 else if y=70 then -12 else 0
 | (4,1,1),y=>if y=0 then 4032 else if y=1 then 1344 else if y=11 then 1316 else if y=2 then 308 else if y=66 then 1196 else if y=12 then 308 else if y=3 then 20 else if y=22 then 308 else if y=67 then 268 else if y=13 then 20 else if y=4 then -8 else if y=77 then 264 else if y=23 then 28 else if y=68 then 20 else if y=14 then -16 else if y=5 then 8 else if y=132 then 216 else if y=33 then 36 else if y=78 then 24 else if y=24 then -12 else if y=69 then -4 else if y=15 then -4 else if y=6 then 8 else if y=88 then 28 else if y=133 then 16 else if y=34 then -4 else if y=79 then -4 else if y=25 then -4 else if y=70 then 4 else if y=143 then 16 else 0
 | (5,2,0),y=>if y=0 then 3024 else if y=1 then 1232 else if y=11 then 896 else if y=2 then 392 else if y=66 then 896 else if y=12 then 272 else if y=3 then 68 else if y=22 then 156 else if y=67 then 272 else if y=13 then 48 else if y=4 then -16 else if y=77 then 156 else if y=23 then 24 else if y=68 then 48 else if y=14 then -4 else if y=5 then -16 else if y=132 then 156 else if y=78 then 24 else if y=69 then -4 else if y=15 then -4 else if y=6 then -4 else if y=133 then 24 else if y=70 then -4 else 0
 | (6,0,1),y=>if y=0 then 1008 else if y=1 then 336 else if y=11 then 336 else if y=2 then 84 else if y=66 then 296 else if y=12 then 84 else if y=3 then 12 else if y=22 then 84 else if y=67 then 68 else if y=13 then 12 else if y=77 then 68 else if y=23 then 12 else if y=68 then 8 else if y=132 then 52 else if y=33 then 12 else if y=78 then 8 else if y=88 then 8 else if y=133 then 4 else if y=143 then 4 else 0
 | (7,1,0),y=>if y=0 then 1008 else if y=1 then 336 else if y=11 then 276 else if y=2 then 84 else if y=66 then 276 else if y=12 then 64 else if y=3 then 12 else if y=22 then 44 else if y=67 then 64 else if y=13 then 8 else if y=77 then 44 else if y=23 then 4 else if y=68 then 8 else if y=132 then 44 else if y=78 then 4 else if y=133 then 4 else 0
 | (9,0,0),y=>if y=0 then 112 else if y=1 then 28 else if y=11 then 28 else if y=2 then 4 else if y=66 then 28 else if y=12 then 4 else if y=22 then 4 else if y=67 then 4 else if y=77 then 4 else if y=132 then 4 else 0
 | _,_=>0
theorem nz7Z:highRules nn96 9 2 3 1=true:=by decide+kernel
def noa8:Tri→ℕ→ℤ
 | (0,0,3),y=>if y=198 then -4 else 0
 | (0,3,1),y=>if y=99 then 4 else 0
 | (1,1,2),y=>if y=144 then 4 else 0
 | (1,4,0),y=>if y=45 then -4 else 0
 | (2,2,1),y=>if y=90 then -4 else 0
 | (3,0,2),y=>if y=135 then -4 else 0
 | (3,3,0),y=>if y=36 then 4 else 0
 | (4,1,1),y=>if y=81 then 4 else 0
 | (5,2,0),y=>if y=27 then -4 else 0
 | (6,0,1),y=>if y=72 then -4 else 0
 | (7,1,0),y=>if y=18 then 4 else 0
 | (9,0,0),y=>if y=9 then -4 else 0
 | _,_=>0
theorem nz73:highRules noa8 9 9 3 0=true:=by decide+kernel
end Aster71.Contact.Harvest
end
section
/-! Six simultaneous bounds for the whole weight 9 or 10 layer,
including the cubic monomial at weight nine. -/
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 31000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Harvest
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{u m t j i b:ℕ}{x y ν:Shape}{α β:k}{G H:Form k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "Poly" => Scalar7109.Discs.Biv k
variable{n r:ℕ}
open Scalar7109.Discs Disc18.Triad18
open Disc18.Hexa18
def na5E(u n:ℕ):=if n=3 then 3 else naF4 u n
def na80(u n:ℕ):=if n=3 then 3 else naM8 u n
def na81(u n:ℕ):=if n=3 then 3 else naM9 u n
def na82(u n:ℕ):=if n=3 then 3 else naN0 u n
def na83(u n:ℕ):=if n=3 then 3 else naN1 u n
theorem raised_single_all[CharP k 2130706433]{h:Poly}
  (hu:u=9∨u=10)(hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hm:Precision α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0)
  (hn:(u+2)/3≤n)(hn':n≤u)
  (hmin:∀x∈H.support,ord x=u→n≤size (pos x)):
  let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
  m≤ν.degree+z+j∧m+na5E u n≤ν.degree+2*z+j∧2*m+na80 u n≤2*(ν.degree+j)+3*z∧m+na81 u n≤ν.degree+3*z+j∧3*m+na82 u n≤3*(ν.degree+j)+4*z∧m+na83 u n≤ν.degree+4*z+j:=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have liftRow {p l r:ℕ} {T:Tri→ℕ→ℤ} (ht:highRules T u l p r=true) (hp:p≤n) (hr:r≤u)
   (hx:z≤l∨u≤l):m+r≤ν.degree+z+j:=
  special_bound_high (by omega:u≤10) hν hw hH he hm hj (fun x h h'=>hp.trans (hmin x h h')) ht hr hx
 change m≤ν.degree+z+j∧m+na5E u n≤ν.degree+2*z+j∧2*m+na80 u n≤2*(ν.degree+j)+3*z∧m+na81 u n≤ν.degree+3*z+j∧3*m+na82 u n≤3*(ν.degree+j)+4*z∧m+na83 u n≤ν.degree+4*z+j
 by_cases heq:n=3
 · have hu9:u=9:=by omega
   subst heq hu9
   norm_num[na5E,na80,na81,na82,na83]
   have hall:=liftRow nz73 Dp Dp (by omega)
   by_cases h0:z=0
   · have hm:=liftRow nz7P Dp Dp (by omega)
     omega
   by_cases h1:z=1
   · have hm:=liftRow nz7W Dp Dp (by omega)
     omega
   by_cases h2:z=2
   · have hm:=liftRow nz7Z Dp Dp (by omega)
     omega
   omega
 simpa only[na5E,na80,na81,na82,na83,if_neg heq] using
  raised_single hu hν hw hH he hm hj (by omega:4≤n) hn' hmin
theorem raised_local_all[CharP k 2130706433]{h:Poly}
  (hu:u=9∨u=10)(hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))(hne:h≠0)
  (hm:Precision α β H m)
  (hn:(u+2)/3≤n)(hn':n≤u)
  (hmin:∀x∈H.support,ord x=u→n≤size (pos x)):
  m≤ν.degree+level α β 1 h∧m+na5E u n≤ν.degree+level α β 2 h ∧
  2*m+na80 u n≤2*ν.degree+mid α β h ∧
  m+na81 u n≤ν.degree+level α β 3 h∧3*m+na82 u n≤3*ν.degree+narrow α β h ∧
  m+na83 u n≤ν.degree+level α β 4 h:=by
 refine⟨?_,?_,?_,?_,?_,?_⟩
 · obtain⟨j,hj,hh⟩:=attained hne α β 1
   rw[hh]
   have ht:=(raised_single_all hu hν hw hH he hm hj hn hn' hmin).1
   omega
 · obtain⟨j,hj,hh⟩:=attained hne α β 2
   rw[hh]
   have ht:=(raised_single_all hu hν hw hH he hm hj hn hn' hmin).2.1
   omega
 · obtain⟨j,hj,hh⟩:=mid_attain hne α β
   rw[hh]
   have ht:=(raised_single_all hu hν hw hH he hm hj hn hn' hmin).2.2.1
   omega
 · obtain⟨j,hj,hh⟩:=attained hne α β 3
   rw[hh]
   have ht:=(raised_single_all hu hν hw hH he hm hj hn hn' hmin).2.2.2.1
   omega
 · obtain⟨j,hj,hh⟩:=narrow_attain hne α β
   rw[hh]
   have ht:=(raised_single_all hu hν hw hH he hm hj hn hn' hmin).2.2.2.2.1
   omega
 · obtain⟨j,hj,hh⟩:=attained hne α β 4
   rw[hh]
   have ht:=(raised_single_all hu hν hw hH he hm hj hn hn' hmin).2.2.2.2.2
   omega
end Aster71.Contact.Harvest
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Broad19.All
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Disc18 High19 Koala73.Pivot7101
open scoped Classical Pointwise
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{H:Form k}{ν:Shape}{μ:I→ℕ}
 {u b j q n d a r p w c:ℕ}
theorem exists_minimal(hH:H≠0)(hu:Raw.index H=u)(hr:u=9∨u=10):
  ∃ν:Shape,ν 0=0∧ord ν=u∧fiber H ν≠0 ∧
   (u+2)/3≤ν.degree∧ν.degree≤u∧ν.degree≤H.totalDegree∧minOrder H u ν.degree:=by
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (MvPolynomial.support_nonempty.mpr hH) ord
 have hw:ord x=u:=he.symm.trans hu
 let T:=H.support.filter (fun y=>ord y=u)
 obtain⟨y,hy,hmin⟩:=exists_min_image T (fun y=>Harvest.size (Harvest.pos y))
  ⟨x,mem_filter.mpr ⟨hx,hw⟩⟩
 obtain⟨hy,hv⟩:=mem_filter.mp hy
 have ht:(y.erase 0).degree=Harvest.size (Harvest.pos y):=by
  simp[deg_eq,Harvest.size,Harvest.pos]
 refine⟨y.erase 0,Finsupp.erase_same ..,by simpa[ord_eq] using hv,erase_ne hy,?_⟩
 rw[ht]
 have hr:minOrder H u (Harvest.size (Harvest.pos y)):=
  fun z hz ht=>hmin z (mem_filter.mpr ⟨hz,ht⟩)
 have hc:y 3≤H.degreeOf 3:=MvPolynomial.degreeOf_le_iff.mp le_rfl y hy
 rw[ord_eq] at hv
 have hm:y.degree≤H.totalDegree:=MvPolynomial.le_totalDegree hy
 rw[deg_eq] at hm
 refine⟨?_,?_,?_,hr⟩<;>simp only[Harvest.size,Harvest.pos]<;>omega
open Harvest (na5E na80 na81 na82 na83)
open BoxOrder19 (norm)
def bar(b u n a r p o f g w c:ℕ):AffineBar:=
 ⟨norm a r p o f g,(r*na5E u n+p*na80 u n+o*na81 u n+f*na82 u n+g*na83 u n)*262144+w*(132178*b),w,
  norm a r p o f g*n*262144+c*(b-n)⟩
def Handles(ρ:K →+* k)(fam:Family)(H:Form k)(μ:I→ℕ)(u:ℕ)(ν:Shape):Prop:=
 ∀{d a r p o f g w c:ℕ},Hexa18.Net 132178 d a r p o f g w c →
  H.totalDegree≤d+ν.degree →
  Hexa18.Line (grid ρ) (word ρ fam) 132178 a r p o f g w c (fiber H ν) →
  w*132178≤c→(bar H.totalDegree u ν.degree a r p o f g w c).Pays (altitude 132178 H) (∑i,μ i)
include E in
theorem basis(hh:H≠0)(hy:Raw.index H=u)(hu:u=9∨u=10)
  (hm:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i)):
  ∃ν:Shape,(u+2)/3≤ν.degree∧ν.degree≤u∧ν.degree≤H.totalDegree∧Handles ρ fam H μ u ν:=by
 obtain⟨ν,hν,hw,hf,hn,hn',hb,hmin⟩:=exists_minimal hh hy hu
 refine⟨ν,hn,hn',hb,?_⟩
 intro d a r p o f g w c h hd hl hc
 have hx (i:I):=Harvest.raised_local_all hu hν hw hy (fiber_coeff H ν) hf (hm i) hn hn' hmin
 have htwo:(3*na5E u ν.degree+2)/3=na5E u ν.degree:=by omega
 have hh:LocalLaw (grid ρ) (word ρ fam) μ H ν (3*na5E u ν.degree):=by
  intro i
  rw[htwo]
  exact⟨(hx i).1,(hx i).2.1⟩
 have ht:=Hexa18.disc_total_rate E (grid_inj ρ) IRSProfile.card_index h hf hd hl hc hh
  (fun i=>(hx i).2.2.1) (fun i=>(hx i).2.2.2.1)
  (fun i=>(hx i).2.2.2.2.1) (fun i=>(hx i).2.2.2.2.2)
 simpa only[bar,AffineBar.Pays,BoxOrder19.norm,htwo,add_assoc] using ht
end Aster71.Contact.Broad19.All
end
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
namespace Aster71.Contact
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Disc18 High19 BoxTiny19 Koala73.Pivot7101
open Swell Swell.MarkMove18 Banner Plane Deck
open scoped Classical Pointwise
namespace Broad19
open Scalar7109.Discs DiscMark18
variable{k:Type} [Field k][CharP k 2130706433]{ρ:K →+* k}{fam:Family}{H:Form k}
 {b u W d i j n a r p o f g w c L h t m s:ℕ}
theorem marked_fail{P:Scalar7109.Discs.Biv k}
  {a b w c d:ℕ}{ι:Type} [Fintype ι]{pin msg:ι→k}
  (h:¬LineCap pin msg d a b w c P):
  ∃Q:Scalar7109.Discs.Biv k,Irreducible Q∧Q.natDegree=1 ∧
   w*height d Q+c<(a+b)*(∑i,agree pin msg Q i)+w*d:=by
 unfold LineCap at h
 push Not at h
 obtain⟨Q,_,hp,hd,ht⟩:=h
 refine⟨Q,hp,hd,ht.trans_le (Nat.add_le_add_right ?_ _)⟩
 rw[mul_sum]
 apply sum_le_sum
 intro i _
 rw[add_mul]
 exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (level_shape hp.ne_zero _ _).1) _
theorem agree_total_le{ι:Type} [Fintype ι]{P:Scalar7109.Discs.Biv k}
  (hc:Fintype.card ι=262144)(hp:Irreducible P)(hd:P.natDegree=1)
  (pin msg:ι→k):(∑i,agree pin msg P i)≤262144:=by
 refine(sum_le_sum (s:=univ) (fun i _=>agree_le hp hd pin msg i)).trans ?_
 rw[sum_const,card_univ,hc,smul_eq_mul,mul_one]
theorem pole_gap(H:Form k)(hh:h≤1107):
  altitude 132178 H+h*H.totalDegree≤altitude (131071+h) H+1107*H.totalDegree:=by
 have hd:altitude 132178 H≤altitude (131071+h) H+(1107-h)*H.totalDegree:=by
  refine altitude_iff.mpr fun x hx=> ?_
  have h₀:=Nat.add_le_add (Raw.ceiling (131071+h) H x hx)
   (Nat.mul_le_mul_left (1107-h) (show x.degree≤H.totalDegree from MvPolynomial.le_totalDegree hx))
  rw[add_assoc,←add_mul,show 131071+h+(1107-h)=132178 by omega] at h₀
  exact h₀
 have hc:=Nat.add_le_add_right hd (h*H.totalDegree)
 rw[add_assoc,←add_mul,Nat.sub_add_cancel hh] at hc
 exact hc
structure Tariff where
 dim:ℕ
 a:ℕ
 r:ℕ
 p:ℕ
 o:ℕ
 f:ℕ
 g:ℕ
 w:ℕ
 c:ℕ
namespace Tariff
variable{v:Tariff}
structure Valid(b n:ℕ) (v:Tariff):Prop where
 net:Hexa18.Net 132178 v.dim v.a v.r v.p v.o v.f v.g v.w v.c
 fits:b≤v.dim+n
 scale:BoxOrder19.norm v.a v.r v.p v.o v.f v.g=10000
 height:v.w*132178≤v.c
def Cap(ρ:K →+* k)(fam:Family)(P:Scalar7109.Discs.Biv k)(v:Tariff):Prop:=
 LineCap (grid ρ) (word ρ fam) 132178 0 10000 v.w v.c P
def base(b u n:ℕ)(v:Tariff):=bar b u n v.a v.r v.p v.o v.f v.g v.w v.c
def rule(b u n c w:ℕ)(v:Tariff):Rule:=
 ⟨10000,(v.base b u n).h,(v.base b u n).f,(v.base b u n).g,c,w⟩
def Price(b u n L h s:ℕ)(v:Tariff):Prop:=
 10000*s+((v.base b u n).h+(v.base b u n).f*(h*b)) ≤
  (v.base b u n).g+(v.base b u n).f*(L+1107*b)
theorem scale_base(hv:v.Valid b n):(v.base b u n).c=10000:=by
 exact hv.scale
theorem apply_cost{ν:Shape}{μ:I→ℕ}(hcost:Handles ρ fam H μ u ν)
  (hh:h≤1107)(hv:v.Valid H.totalDegree ν.degree)
  (hc:v.Cap ρ fam (fiber H ν)):
  v.Price H.totalDegree u ν.degree (altitude (131071+h) H) h (∑i,μ i):=by
 have hline:Hexa18.Line (grid ρ) (word ρ fam) 132178 v.a v.r v.p v.o v.f v.g v.w v.c
   (fiber H ν):=by
  unfold Hexa18.Line
  change LineCap _ _ _ 0 (BoxOrder19.norm _ _ _ _ _ _) _ _ _
  rw[hv.scale]
  exact hc
 have hu:(v.base H.totalDegree u ν.degree).Pays (altitude 132178 H) (∑i,μ i):=
  hcost hv.net hv.fits hline hv.height
 unfold AffineBar.Pays at hu
 rw[scale_base hv] at hu
 have hd:=Nat.mul_le_mul_left (v.base H.totalDegree u ν.degree).f (pole_gap H hh)
 rw[Nat.mul_add,Nat.mul_add] at hd
 unfold Price
 rw[Nat.mul_add _ (altitude _ _)]
 omega
end Tariff
variable{v v':Tariff}
def Desk(ρ:K →+* k)(fam:Family)(P:Scalar7109.Discs.Biv k)
  (b u n L h s:ℕ):Prop:=
 ∀v:Tariff,v.Valid b n→v.Cap ρ fam P→v.Price b u n L h s
def Start(b u W i j n:ℕ)(v:Tariff):Prop:=
 ∀(k:Type) [Field k] [CharP k 2130706433] (ρ:K →+* k) (fam:Family)
  (P:Scalar7109.Discs.Biv k)(L h s:ℕ),Fits fam 132178 →
  924≤h→h≤1107→i≤L→ L≤j→(131071+h)*b≤L →
  Desk ρ fam P b u n L h s→v.Cap ρ fam P→ Stock ρ fam b u W L h s
theorem begin_rate(hv:v.Valid b n)
  (hw:Broad19.Window b u W 0 i j 0 0 (v.rule b u n 0 0)):
  Start b u W i j n v:=by
 intro k _ _ ρ fam P L h s fit hf hh hi hj hd hq hc
 exact⟨0,0,fun _=>0,fun _=>le_rfl,unmarked ρ fam,
  hw _ _ _ _ _ hf hh hi hj le_rfl le_rfl hd ⟨hq v hv hc,by simp[Tariff.rule]⟩⟩
theorem Start.step(hprev:Start b u W i j n v)
  (hb:10000*262144+v.w*132178≤v.c+v.w*(m+1))
  (hv:v'.Valid b n)
  (hw:Broad19.Window b u W 1 i j 132178 m (v'.rule b u n v.c v.w)):
  Start b u W i j n v':=by
 intro k _ _ ρ fam P L h s fit hf hh hi hj hd hq hc
 by_cases hcap:v.Cap ρ fam P
 · exact hprev k ρ fam P L h s fit hf hh hi hj hd hq hcap
 obtain⟨Q,hQ,hg,hr⟩:=marked_fail hcap
 rw[Nat.zero_add] at hr
 have ho:132178≤height 132178 Q:=by
  simpa only[hg,mul_one] using height_floor hQ.ne_zero 132178
 have hu:=agree_total_le IRSProfile.card_index hQ hg (grid ρ) (word ρ fam)
 have hn:height 132178 Q≤m:=by
  by_contra! h
  have hy:=Nat.mul_le_mul_left v.w (show m+1≤height 132178 Q from h)
  omega
 exact⟨1,_,_,agree_le hQ hg _ _,linear_mark hQ hg fit ρ,
  hw _ _ _ _ _ hf hh hi hj ho hn hd ⟨hq v' hv hc,(Nat.add_comm ..).le.trans hr.le⟩⟩
def Done(b u W i j n:ℕ):Prop:=
 ∀(k:Type) [Field k] [CharP k 2130706433] (ρ:K →+* k) (fam:Family)
  (P:Scalar7109.Discs.Biv k)(L h s:ℕ),Fits fam 132178 →
  924≤h→h≤1107→i≤L→ L≤j→(131071+h)*b≤L →
  Desk ρ fam P b u n L h s→ Stock ρ fam b u W L h s
theorem Start.done(hprev:Start b u W i j n v)
  (hw:10000≤v.w)(hc:10000*(262144-178286+132178)≤v.c):
  Done b u W i j n:=by
 intro k _ _ ρ fam P L h s fit hf hh hi hj hd hq
 exact hprev k ρ fam P L h s fit hf hh hi hj hd hq
  ((BoxTiny19.fits_data ρ fit).lineCap (grid_inj ρ) IRSProfile.card_index (by rwa[zero_add]) (by rwa[zero_add]) P)
theorem Done.join(h₁:Done b u W i t n)(h₂:Done b u W (t+1) j n):Done b u W i j n:=by
 intro k _ _ ρ fam P L h s fit hf hh hi hj hd hq
 by_cases h:L≤t
 · exact h₁ k ρ fam P L _ s fit hf hh hi h hd hq
 exact h₂ k ρ fam P L _ s fit hf hh (by omega) hj hd hq
theorem pack(hu:u=9∨u=10)
  (hp:∀n,4≤n→n≤u→Done b u W i j n):Low b u W i j:=by
 intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hx hdeg hm hs ht hi hj
 obtain⟨ν,hn,hn',_,hh⟩:=basis (E:=E) ha.prime.ne_zero hx hu hdeg hm
 subst b
 exact hp ν.degree hn hn' k ρ fam (fiber H ν) _ _ _ fit hs ht hi hj
  (altitude_degree _ ha.prime.ne_zero) (fun _ hv hc=>Tariff.apply_cost hh ht hv hc)
end Broad19
end Aster71.Contact
end
end
section
/-! Common-label slant estimate with the three-axis degree cut.
The ledger proof follows EightWindow18, MoveInterpolate18, MoveApply18,
and MovePlan18. The slant bound is from SlideMotion19 / SlideSelect19. -/
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
noncomputable section
namespace Aster71.Swell.VaultLedger19
open Contact Banner
variable {b u g p i j:ℕ} {row:Lane18}
def test (dep:ℕ) (o:Tiers) (row:Lane18) (b u a w l e p:ℕ):Bool:=
 decide (0<e∧12*b*a<2130706433∧l<4000000) &&
 Ledger18.test o (Slide19.nodeTest19 row b u a w l e p)
  (fun k=>(l-k)*Brunn18.na78 b u a w (k+1) dep)
  (Direct18.initial a w b u l) l (Angular18.last 6 row.q u w)
end Aster71.Swell.VaultLedger19
end
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Swell.MarkMove18
open Finset Module Biv Contact Census Plane Pool Deck Gauge MvPolynomial Koala73.Geometry Koala73.Loom
open Banner Raw Divisor18 VaultLedger19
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
variable {χ:ι→ℕ} {r t:ℕ} {fee:Bill}
variable {dep:ℕ}
theorem vault_interpolate {x:Fin 4→E} (hh:Raw.Atom R H) (hD:0<D.natDegree)
  (S:Axis k) (hlarge:w≤a) (hsmall:w-Raw.index H≤a-H.totalDegree)
  (hf:∀i,Precision (pin i) (msg i) H (μ i)) (hc:Fintype.card ι=262144)
  (hχ:∀i,χ i≤r) (hφ:principal φ (toE H)) (hr:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 (toE H))≠0) (hd:Follows φ (toE H) d₀ δ₀)
  (hv:(toE H).totalDegree<2130706433)
  (hg:0<(toE H).degreeOf 3) (hdeep:Brunn18.naq5 φ δ₀ dep) (hx:eval x (toE H)=0) (hse:eval x (pderiv 3 (toE H))≠0)
  (hb':H.totalDegree≤42) (hu:0<Raw.index H)
  (hQ:width (toE H)≤row.q) (hcheck:test dep o row H.totalDegree (Raw.index H) a w l e p=true)
  (hM:Funding H.totalDegree (Raw.index H) a w l m e r t (altitude (131071+D.natDegree) H)
   D.natDegree n o.cap (∑i,μ i) (∑i,χ i) fee):
  ∃i y,Slide19.nodeTest19 row H.totalDegree (Raw.index H) a w l e p i y=true ∧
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
 have htest:Slide19.nodeTest19 row H.totalDegree (Raw.index H) a w l e p
   (Angular18.last 6 row.q (Raw.index H) w) o.z=true:=by
  have htest:=hcheck
  simp only[Ledger18.test,Bool.and_eq_true] at htest
  exact htest.1.1
 have hpos:0<Angular18.last 6 row.q (Raw.index H) w:=by
  simp only[Slide19.nodeTest19,Bool.and_eq_true,decide_eq_true_eq] at htest
  exact htest.1.1
 refine Flux18.trimmed (P:=fun i h=>Guarded E δ₀ h i)
  ?_ hcheck ?_ ?_ h₁
 · rw[roof,palette_dim,Angle18.rank_main hφ hne h₂ h₃ hlarge h₄,base_degree,base_index]
   exact le_rfl
 · intro i y hnode S hs hbad
   have hi:0< i:=by
    simp only[Slide19.nodeTest19,Bool.and_eq_true,decide_eq_true_eq] at hnode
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
end Aster71.Swell.MarkMove18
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
open VaultLedger19
open Deck
variable {δ₀:Derivation ℤ Φ Φ}
variable {dep:ℕ}
theorem vault_forbid {χ:I→ℕ} {fee:Bill}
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
  (hp:test dep o row H.totalDegree (Raw.index H) a w l e p=true)
  (hμ:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i)) (hχ:∀i,χ i≤r)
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
 obtain⟨j,y,hnode,P,hP,hr,hne,hg⟩:=vault_interpolate hA τ.positive S hlarge hsmall
  hμ IRSProfile.card_index hχ hφ hf hsep hd hb (by omega) hdeep (h.vanishes _ hz) (he _ hz) hbh hu hQ hp hf₀
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at hp
 refine Direct18.nbv2 (ρ:=ρ) h g hrun ok hφ hf he ht₀ ht hR hd hcost hr hne hg hp.1.1 hp.1.2.2 hnode τ.tight ?_
 intro z hz
 have heq:(toE H).degreeOf 3=H.degreeOf 3:=by
  rw[degreeOf,degreeOf,degrees_map_of_injective _ (IsFractionRing.injective ..)]
 rw[heq] at hdg hub
 exact stair_slide19 τ (.inr ⟨hhz,by omega⟩) hμ hη hφ hf₀.allowed rfl le_rfl hP hz (hs hz) (he _ hz)
end MarkMove18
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
namespace MarkMove18
open VaultLedger19
open Deck
variable {δ₀:Derivation ℤ Φ Φ}
variable {dep:ℕ}
def VaultBurn (dep b u L h n s U r p:ℕ) (row:Lane18):Prop:=
 ∃(a w l m e t:ℕ) (o:Tiers) (fee:Bill),
  VaultLedger19.test dep o row b u a w l e p=true ∧
  Funding b u a w l m e r t L h n o.cap s U fee
def VaultPlan (dep b u N L h n s U r:ℕ):Prop:=
 ∃(p:ℕ) (row:Lane18),Lane18.Allowed b u row ∧
  Grant18 b u N p 0∧Grant18 b u N (p+1) 0 ∧
  VaultBurn dep b u L h n s U r p row ∧
  row.q=u∧row.hazard=2∧2*(b-1)≤row.s∧2*(u-3)+1≤row.t
variable {mult top:ℕ}
variable {χ:I→ℕ} {N:ℕ}
local notation "active" => clearSet (toE H) jets (hits fam jets H)
theorem vault_solo
  (τ:JetTrace18 ρ fam D S)
  (hh:Raw.Rich fam jets R H N) (g:MidConcrete k fam jets)
  (hφ:principal φ (toE H)) (hf:Fractions φ.toRingHom)
  (hd:Follows φ (toE H) g.d δ₀)
  (hdg:3≤(toE H).degreeOf 3) (hub:(toE H).degreeOf 3≤5)
  (hdeep:Brunn18.naq5 φ δ₀ dep) (hbh:H.totalDegree≤42) (hu:0<Raw.index H)
  (hμ:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hχ:∀i,χ i≤r) (hmark:Mark ρ fam χ n)
  (hplans:VaultPlan dep H.totalDegree (Raw.index H) N (altitude (131071+D.natDegree) H)
   D.natDegree n (∑i,μ i) (∑i,χ i) r)
  (hj:j≤1100000000)
  (hh₁:altitude (131071+D.natDegree) H≤j):False:=by
 obtain⟨p,row,hok,hc,hc',⟨a,w,l,m,e,t,o,fee,hcheck,hfund⟩,hq,hz,hs',ht'⟩:=hplans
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
 exact vault_forbid τ hh.toAtom h' g hR hφ hf (hT.trans hs) he ((by decide:1<10000000000000000).trans ht)
  (hc.smooth.trans_lt (by rwa[zero_add])) hd hrun hdg hub hdeep hz hbh hu hQ hok (by exact_mod_cast hv')
  hcheck hμ hχ hmark' hfund
end MarkMove18
end Aster71.Swell
end
end
