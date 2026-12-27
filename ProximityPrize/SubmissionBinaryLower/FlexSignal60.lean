import ProximityPrize.SubmissionBinaryLower.BlockDarbouxVertContradiction51
import ProximityPrize.SubmissionBinaryLower.FlexLowSingle60

set_option linter.all false
variable [pricing : ProximityPrize.SubmissionBinaryLower.Darboux51.Push.Pricing72]

section UnitFlexOutside60
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1050000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL: Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Field44
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
variable {ix c:ℕ}
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open B6430Wall1R Projective47
local notation "ordK("x","P")" => rootMultiplicity x (μ P)
open AbForce48
variable {s:KerD45Syzygy D} {r U:K[X]}
namespace Clip
variable {f:Twin s} (m:Clip f T r U)
section
omit pricing in
theorem lowMarkerPay60 (rn:r≠0) (i:I) (hx:¬token D (some (point i))=1)
  (cl:T.eval (BinaryIRSProfile.domain i)≠0) (mark:markFour51 D i):
  (if (X-C (BinaryIRSProfile.domain i))^3∣D.gj 1 then 4 else 1)≤4*ordK(point i,r)+ordK(point i,m.q):=by
  have dn:zmap (point i) T≠0:=by
   rw[zapply,point,eval_map_apply]
   exact (_root_.map_ne_zero_iff ι (ι).injective).mpr cl
  by_cases xr:zmap (point i) r=0
  ·have hr:μ r≠0:=(_root_.map_ne_zero_iff μ (Polynomial.map_injective ι (ι).injective)).mpr rn
   have p:0<ordK(point i,r):=(rootMultiplicity_pos hr).mpr xr
   split<;>omega
  rw[←m.ord_eq _ (m.support _ xr dn)]
  have d0:(delta s).derivative=0:=by rw[←f.dd,derivative_square]
  let j:=if (X-C (BinaryIRSProfile.domain i))^3∣D.gj 1 then 4 else 1
  have w:(X-C (BinaryIRSProfile.domain i))^j∣OpSite s f.κ:=by
   unfold j
   split
   ·rename_i mid
    exact (pow_dvd_pow _ (by decide:4≤4)).trans (Twin.m4LowOp
     (D.gj 2) (D.gj 1) (D.gj 0) (delta s) s.R Ndom f.κ
      _ (D.y i) f.mh d0 (locator_root i) (dvd_mul_of_dvd_left mid _) ((pow_dvd_pow _ (by decide:3≤4)).trans mark.2))
   rw[pow_one]
   exact Twin.m4Base54 (D.gj 2) (D.gj 1) (D.gj 0) (delta s) s.R Ndom f.κ
    _ (D.y i) f.mh d0 (locator_root i) mark.1 mark.2
  have n:zmap (point i) (loc (highPlaneSites s))≠0:=miss_loc (A:=highPlaneSites s) hx
   (fun j p=>(Finset.mem_filter.mp p).2)
  have cp:IsCoprime (X-C (point i)) (μ (loc (highPlaneSites s))):=anchor_ne' _ n
  have e:(X-C (point i))^j∣μ (OpSite s f.κ):=by
   simpa only [map_pow,map_sub,coe_mapRingHom,map_X,map_C,point] using map_dvd μ w
  rw[f.oe,map_mul,map_pow] at e
  have nz:μ (f.E*f.C0^2)≠0:=
    (_root_.map_ne_zero_iff μ (Polynomial.map_injective ι (ι).injective)).mpr
     (mul_ne_zero f.en (pow_ne_zero _ f.cn))
  refine le_trans ?_ (Nat.le_add_left _ _)
  apply (le_rootMultiplicity_iff nz).mpr
  rw[map_mul]
  exact dvd_mul_of_dvd_left ((cp.pow_left.pow_right).dvd_of_dvd_mul_left e) _
end
end Clip
namespace Survey
variable {b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
theorem markGrid60:
  (∑x∈(places t.W).filter (fun x=>token D x=1),t.excess60 x)=
  ∑i∈nativeHighSites D,t.excess60 (some (point i)):=by
  rw[Finset.sum_filter,Field44.on_grid t.inc _ (by simp[token])
   (fun x n=>by simp[token,off_marks D n]),←Finset.sum_filter]
  have e:Finset.univ.filter (fun i:I=>token D (some (point i))=1)=nativeHighSites D:=by
   ext i
   simp only[token,marks_eq,badge,nativeHighSites,Finset.mem_filter]
   split_ifs<;>simp[*]
  rw[e]
include NL in
theorem markedSum60 (clear:∀j:I,2≤ D.k j→ T.eval (BinaryIRSProfile.domain j)≠0) (f:Twin s):
  (∑x∈(places t.W).filter (fun x=>token D x=1),t.excess60 x)≤
  tag60 t.tier.e*((tags47 D).card:ℝ)+Twin.unit60 t.tier.e*(((∑i∈nativeHighSites D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2):ℕ):ℝ)
   -11*D.n3)+grossPeak72 t.tier.e*D.n3:=by
  rw[t.markGrid60]
  have b:=Finset.sum_le_sum (s:=nativeHighSites D) fun i hi=>t.singleNet60 NL clear f i (Finset.mem_filter.mp hi).2
  simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,high_mass,←Nat.cast_sum] at b
  have p:=hit_mass (nativeHighSites D) (tags47 D)
  exact b.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left p (tag60nn t.tier.high)) le_rfl) le_rfl)
end Survey
end Field44
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end EarlierProof

section
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial
open B6401ContactKerD B6407Prefix Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
/-- Count only the common vertical part paid for by the leading coefficient.
The cost is zero in both neighboring degrees. -/
def leadCost68 (e:ℕ) (B:BiPoly L):ℝ:=
 if e=14 then Outside.leadRate72*((B.coeff 14).rootMultiplicity 0:ℝ) else 0
theorem leadCost68_nonneg (e:ℕ) (B:BiPoly L):0≤leadCost68 e B:=by
 unfold leadCost68
 have := Outside.leadRate72_pos
 split<;>positivity
namespace Outside
variable {h B:L[X][X]} {e c v t:ℕ} {P Q:I→ L[X]}
section
/-- A degree-thirteen site with positive local order uses the simultaneous
    projection at 7V/13. The upper bound includes the home charge. -/
theorem improved71 [Fintype I] [Infinite L] {z:ℝ} (pos:0< Fintype.card I)
  (e13:e=13) (tt:t=0) (pv:0<v) (ze:z=zFlex60 e) (lo:13≤ e) (hi:e≤15) (hd:(C (X^c)*h).natDegree=4) (bd:B.natDegree≤ e)
  (rn:resultant (C (X^c)*h) B 4 e ≠0) (hn:h.map (evalRingHom 0)≠0)
  (vp:0< v→ B.map (evalRingHom 0)≠0) (qn:∀i,Q i≠0)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (fn:∀i,form (C (X^c)*h) 4 (P i) (Q i)≠0)
  (raw:∀i,X^(3*rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))+2*v) ∣
   X^(2*t)*form B e (P i) (Q i)):
  let n:ℝ:=Fintype.card I
  let a:=fun i=>rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))
  let M:=capV a (fun _=>0) v
  6*(z/n)*(∑i,(a i:ℝ))+recovery60 e*v-
   rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)-3*(z/n)^2*(∑i,∑j,kernel P Q M i j)
    +14*(v:ℝ)≤18*(c:ℝ)+26*t+leadCost68 e B:=by
  subst e t z
  intro n a M
  let b:=fun i=>rootMultiplicity 0 (form h 4 (P i) (Q i))
  have eq (i:I):a i=b i+c:=(charge h _ _ _ _ (fn i)).2
  let V:=3*c+2*v
  have vf:0<V:=by unfold V;omega
  have fn0:=vp pv
  have rn0:resultant h B 4 13≠0:=by
   rw[resultant_C_mul_left] at rn
   exact right_ne_zero_of_mul rn
  have re:Repair h B 13 P Q b (fun _=>0) 0 V 0 0:=by
   refine ⟨Or.inl (fun _=>rfl),?_,bd,rn0,Or.inl hn,fun _=>⟨rfl,fn0⟩,
    qn,pq,fun i=>(charge _ _ _ _ _ (fn i)).1,fun i=>rfl,?_,fun a=>by omega⟩
   ·have f:h≠0:=by intro z;rw[z,Polynomial.map_zero] at hn;contradiction
    rw[natDegree_mul (C_ne_zero.mpr (pow_ne_zero c X_ne_zero)) f,natDegree_C,zero_add] at hd
    exact hd
   intro i
   have g:=raw i
   rw[mul_zero,pow_zero,one_mul] at g
   rw[show 3*b i+V=3*a i+2*v by rw[eq];unfold V;omega]
   exact g
  have cap (i:I):3*b i+V+0*0≤ M i:=by
   change _≤3*a i+2*v+2*0
   rw[eq];unfold V;omega
  have data:Inputs h B 4 13 P Q b (demand b (fun _=>0) V 0) M:=by
   simpa only [pow_zero,C_1,one_mul] using re.inputs cap
  have hs:Seal h B 4 13 P Q b (demand b (fun _=>0) V 0):=by
   intro i
   refine ⟨B,bd,by simp,rfl,fun _=>rfl,fun j _=>?_⟩
   rw[show 2*b j+demand b (fun _=>0) V 0 j=3*b j+V by unfold demand;omega]
   exact re.raw j
  obtain ⟨R,T,H,U,rp,_,_,_,_,_,_,_,vol,bd'⟩:=data.flexPos60 (fun i=>by have:=cap i;omega)
    (fun i=>Nat.zero_le _) re.trial (c:=0) (V:=V) (fun _=>rfl) ⟨fn0,hs⟩ 0 (by norm_num)
  have np:0<n:=by unfold n;exact_mod_cast pos
  have q:=bd' (zFlex60 13/n) (7/13*V)
  rw [show zFlex60 13/n*(Fintype.card I:ℝ)=zFlex60 13 from div_mul_cancel₀ _ np.ne'] at q
  have cost:rootMultiplicity 0 (resultant (C (X^c)*h) B 4 13)=
      rootMultiplicity 0 (resultant h B 4 13)+c*13:=by
   rw[resultant_C_mul_left,←pow_mul,mul_comm]
   simpa using rootMultiplicity_mul_X_sub_C_pow (a:=(0:L)) (n:=c*13) rn0
  have te:(∑i,(a i:ℝ))=(∑i,(b i:ℝ))+n*c:=by
    simp only[eq,Nat.cast_add,Finset.sum_add_distrib,Finset.sum_const,
     Finset.card_univ,nsmul_eq_mul,n]
  rw [cost,te,mul_add,←mul_assoc (6*_) n,mul_assoc 6 _ n,div_mul_cancel₀ _ np.ne']
  norm_num[leadCost68,recovery60,zFlex60] at vol q ⊢
  have vp0:0≤(V:ℝ):=Nat.cast_nonneg _
  have ve:(V:ℝ)=3*c+2*(v:ℝ):=by unfold V;push_cast;rfl
  linarith only[q,ve,mul_le_mul_of_nonneg_left vol vp0,mul_nonneg vp0 rp,
     Nat.cast_nonneg (α:=ℝ) c,Nat.cast_nonneg (α:=ℝ) v]
/-- At the remaining sites the content estimate suffices. Charge the
    leading order only in degree fourteen, and reserve one unit of
    content for a possible remote site in degree thirteen. -/
theorem billed60 (home:Bool) [Fintype I] [Infinite L] {z:ℝ} (pos:0< Fintype.card I)
  (top:e=14→B.coeff 14≠0) (ze:z=zFlex60 e) (lo:13≤ e) (hi:e≤15) (hd:(C (X^c)*h).natDegree=4) (bd:B.natDegree≤ e)
  (rn:resultant (C (X^c)*h) B 4 e ≠0) (hn:h.map (evalRingHom 0)≠0)
  (vp:0< v→ B.map (evalRingHom 0)≠0) (qn:∀i,Q i≠0)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (fn:∀i,form (C (X^c)*h) 4 (P i) (Q i)≠0)
  (raw:∀i,X^(3*rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))+2*v) ∣
   X^(2*t)*form B e (P i) (Q i)):
  let n:ℝ:=Fintype.card I
  let a:=fun i=>rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))
  let M:=capV a (fun _=>0) v
  6*(z/n)*(∑i,(a i:ℝ))+recovery60 e*v-
   rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)-3*(z/n)^2*(∑i,∑j,kernel P Q M i j)
    +(if home=true ∧ t=0 then homeRate72 e else 0)*(v:ℝ)≤outside72 e home*(c:ℝ)+26*t+leadCost68 e B:=by
  have pay (r:ℕ) (div:C (X^r)∣B) (he:e=14):leadRate72*r≤leadCost68 e B:=by
   have mul:r≤(B.coeff 14).rootMultiplicity 0:=by
    apply (le_rootMultiplicity_iff (a:=0) (top he)).mpr
    obtain ⟨qz,hz⟩:=div
    rw[hz,coeff_C_mul,C_0,sub_zero]
    exact dvd_mul_right _ _
   rw[leadCost68,if_pos he]
   exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr mul) leadRate72_pos.le
  by_cases up:home=true ∧ t=0 ∧ e=13 ∧ 0<v
  ·obtain ⟨hm,ht,he,pv⟩:=up
   simpa [hm,ht,he,homeRate72,outside72,unitPrice72,show (3:ℝ)*6=18 by norm_num] using
     improved71 pos he ht pv ze lo hi hd bd rn hn vp qn pq fn raw
  intro n a M
  apply le_sub_iff_add_le.mp
  apply billed68 pos _ hd bd rn hn vp qn pq fn raw
  intro V k r div sp net
  have p:=outsideFee72 e c v t V k r _ (leadCost68_nonneg e B) (pay r div) lo hi sp net
  rw[ze]
  have nn:0≤(v:ℝ):=by positivity
  have cn:0≤(c:ℝ):=by positivity
  by_cases m:e=13
  ·have alt:home=true ∧ t=0 → v=0:=by intro ht;by_contra hp;exact up ⟨ht.1,ht.2,m,by omega⟩
   by_cases hh:home=true ∧ t=0
   ·norm_num[m,hh.1,hh.2,alt hh,outside72,unitPrice72] at p ⊢
    linarith
   rw[if_neg hh]
   cases home<;>norm_num[m,outside72,unitPrice72] at p ⊢<;>linarith
  have same:outside72 e home=outside72 e false:=by simp[outside72,m]
  rw[same]
  have nb:0≤homeRate72 e*v:=by unfold homeRate72;split_ifs<;>positivity
  by_cases e14:e=14
  ·rw[if_pos e14] at p
   split_ifs<;>linarith only[p,nb]
  simp [homeRate72,m,e14] at p ⊢
  exact p
/-- The non-home estimate leaves enough to pay for every pole order in
    the coarse site inequality. At the anchor the sharper estimates
    replace this coarse payment. -/
theorem finiteBill72 (e:ℕ) (d u t q r:ℝ) (div:3*d≤3*u+3*t+q)
    (dn:0≤d) (un:0≤u) (tn:0≤t) (rn:0≤r) :
    outside72 e false*d+26*t≤40*u+55*t+23*r+unitPrice72 e*q:=by
 have rate:outside72 e false≤3*unitPrice72 e:=by
  unfold outside72
  split
  ·linarith only[unitPrice72_ge e]
  exact le_rfl
 have high:unitPrice72 e≤9:=by unfold unitPrice72;split_ifs<;>norm_num
 have pos:0≤unitPrice72 e:=by linarith only[unitPrice72_ge e]
 linarith only[un,tn,rn,mul_le_mul_of_nonneg_right rate dn,mul_le_mul_of_nonneg_left div pos,
    mul_le_mul_of_nonneg_right high un,mul_le_mul_of_nonneg_right high tn]
end
end Outside
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option maxHeartbeats 320000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial
open B6401ContactKerD B6407Prefix Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
namespace Frame
variable {w G H J e:ℕ} {g h B:L[X][X]} {P Q:I→ L[X]} (f:Frame w G H J e g h B P Q)
include f
theorem unmarked60 (home:Bool) [Fintype I] [Infinite L] {z:ℝ}
  (pos:0< Fintype.card I) (ze:z=zFlex60 e)
  (top:e=14→B.coeff 14≠0) (lo:13≤ e) (hi:e≤15) (x:Option L) (T:L[X])
  (raw:∀i,X^(3*valueG w H 4 h P Q x i+2*varG w G g x) ∣
   X^(2*tord T x)*form (chart w J B x) e (up w P Q x i) (dn Q x i))
  (p:Option L→ I→ℕ) (pe:p x=fun _=>0):
  ∃c:ℕ,(C (X^c):L[X][X])∣chart w H h x ∧
  let n:ℝ:=Fintype.card I
  6*(z/n)*(∑i,(valueG w H 4 h P Q x i:ℝ))+recovery60 e*varG w G g x-
   varRes w H J e h B x-3*(z/n)^2*(∑i,∑j,metric w G H g h P Q p x i j)
    +(if home=true ∧ tord T x=0 then Outside.homeRate72 e else 0)*(varG w G g x:ℝ)≤Outside.outside72 e home*(c:ℝ)+26*tord T x+leadCost68 e (chart w J B x):=by
  have n:=chart_ne f.hSheet.gn w H x
  obtain ⟨c,u,v,pr⟩:=primitiveFactor n.1
  have bd:(chart w J B x).natDegree≤ e:=by
   by_cases bn:B=0
   ·subst B
    cases x
    ·exact (infinity_ordinate _ _ _).trans f.sheet.bd
    exact natDegree_map_le.trans f.sheet.bd
   exact (chart_ne bn w J x).2.trans_le f.sheet.bd
  have hd:=n.2.trans f.hd
  have rn:=f.chart_rn x
  have fn (i:I):form (chart w H h x) 4 (up w P Q x i) (dn Q x i)≠0:=by
   rw[up,dn,form_place 4 f.hc (f.sheet.pd i)]
   exact uni_ne (f.fn i) _ _
  refine ⟨c,⟨u,v⟩,?_⟩
  rw[v] at hd
  rw[v] at rn
  unfold valueG at raw
  rw[v] at fn raw
  unfold metric valueG varRes
  rw[pe,v]
  have localTop:e=14→(chart w J B x).coeff 14≠0:=by
   intro eq
   rw[coeChart]
   exact uni_ne (top eq) _ _
  have pay:=Outside.billed60 home (P:=up w P Q x) (Q:=dn Q x) (c:=c) (h:=u) (B:=chart w J B x) (v:=varG w G g x) (t:=tord T x) pos localTop ze lo hi hd bd rn pr (f.posPrim x)
   (fun i=>uni_ne (f.sheet.qn i) _ _) (f.sheet.local_pair x) fn raw
  exact pay
end Frame
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
end
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Field44
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
def net68 (x:Option L):ℝ:=
 t.excess60 x-leadCost68 t.tier.e (chart W₀ t.tier.J A x)
theorem leNet68 (x:Option L):t.net68 x≤t.excess60 x:=
 sub_le_self _ (leadCost68_nonneg _ _)
theorem net13 (he:t.tier.e=13) (x:Option L):t.net68 x=t.excess60 x:=by
 simp [net68,leadCost68,show t.tier.e≠14 by omega]
omit pricing in
theorem top68 (he:t.tier.e=14):A.coeff 14≠0:=by
 have d:=t.tier.actual14 he
 have n:A≠0:=by intro z;rw[z,natDegree_zero] at d;omega
 simpa only [d] using (show A.coeff A.natDegree≠0 from leadingCoeff_ne_zero.mpr n)
theorem restore68 (b₀:ℝ) (bound:(∑x∈places t.W,t.net68 x)≤b₀):
 (∑x∈places t.W,t.excess60 x)≤b₀+(if t.tier.e=14 then Outside.leadRate72*((t.tier.J:ℝ)-14*(W₀:ℕ)) else 0):=by
 simp only [net68,Finset.sum_sub_distrib] at bound
 refine (sub_le_iff_le_add.mp bound).trans (add_le_add_right ?_ _)
 by_cases eq:t.tier.e=14
 ·have nz:=t.top68 eq
  have c:=t.tier.bc 14 nz
  have u:(A.coeff 14).natDegree≤t.tier.J-14*W₀:=by omega
  have m:=boundUni t.W nz u
  simp only [leadCost68,if_pos eq,coeChart,←Finset.mul_sum,←Nat.cast_sum]
  rw[←show ((t.tier.J-14*W₀:ℕ):ℝ)=(t.tier.J:ℝ)-14*(W₀:ℕ) by
      rw[Nat.cast_sub (show 14*W₀≤t.tier.J by omega)];push_cast;rfl]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast m) Outside.leadRate72_pos.le
 simp only [leadCost68,if_neg eq,Finset.sum_const_zero,le_refl]
include NL in
theorem unsite70 (home:Bool) (x:Option L) (hx:¬token D x=1)
  (zero:∀y,x=some y→ marksLow D T y=0):
  ∃c:ℕ,(C (X^c):BiPoly L)∣chart W₀ H₀ h₀ x∧t.net68 x+(if home=true ∧ tord (μ T) x=0 then Outside.homeRate72 t.tier.e else 0)*(varG W₀ t.tier.G a x:ℝ)≤Outside.outside72 t.tier.e home*(c:ℝ)+26*tord (μ T) x:=by
  have tx:token D x=0:=by have:=token_le D x;omega
  let p:=wage t.P t.Q (target D) (marksLow D T)
  have px:p x=fun _=>0:=by
   funext i
   cases x with
   | none=>rfl
   | some y=>simp only[p,wage,zero y rfl,ite_self]
  have n:0< Fintype.card (↥t.labels):=by
   rw[Fintype.card_coe]
   exact lt_of_lt_of_le (by decide:0<70000000) t.n
  obtain ⟨c,div,fee⟩:=t.frame.unmarked60 home n rfl t.top68 t.tier.low t.tier.high x (μ T) (t.raw NL x) p px
  refine ⟨c,div,?_⟩
  unfold net68
  rw [sub_add_eq_add_sub]
  apply sub_le_iff_le_add.mpr
  unfold excess60
  simp only[←show p=wage t.P t.Q (target D) (marksLow D T) from rfl,metricW,capW,tx,
   Nat.add_zero,px,Nat.cast_zero,Finset.sum_const_zero,mul_zero,add_zero,sub_zero]
  simp only[metric,px] at fee
  exact fee
include NL in
theorem unsite60 (x:Option L) (hx:¬token D x=1)
  (zero:∀y,x=some y→ marksLow D T y=0):
  ∃c:ℕ,(C (X^c):BiPoly L)∣chart W₀ H₀ h₀ x∧t.net68 x≤Outside.outside72 t.tier.e false*(c:ℝ)+26*tord (μ T) x:=by
  obtain ⟨c,dv,b⟩:=t.unsite70 NL false x hx zero
  exact ⟨c,dv,by simpa using b⟩
end Survey
end Field44
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitFlexOutside60

section UnitFlexFinite60
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Field44
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open B6430Wall1R AbForce48 LinearJet.Pencil.Reduced.Roof47
variable {s:KerD45Syzygy D} {r U:K[X]}
local notation "ordK("x","P")" => rootMultiplicity x (μ P)
open Twin (unit60)
set_option maxHeartbeats 2000000
include NL in
theorem finiteOne60
  {f:Twin s} (m:Clip f T r U) (tp:TInput47 D T) (rn:r≠0)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1)
  (c:ℝ) (hc:c=0∨c=1∧(μ (D.gj 2)).eval x=0∧t.tier.e=13∧μ (D.gj 2)∣A.coeff 13∧∃j:I,point j=x∧D.k j=1∧T.eval (BinaryIRSProfile.domain j)≠0):
  t.net68 (some x)+c≤(if x∈lowSet D then lowBase60 t.tier.e else 0)+
   (40*(ordK(x,U):ℝ)+55*ordK(x,T)+23*ordK(x,r)+unit60 t.tier.e*ordK(x,m.q)):=by
  by_cases hx':∃j:I,point j=x∧D.k j=1∧T.eval (BinaryIRSProfile.domain j)≠0
  ·obtain ⟨j,rfl,hj,cl⟩:=hx'
   have hj':point j∈lowSet D:=Finset.mem_image.mpr
    ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,rfl⟩
   rw[if_pos hj']
   obtain ⟨d,div,fee⟩:=t.lowSingle60 NL j hj cl c (hc.imp_right fun h=>⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩)
   have b:=m.finite t.ct tp aux (point j) hx div
   refine (add_le_add_left (t.leNet68 _) _).trans (fee.trans ?_)
   have b':3*(d:ℝ)≤3*ordK(point j,U)+3*ordK(point j,T)+ordK(point j,m.q):=by exact_mod_cast b
   have h1:0≤(ordK(point j,r):ℝ):=by positivity
   have h2:0≤(ordK(point j,T):ℝ):=by positivity
   have h3:0≤(ordK(point j,U):ℝ):=by positivity
   have h4:0≤(ordK(point j,m.q):ℝ):=by positivity
   by_cases md:d=0∧markFour51 D j
   case neg=>
    rw[if_neg md]
    unfold unit60 unitPrice72
    split_ifs<;>linarith only[b',h1,h2,h3,h4]
   rw[if_pos md]
   obtain ⟨rfl,mt⟩:=md
   rw[Nat.cast_zero,mul_zero,add_zero]
   split
   ·rename_i deep
    have p:=m.lowMarkerPay60 rn j hx cl mt
    rw[if_pos deep] at p
    have p':(4:ℝ)≤4*ordK(point j,r)+ordK(point j,m.q):=by exact_mod_cast p
    unfold unit60
    split_ifs<;>linarith only[p',h1,h2,h3,h4]
   ·rename_i deep
    have p:=m.lowMarkerPay60 rn j hx cl mt
    rw[if_neg deep] at p
    have pn:1≤ordK(point j,r)+ordK(point j,m.q):=by omega
    have p':(1:ℝ)≤ordK(point j,r)+ordK(point j,m.q):=by exact_mod_cast pn
    unfold unit60 unitPrice72
    split_ifs<;>linarith only[p',h1,h2,h3,h4]
  have cz:c=0:=hc.resolve_right (fun k=>hx' k.2.2.2.2)
  rw[cz,add_zero]
  have zero:∀y,some x=some y→marksLow D T y=0:=by
   intro y eq
   obtain rfl:=Option.some.inj eq
   by_cases ongrid:∃j:I,point j=x
   case neg=>exact off_marksLow D T ongrid
   obtain ⟨j,rfl⟩:=ongrid
   rw[marksLow_eq,badgeLow,if_neg]
   rintro (k|ll)
   ·apply hx
    rw[token,marks_eq,badge,if_pos k]
   exact hx' ⟨j,rfl,ll⟩
  obtain ⟨d,div,pay⟩:=t.unsite60 NL (some x) hx zero
  have b:=m.finite t.ct tp aux x hx div
  have dc:0≤(if x∈lowSet D then lowBase60 t.tier.e else 0):=by
   unfold lowBase60;split_ifs<;>norm_num
  refine pay.trans (le_trans ?_ (le_add_of_nonneg_left dc))
  change Outside.outside72 t.tier.e false*(d:ℝ)+26*ordK(x,T)≤_
  have b':3*(d:ℝ)≤3*ordK(x,U)+3*ordK(x,T)+ordK(x,m.q):=by exact_mod_cast b
  exact Outside.finiteBill72 t.tier.e _ _ _ _ _ b' (by positivity) (by positivity)
    (by positivity) (by positivity)

theorem unmarkedSplit60 :
  (∑x∈(places t.W).filter (fun x=>¬token D x=1),t.excess60 x)=
  t.excess60 none + ∑x∈t.W.filter (fun x=>¬token D (some x)=1),t.excess60 (some x):=by
  rw[Finset.sum_filter,places,Finset.sum_insert (by simp),Finset.sum_image
   (show Function.Injective (some:L→ Option L) from fun _ _ h=>Option.some.inj h).injOn,
   Finset.sum_filter,if_pos (show ¬token D none=1 by rw[token];omega)]

theorem unmarkedSplit68 :
  (∑x∈(places t.W).filter (fun x=>¬token D x=1),t.net68 x)=
  t.net68 none + ∑x∈t.W.filter (fun x=>¬token D (some x)=1),t.net68 (some x):=by
  rw[Finset.sum_filter,places,Finset.sum_insert (by simp),Finset.sum_image
   (show Function.Injective (some:L→ Option L) from fun _ _ h=>Option.some.inj h).injOn,
   Finset.sum_filter,if_pos (show ¬token D none=1 by rw[token];omega)]
end Survey
end Field44
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitFlexFinite60

section UnitFlexSignal60
section EarlierProof
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
/-- Preserve the population-scaling interface for callers taking a
    measured hit count or an enlarged metric. With the new degree-thirteen
    coefficient the permissible lower bound on η is one. -/
theorem scale60 (z η n w H G q p N A r budget:ℝ)
  (zl:13/2≤ z) (zu:z≤46/5) (hl:1≤ η) (nn:70000000≤ n) (wl:0≤ w) (hlH:0≤ H)
  (hu:H≤4569306) (gl:0≤ G) (nl:0≤ N) (nu:N≤2097152)
  (al:0≤ A) (au:A≤1477140) (ru:r≤8701)
  (ql:0≤ q) (qu:q≤ n*r) (pn:n*A≤ p)
  (ineq:6*(z/n)*(n*H+4*q)+6*(z/n)*η*p-
  3*(z/n)^2*(3*(n*H+4*q)+2*n*G+2*p+n*N+(n-1)*(n*w+2*q))≤ budget):
  6*z*(H+4*r+η*A)-3*z^2*(w+2*r)≤ budget+70+G/100000:=by
 exact Global72.scale72 z η n w H G q p N A r budget zl zu hl nn wl hlH hu gl nl nu al au ru ql qu pn ineq
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Field44
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open B6430Wall1R AbForce48 LinearJet.Pencil.Reduced.Roof47
variable {s:KerD45Syzygy D} {r U:K[X]}
local notation "ordK("x","P")" => rootMultiplicity x (μ P)
open Twin (unit60)
include t in
theorem excessSum60:
  let z:ℝ:=zFlex60 t.tier.e
  let n:ℝ:=Fintype.card (↥t.labels)
  let p:=wage t.P t.Q (target D) (marksLow D T)
  let η:ℝ:=etaFlex60 t.tier.e
  let N₀:=2097152-(D.n0:ℝ)-D.n1
  6*(z/n)*massV H₀ 4 t.Q+6*(z/n)*η*massK t.W p+29*N₀-3*(η+3)^2*N₀+
  recovery60 t.tier.e*(t.tier.G:ℝ)-
  ((t.tier.e:ℝ)*(H₀:ℕ)+4*t.tier.J-4*t.tier.e*(W₀:ℕ))-
  3*(z/n)^2*(3*massV H₀ 4 t.Q+2*n*t.tier.G+2*massK t.W p+n*N₀+areaD W₀ t.Q) ≤
   ∑x∈places t.W,t.excess60 x:=by
  intro z n p η N₀
  simp only[excess60,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
   t.totalA,t.totalG,t.totalToken]
  apply sub_le_sub
  ·exact sub_le_sub le_rfl t.totalRes
  ·exact mul_le_mul_of_nonneg_left t.totalMetricW (by positivity)
theorem line60 (ax budget:ℝ) (ax0:0≤ax) (ax1:ax≤1477140)
 (cnt:(Fintype.card (↥t.labels):ℝ)*ax≤massK t.W (wage t.P t.Q (target D) (marksLow D T)))
 (width:b+T.natDegree≤8701) (hht:H₀≤4569306)
 (bound:(∑x∈places t.W,t.excess60 x)≤budget):
 let w:ℝ:=W₀
 let ht:ℝ:=H₀
 let z:ℝ:=zFlex60 t.tier.e
 let η:ℝ:=etaFlex60 t.tier.e
 let r:ℝ:=(b:ℝ)+T.natDegree
 6*z*(ht+4*r+η*ax)-3*z^2*(w+2*r)≤
  budget-(29-3*(η+3)^2)*(2097152-(D.n0:ℝ)-D.n1)-
  recovery60 t.tier.e*t.tier.G+
  ((t.tier.e:ℝ)*ht+4*t.tier.J-4*t.tier.e*w)+70+(t.tier.G:ℝ)/100000:=by
 intro w ht z η r
 have p:=(t.excessSum60).trans bound
 have ne:70000000≤(Fintype.card (↥t.labels):ℝ):=by rw[Fintype.card_coe];exact_mod_cast t.n
 have low:0≤2097152-(D.n0:ℝ)-D.n1:=by
  have k:=D.n_sum_eq_N
  norm_num[N] at k
  have nn:(D.n0:ℝ)+D.n1≤2097152:=by exact_mod_cast (by omega:D.n0+D.n1≤2097152)
  linarith
 have up:2097152-(D.n0:ℝ)-D.n1≤2097152:=by linarith
 apply scale60 z η (Fintype.card (↥t.labels)) w ht t.tier.G _
   (massK t.W (wage t.P t.Q (target D) (marksLow D T))) _ ax r _
   (by unfold z zFlex60;split_ifs<;>norm_num) (by unfold z zFlex60;split_ifs<;>norm_num)
   (by unfold η etaFlex60;split_ifs<;>norm_num)
   ne (by unfold w;positivity) (by unfold ht;positivity) (by unfold ht;exact_mod_cast hht)
   (by positivity) low up ax0 ax1 (by unfold r;exact_mod_cast width) _ t.totalQ cnt
 ·norm_num only [massV,areaD,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at p
  unfold w ht z η
  norm_num only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only[p]
 exact Finset.sum_nonneg fun _ _=>Nat.cast_nonneg _
end Survey
end Field44
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end EarlierProof

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Field44
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
def need60 (D:KerD45Data) (T:K[X]) (ℓ:ℕ):ℝ:=1477140-(ℓ:ℝ)-Tloss47 D T
omit pricing in
theorem signalOne60 {ℓ:ℕ} {c p q:K[X]} {A B:K[X]}
  (pa:p=c*A) (qb:q*T=c*B) (unit:IsCoprime q Ndom)
  (many:1477140≤(fitsProjective47 D p (q*T) T \ (Finset.univ.filter fun i=>D.k i=0)).card+ℓ+Tloss47 D T):
  need60 D T ℓ≤∑j:I,((if (μ A).eval (point j)=ι (D.y j)*(μ B).eval (point j)
      then badgeLow D T j else 0:ℕ):ℝ):=by
  let J:=fitsProjective47 D p (q*T) T \ (Finset.univ.filter fun i=>D.k i=0)
  have u:(1477140:ℝ)≤(J.card:ℝ)+ℓ+Tloss47 D T:=by exact_mod_cast many
  refine le_trans (b:=(J.card:ℝ)) (by unfold need60;linarith only[u]) ?_
  rw[show (J.card:ℝ)=∑i:I,if i∈J then (1:ℝ) else 0 by
    rw[←Finset.sum_filter,show Finset.univ.filter (fun i=>i∈J)=J by ext i; exact
      ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩,
      Finset.sum_const,nsmul_eq_mul,mul_one]]
  refine Finset.sum_le_sum fun i _=>?_
  by_cases hi:i∈J
  ·obtain ⟨hf,hk⟩:=Finset.mem_sdiff.mp hi
   obtain ⟨m,tn,a⟩:=Finset.mem_filter.mp hf
   have n:(q*T).eval (BinaryIRSProfile.domain i)≠0:=by
     rw[eval_mul];exact mul_ne_zero (grid_unit47 unit i) tn
   rw[qb,eval_mul] at n
   rw[pa,qb,eval_mul,eval_mul,←mul_assoc,mul_comm (D.y i),mul_assoc] at a
   have eq:(μ A).eval (point i)=ι (D.y i)*(μ B).eval (point i):=by
      change (A.map ι).eval _=_*(B.map ι).eval _
      rw[point,eval_map_apply,eval_map_apply,←map_mul]
      exact congrArg ι (mul_left_cancel₀ (left_ne_zero_of_mul n) a)
   have k:D.k i≠0:=fun h=>hk (Finset.mem_filter.mpr ⟨m,h⟩)
   have gg:2≤D.k i∨D.k i=1∧T.eval (BinaryIRSProfile.domain i)≠0:=by
    by_cases h:2≤D.k i
    ·exact .inl h
    exact .inr ⟨by omega,tn⟩
   rw[ite_eq_left hi,ite_eq_left eq,badgeLow,ite_eq_left gg];norm_num
  ·rw[ite_eq_right hi];exact Nat.cast_nonneg _
structure Joined60 (D:KerD45Data) (T r U:K[X]) (ℓ:ℕ) (P Q:ι'→ L[X]):Prop where
  signal:∀i,need60 D T ℓ≤∑j:I,(wage P Q (target D) (marksLow D T) (some (point j)) i:ℝ)
  cop:∀i,IsCoprime (μ r) (Q i)
  det:∀i j,μ r∣P i*Q j-Q i*P j
  val:∀i,∃C₀ M:L[X],IsCoprime (μ r) C₀∧IsCoprime (μ r) M ∧
   C₀^4*Push.form (D.f1.map μ) 4 (P i) (Q i)=(μ r)^4*(μ U)*M
  rc:IsCoprime r Ndom
  detT:∀i j,μ T∣P i*Q j-Q i*P j
  uv68:U∣r
  valT:∃G:L[X],G∣μ T∧G∣μ (EuclideanDomain.gcd T (D.gj 0))∧∀i,∃C₀ M:L[X],IsCoprime (μ T) C₀∧IsCoprime (μ T) M ∧
   C₀^4*Push.form (D.f1.map μ) 4 (P i) (Q i)=(μ T)^4*G*M
  den71:∀i,μ T∣Q i
namespace Survey
variable {ix b ℓ:ℕ} {r U:K[X]} {a A:BiPoly L} (t:Survey D T ix b dL a A)
omit pricing in
theorem signal60 (j:Joined60 D T r U ℓ t.P t.Q):
  (Fintype.card (↥t.labels):ℝ)*need60 D T ℓ≤ massK t.W (wage t.P t.Q (target D) (marksLow D T)):=by
  rw[massK,Finset.sum_comm]
  have b (i:↥t.labels):need60 D T ℓ≤∑x∈places t.W,(wage t.P t.Q (target D) (marksLow D T) x i:ℝ):=by
   rw[on_grid t.inc _ (by rw[wage,Nat.cast_zero]) (fun x n=>by simp[wage,off_marksLow D T n])]
   exact j.signal i
  have m:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>b i
  rw[Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at m
  exact m
end Survey
end Field44
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitFlexSignal60
