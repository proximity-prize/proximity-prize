import ProximityPrize.SubmissionBinaryLower.Z45JetBound
import ProximityPrize.SubmissionBinaryLower.WindowCharge48
import ProximityPrize.SubmissionBinaryLower.Z45OuterExteriorJetCap1_6430
set_option Elab.async false
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6445Zero
open Polynomial B6444Field B6444Jet B6430Wall1Hasse2
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open B6443Zero
theorem jet_limit {F:Type} [Field F] [CharP F 2] [IsAlgClosed F]
  (M a H:F[X]) (μ:F) (s:Finset F) (t h tax:ℕ)
  (taxBound:∀ C:Finset F,(∑ x∈C,a.rootMultiplicity x)+tax≤a.natDegree+C.card)
  (mn:M≠0) (hn:H≠0) (nn:μ≠0)
  (lin: ∀ i,M.coeff i≠0 → ∃ k:ℕ,i=2^k)
  (md:M.derivative=C μ)
  (hd:H.natDegree≤ h) (ad:a.natDegree≤ t)
  (η:BF64 →+* F) (R:Finset F) (ex v off:ℕ)
  (dirty:hasseD 2 (M*(H*z43_poly s)).derivative (H*z43_poly s).derivative=0 →
    ∀ x∈s,x∉R→4≤(H*z43_poly s).rootMultiplicity x)
  (split:M=linear η low5+(linear η high5)^(2^7))
  (deg:M.natDegree=2097152) (small:s.card+h ≤200000)
  (room:32*t+178*s.card+210*h<12*M.natDegree+48*ex+1668*v)
  (exc:Finset F) (eCount:exc.card=ex)
  (excBound: ∀ x∈exc,0<a.rootMultiplicity x∧0<H.rootMultiplicity x)
  (excGrad: ∀ x∈exc,∃ w:ℕ,2*a.rootMultiplicity x+10+
    (M*(H*z43_poly s)).derivative.rootMultiplicity x=5*w∧w%4=(2*a.rootMultiplicity x+2)%4)
  (weighted:2*s.card+(∑ x∈exc,H.rootMultiplicity x)+16*v+4*off≤
    2*(s.filter fun x=>H.rootMultiplicity x=0).card+h)
  (strong:hasseD 2 (M*(H*z43_poly s)).derivative (H*z43_poly s).derivative=0→
   3*s.card+(∑ x∈exc,H.rootMultiplicity x)+16*v+4*off≤
    3*(s.filter fun x=>H.rootMultiplicity x=0).card+h)
  (tmax:8*t+7*s.card≤2097176+h)
  (charge:s.card+ex+16*v+4*off≤(s.filter fun x=> H.rootMultiplicity x=0).card+h)
  (each:(∑ x∈s,a.rootMultiplicity x)+ex≤ a.natDegree)
  (hard:2*s.card+ex+16*v+4*off≤2*(s.filter fun x=> H.rootMultiplicity x=0).card+h)
  (triples:Finset F) (cnt:triples.card=v) (dis:Disjoint s triples)
  (hit3: ∀ x∈triples,16≤ H.rootMultiplicity x)
  (extra:s.card+2*ex+16*v+4*off≤ R.card+h)
  (hit: ∀ x∈R,M.eval x=0∧(H*z43_poly s).eval x=0∧(H*z43_poly s).derivative.eval x≠0)
  (sepExc:Disjoint s exc) (sepTriple:Disjoint exc triples)
  (first: ∀ x∈s ∪ exc,x∉R→(H*z43_poly s).eval x=0∧(H*z43_poly s).derivative.eval x=0)
  (jn:(M*(H*z43_poly s)).derivative≠0)
  (one: ∀ x∈s,H.rootMultiplicity x=0 →
   z43clean (a.rootMultiplicity x) ((M*(H*z43_poly s)).derivative.rootMultiplicity x))
  (other: ∀ x ∉ s,H.rootMultiplicity x=0 →
   z43other (a.rootMultiplicity x) ((M*(H*z43_poly s)).derivative.rootMultiplicity x)):
  (4*s.card+5*ex+32*v+4*off≤37200+3*h ∧
   127*s.card+64*(ex+16*v+4*off)≤2097152+65*h ∧
   127*s.card+128*(2*ex+16*v+4*off)≤2097152+129*h ∧
   2*s.card+2*ex+8*v≤18600+h ∧
   381*s.card+128*(ex+16*v+4*off)≤6291456+131*h) ∨
  15*s.card+8*(ex+16*v+4*off)≤9*h ∨
  (280*s.card+48*ex+136*(ex+16*v+4*off)≤4194352+144*h ∧
   759*s.card+256*(ex+16*v+4*off)+48*tax≤48*t+265*h ∧
   63*s.card+64*(2*ex+16*v+4*off)≤2097152+65*h ∧
   807*s.card+144*ex+272*(ex+16*v+4*off)≤48*t+281*h ∧
   150*s.card+48*ex+48*(ex+16*v+4*off)≤48+186*h):=by
 let clean:=s.filter fun x=> H.rootMultiplicity x=0
 let B:=H*z43_poly s
 let J:=(M*B).derivative
 have bn:B≠0:=mul_ne_zero hn (z43_poly_n s)
 have bd:B.natDegree≤ s.card+h:=by
  unfold B
  rw [natDegree_mul hn (z43_poly_n _),z43_poly_deg]
  omega
 have jd:J.natDegree≤ M.natDegree+s.card+h:=by
  have d:=natDegree_derivative_le (M*B)
  rw [natDegree_mul mn bn] at d
  unfold J
  omega
 have eq:J=M*B.derivative+C μ*B:=by rw [←md,add_comm];exact derivative_mul
 have sd:(C μ*B).natDegree≤ s.card+h:=by
  rw [natDegree_mul (C_ne_zero.mpr nn) bn,natDegree_C,zero_add];exact bd
 have cap (i:ℕ):=order43_cap M J B.derivative (C μ*B) i lin eq (s.card+h)
  ((natDegree_derivative_le B).trans ((Nat.sub_le _ _).trans bd)) sd
 have good: ∀ x∈clean,z43clean (a.rootMultiplicity x) (J.rootMultiplicity x) ∧
    B.derivative.eval x≠0:=by
  intro x hx
  obtain ⟨hs,hx⟩:=Finset.mem_filter.mp hx
  refine ⟨one x hs hx,z43_unit1 B x bn ?_⟩
  rw [rootMultiplicity_mul bn,hx,z43_poly_ord,ite_eq_left hs]
 have rest: ∀ x ∉ clean,H.rootMultiplicity x=0 →
   z43other (a.rootMultiplicity x) (J.rootMultiplicity x):=by
  intro x hx hh
  exact other x (fun p=> hx (Finset.mem_filter.mpr ⟨p,hh⟩)) hh
 have unit: ∀ x,H.rootMultiplicity x=0→0<J.rootMultiplicity x →
   B.derivative.eval x≠0:=by
  intro x hh hj
  by_cases hs:x∈s
  ·exact (good x (Finset.mem_filter.mpr ⟨hs,hh⟩)).2
  have ben:B.eval x≠0:=by
   intro hx
   have hB:=(rootMultiplicity_pos bn).mpr (show B.IsRoot x from hx)
   rw [rootMultiplicity_mul bn,hh,z43_poly_ord,ite_eq_right hs] at hB
   omega
  intro be
  have hv:J.eval x=0:=(rootMultiplicity_pos jn).mp hj
  rw [eq,eval_add,eval_mul,be,mul_zero,zero_add,eval_mul,eval_C] at hv
  exact (mul_ne_zero nn ben) hv
 have dep:=(natDegree_derivative_le B).trans ((Nat.sub_le _ _).trans bd)
 change s.card+ex+16*v+4*off≤ clean.card+h at charge
 change 2*s.card+ex+16*v+4*off≤2*clean.card+h at hard
 by_cases emp:clean.card=0
 ·exact Or.inr (Or.inl (by omega))
 have cc:clean.card≤ s.card:=Finset.card_filter_le _ _
 obtain ⟨x,hx⟩:=Finset.card_pos.mp (Nat.pos_of_ne_zero emp)
 have db:B.derivative≠0:=fun z=> (good x hx).2 (by rw [z,eval_zero])
 have jl:M.natDegree+B.derivative.natDegree≤ J.natDegree:=by
  rw [eq,natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_mul mn db];linarith only [sd,deg,small,Nat.zero_le B.derivative.natDegree]),
   natDegree_mul mn db]
 have ce (x:F) (hx:x∈clean):=(Finset.mem_filter.mp hx).2
 have exlim:(∑ x∈clean,a.rootMultiplicity x)+ex≤ a.natDegree:=by
  refine le_trans (Nat.add_le_add_right ?_ _) each
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _=> Nat.zero_le _)
 have pay3 (x:F) (hx:x∈triples):16≤ B.rootMultiplicity x:=by
  unfold B
  rw [rootMultiplicity_mul bn]
  exact (hit3 x hx).trans (Nat.le_add_right _ _)
 -- Every simple site contributes to J, including simple exceptional sites.
 have all_simple (k:ℕ) (zero:∀ i,i<k→hasseD (2^i) J B.derivative=0):
   2^k*R.card≤J.natDegree:=by
  have pt (x:F) (hx:x∈R):2^k≤J.rootMultiplicity x:=by
   obtain ⟨m,b,d⟩:=hit x hx
   have j:J.eval x=0:=by
    rw [eq,eval_add,eval_mul,eval_mul,m,show B.eval x=0 from b,zero_mul,mul_zero,add_zero]
   exact Nat.le_of_dvd ((rootMultiplicity_pos jn).mpr j) (order43_div x J _ jn d k zero)
  have u:=(Finset.sum_le_sum pt).trans (B6407NativePlace.sum_multiplicities_le_degree J R)
  simpa only [Finset.sum_const,smul_eq_mul,mul_comm] using u
 have excUnit (x:F) (hx:x∈exc) (one:H.rootMultiplicity x=1):B.derivative.eval x≠0:=by
  apply z43_unit1 B _ bn
  rw [rootMultiplicity_mul bn,one,z43_poly_ord,ite_eq_right (fun h=>Finset.disjoint_left.mp sepExc h hx)]
 change 2*s.card+(∑ x∈exc,H.rootMultiplicity x)+16*v+4*off≤2*clean.card+h at weighted
 change hasseD 2 J B.derivative=0→
  3*s.card+(∑ x∈exc,H.rootMultiplicity x)+16*v+4*off≤3*clean.card+h at strong
 have mass:ex≤∑ x∈exc,H.rootMultiplicity x:=by
  have pt (x:F) (hx:x∈exc):1≤H.rootMultiplicity x:=(excBound x hx).2
  simpa only [Finset.sum_const,smul_eq_mul,mul_one,eCount] using Finset.sum_le_sum pt
 rcases probe a J B.derivative H clean (s.card+h) jn ex tax (taxBound clean) exlim exc triples eCount excBound excGrad excUnit hit3
   dep cap good ce rest unit with lose|little|high|bounded
 ·exfalso
  linarith only [lose,dep,jl,ad,cc,hd,room,cnt]
 ·exact Or.inr (Or.inl (by linarith only [little,hard]))
 ·have sepAll:Disjoint (s ∪ exc) triples:=Finset.disjoint_union_left.mpr ⟨dis,sepTriple⟩
  have cleanSub:clean ⊆ R:=by
   intro y hy
   by_contra hnR
   exact (good y hy).2 (first y (Finset.mem_union_left _ (Finset.mem_filter.mp hy).1) hnR).2
  have cr:=Finset.card_le_card cleanSub
  have cut:=finish_jet η M B J B.derivative μ split deg jn mn nn h s R triples exc sepExc sepAll bn rfl pay3 bd small (twice_der47 B) eq high.2 hit (dirty (high.2 1 (by decide))) first
  left
  have third:=strong (high.2 1 (by decide))
  rcases cut with empty | ⟨pay,deep⟩
  ·exact False.elim (emp (Nat.eq_zero_of_le_zero (cr.trans empty.le)))
  exact ⟨by linarith only [pay,eCount,cnt,cr,hard],
   by linarith only [high.1,hard,jd,deg],
   by linarith only [all_simple 7 high.2,extra,jd,deg],
   by rw [eCount,cnt] at deep;exact deep,
   by linarith only [high.1,third,mass,jd,deg]⟩
 obtain ⟨a0,tx,b0,zero⟩:=bounded
 right;right
 have third:=strong (zero 1 (by decide))
 exact ⟨by linarith only [a0,weighted,hard,tmax,ad,Nat.zero_le s.card,Nat.zero_le h],
  by linarith only [tx,ad,third,mass],
  by linarith only [all_simple 6 zero,extra,jd,deg],
  by linarith only [a0,third,mass,ad],
  by linarith only [b0,dep,jl,ad,hd,deg,tmax,third,mass]⟩
end
end ProximityPrize.SubmissionBinaryLower.B6445Zero
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6445Zero
open B6443Zero B6444Field
open B6430ZeroMiddleDirect B6430Wall1Hasse2
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N Ndom)
open B6401ContactKerD B6401QuotInterp B6401KerDOrders
open B6407Table4Common B6407Table4Common.KerD45Data B6407Table4Common.KerD45Syzygy
open B6407ExteriorNative B6407TerminalResultant B6407ProfileTowerMinors B6407ZeroMiddle
open B6407NativePlace (sum_multiplicities_le_degree sum_multiplicities_eq_degree)
open B6407H16Total (nativeExceptional)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
section
noncomputable def simple_sites (D:KerD45Data) (H:L[X]):Finset L:=
 let B:=H*z43_poly (z43_sites D 1)
 (Finset.univ.map z43_node).filter (fun x=> B.eval x=0∧B.derivative.eval x≠0)
/-- The extra roots in the denominator estimate lie off the evaluation domain.
At each such common root the residual factor itself loses four degrees. -/
theorem z46_off_domain {D:KerD45Data} (S:KerD45Syzygy D)
  (mid:D.gj 1=0)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  {H:L[X]} (hn:H≠0) (eq:z43_rhs D=z43_lhs D*H)
  (outside:Finset L) (common: ∀ x∈outside,(∀ i:I,ι (BinaryIRSProfile.domain i)≠x) ∧
   ((D.gj 2).map ι).eval x=0∧((D.gj 0).map ι).eval x=0):
  (∑ i,H.rootMultiplicity (z43_node i))+4*outside.card≤ H.natDegree:=by
 let nodes:=Finset.univ.map z43_node
 have dis:Disjoint nodes outside:=by
  refine Finset.disjoint_left.mpr ?_
  intro x h hx
  obtain ⟨i,_,hi⟩:=Finset.mem_map.mp h
  exact (common x hx).1 i hi
 have credit (x:L) (hx:x∈outside):4≤ H.rootMultiplicity x:=by
  obtain ⟨away,ax,cx⟩:=common x hx
  have away': ∀ i,z43_node i≠x:=away
  have e:=z43_eqord D hn eq x
  rw [rootMultiplicity_Ndom_outside x away,ite_eq_right (z43_away_not_mem away' D 0),
    ite_eq_right (z43_away_not_mem away' D 1),mul_zero,add_zero,add_zero,add_zero] at e
  have u:=z43_normal S mid R T normal 0 x
  dsimp only at u
  have l:=ord_ResY_lower_bound S mid 0 x 0 0 (by simp) (by simp)
  simp only [mul_zero,add_zero] at l
  have an:=(Polynomial.map_ne_zero_iff ι.injective).mpr D.g2_ne_zero
  have cn:=(Polynomial.map_ne_zero_iff ι.injective).mpr
   (zero_middle_resultant_identity S mid 0).2.2.2.1
  have ap:=(rootMultiplicity_pos an).mpr (show ((D.gj 2).map ι).IsRoot x from ax)
  have cp:0<((D.gj 0+D.gj 2*C ((0:K)^4)).map ι).rootMultiplicity x:=by
   apply (rootMultiplicity_pos cn).mpr
   simpa [Polynomial.IsRoot] using cx
  have w:=u.2.1
  omega
 have hits:=Finset.sum_le_sum credit
 rw [Finset.sum_const,smul_eq_mul] at hits
 have d:=sum_multiplicities_le_degree H (nodes ∪ outside)
 rw [Finset.sum_union dis] at d
 unfold nodes at d
 rw [Finset.sum_map] at d
 omega
private theorem derivative_odd48 {F:Type*} [Field F] [CharP F 2] (p:F[X]) (x:F) (pn:p≠0)
  (odd:p.rootMultiplicity x%2=1):
  p.derivative≠0∧p.derivative.rootMultiplicity x+1=p.rootMultiplicity x:=by
 let m:=p.rootMultiplicity x
 let ell:=Polynomial.X-C x
 obtain ⟨g,e,gd⟩:=p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd pn x
 have gn:g.eval x≠0:=fun z=> gd (dvd_iff_isRoot.mpr z)
 have mc:(m:F)≠0:=by
  intro zero
  have d:=(CharP.cast_eq_zero_iff F 2 m).mp zero
  have t:=Nat.mod_eq_zero_of_dvd d
  change m%2=1 at odd
  omega
 have mp:m-1+1=m:=by change m%2=1 at odd;omega
 let H:=C (m:F)*g+ell*g.derivative
 have Hx:H.eval x≠0:=by
  simpa [H,ell,eval_add,eval_mul] using (mul_ne_zero mc gn)
 have Hn:H≠0:=fun z=> Hx (by simp [z])
 have h:p.derivative=ell^(m-1)*H:=by
  rw [e,derivative_mul,derivative_X_sub_C_pow]
  change C (m:F)*ell^(m-1)*g+ell^m*g.derivative=_
  conv_lhs=> arg 2;arg 1;rw [←mp,pow_succ]
  unfold H
  ring
 have en:p.derivative≠0:=by
  rw [h]
  exact mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) Hn
 refine ⟨en,?_⟩
 rw [h,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) Hn),
  rootMultiplicity_eq_zero Hx]
 change ((Polynomial.X-C x)^(m-1)).rootMultiplicity x+0+1=m
 rw [rootMultiplicity_X_sub_C_pow,add_zero,mp]
private theorem no_single48 {D:KerD45Data} (S:KerD45Syzygy D)
  (mid:D.gj 1=0) (cap: ∀ i,D.k i≤3)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  {H:L[X]} (hn:H≠0) (eq:z43_rhs D=z43_lhs D*H)
  (i:I) (hk:D.k i=1):H.rootMultiplicity (z43_node i)≠1:=by
 intro small
 have hmap_ne: ∀ p:K[X],p≠0→p.map ι≠0:=
  fun p hp=> (Polynomial.map_ne_zero_iff ι.injective).mpr hp
 have hu:=z43_normal S mid R T normal (D.y i) (z43_node i)
 dsimp only at hu
 have hM:(Ndom.map ι).rootMultiplicity (z43_node i)=1:=rootMultiplicity_Ndom_node i
 rw [hM,mul_one] at hu
 obtain ⟨hmod,hm_ge,h1,hform⟩:=hu
 have hnode:z43_node i=ι (BinaryIRSProfile.domain i):=rfl
 have hC_dvd:(X - C (z43_node i))^(2*D.k i - 1)∣(D.gj 0+D.gj 2*C ((D.y i)^4)).map ι:=by
  have hrec:=native_receiver_power D mid i
  have heq:D.gj 2*C (D.y i)^4+D.gj 0=D.gj 0+D.gj 2*C ((D.y i)^4):=by
   rw [← map_pow];ring
  rw [heq] at hrec
  have hm:=_root_.map_dvd (Polynomial.mapRingHom ι) hrec
  rw [hnode]
  simpa only [Polynomial.coe_mapRingHom,Polynomial.map_pow,
   Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] using hm
 have hCne:(D.gj 0+D.gj 2*C ((D.y i)^4)).map ι≠0:=
  hmap_ne _ (zero_middle_resultant_identity S mid (D.y i)).2.2.2.1
 have hCge:2*D.k i - 1≤((D.gj 0+D.gj 2*C ((D.y i)^4)).map ι).rootMultiplicity (z43_node i):=
  (Polynomial.le_rootMultiplicity_iff hCne).mpr hC_dvd
 have hb:=mul_ne_zero hn (z43_poly_n (z43_sites D 1))
 have hz:=mul_ne_zero z43_mn hb
 have q:(Ndom.map ι*(H*z43_poly (z43_sites D 1))).rootMultiplicity (z43_node i)=3:=by
  rw [rootMultiplicity_mul hz,hM,rootMultiplicity_mul hb,z43_order0,hk,small]
  decide
 have j:=(derivative_odd48 _ (z43_node i) hz (by rw [q])).2
 rw [q] at j
 change (z43J D H).rootMultiplicity (z43_node i)+1=3 at j
 have g:=(z43_gradient_native S mid eq).2 (z43_node i)
 simp only [z43_site,hk,one_ne_zero,↓reduceIte,hM,mul_one,add_zero,z43W] at g
 omega
theorem exceptional48 (D:KerD45Data) (mid:D.gj 1=0):
  (∑ x∈z43_sites D 1,((D.gj 2).map ι).rootMultiplicity x)+nativeExceptional D ≤
   ((D.gj 2).map ι).natDegree:=by
 let e:=(Finset.univ.filter fun i:I=> D.k i=2 ∧
  D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0).map z43_node
 have count:e.card=nativeExceptional D:=Finset.card_map _
 have sep:Disjoint (z43_sites D 1) e:=by
  refine Finset.disjoint_left.mpr ?_
  intro x h hx
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  have:=(z43_site D 1 i).mp h
  have:=(Finset.mem_filter.mp hi).2.1
  omega
 have nt (x:L) (hx:x∈e):1≤((D.gj 2).map ι).rootMultiplicity x:=by
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  apply (rootMultiplicity_pos (z43_an D)).mpr
  change ((D.gj 2).map ι).eval (ι (BinaryIRSProfile.domain i))=0
  rw [eval_map_apply,zero_middle_leading_eval_zero_of_exc D mid i (Finset.mem_filter.mp hi).2.2,map_zero]
 have low:=Finset.sum_le_sum nt
 rw [Finset.sum_const,smul_eq_mul,mul_one,count] at low
 have tot:=sum_multiplicities_le_degree ((D.gj 2).map ι) (z43_sites D 1 ∪ e)
 rw [Finset.sum_union sep] at tot
 exact le_trans (Nat.add_le_add_left low _) tot
private theorem order_four52 {F:Type*} [Field F] [CharP F 2] {J D:F[X]} {x:F}
  (jn:J≠0) (dn:D≠0) (four:4∣J.rootMultiplicity x) (hz:hasseD 2 J D=0)
  (two:D.rootMultiplicity x=2):False:=by
 obtain ⟨U,hU⟩:=pow_rootMultiplicity_dvd J x
 have hu:U.eval x≠0:=by
  intro h
  apply (rootMultiplicity_le_iff jn x _).mp le_rfl
  rw [pow_succ]
  obtain ⟨v,hv⟩:=dvd_iff_isRoot.mpr (show IsRoot U x from h)
  exact ⟨v,hU.trans (by rw [hv,mul_assoc])⟩
 obtain ⟨d,hd⟩:=four
 let A:=(Polynomial.X-C x)^d
 have eq:J=A^(2^2)*U:=by
  unfold A
  rw [←pow_mul,show d*2^2=J.rootMultiplicity x by omega]
  exact hU
 have an:A^(2^2)≠0:=by intro n;rw [eq,n,zero_mul] at jn;contradiction
 unfold hasseD at hz
 rw [eq,order43_frob _ _ 2 2 (by decide),ite_eq_right (by decide:(2:ℕ)≠2^2),add_zero,
  mul_left_comm D,mul_assoc (A^_),←mul_add] at hz
 have z:hasseD 2 D U=0:=by
  unfold hasseD
  have e:=(mul_eq_zero.mp hz).resolve_left an
  linear_combination e
 have div:4∣D.rootMultiplicity x:=order43_step x D U dn hu 1 (by omega) z
 omega
private theorem no_double52 {D:KerD45Data} (S:KerD45Syzygy D)
  (mid:D.gj 1=0) (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  {H:L[X]} (hn:H≠0) (eq:z43_rhs D=z43_lhs D*H)
  (hz:hasseD 2 (z43J D H) (H*z43_poly (z43_sites D 1)).derivative=0)
  (i:I) (hk:D.k i=1):H.rootMultiplicity (z43_node i)≠2:=by
 intro h
 have pm:(Ndom.map ι).rootMultiplicity (z43_node i)=1:=rootMultiplicity_Ndom_node i
 have hb:=mul_ne_zero hn (z43_poly_n (z43_sites D 1))
 have ord:(H*z43_poly (z43_sites D 1)).rootMultiplicity (z43_node i)=3:=by
  rw [rootMultiplicity_mul hb,h,z43_order0,hk]
  decide
 obtain ⟨dn,t⟩:=derivative_odd48 _ (z43_node i) hb (by rw [ord])
 obtain ⟨jn,g⟩:=z43_gradient_native S mid eq
 have u:=g (z43_node i)
 have c:=(z43_normal S mid R T normal (D.y i) (z43_node i)).1
 simp only [z43_site,hk,one_ne_zero,↓reduceIte,pm,mul_one,add_zero,z43W] at u c
 exact order_four52 (x:=z43_node i) jn dn (by omega) hz (by omega)
theorem doubled48 {D:KerD45Data} (S:KerD45Syzygy D)
  (mid:D.gj 1=0) (cap: ∀ i,D.k i≤3)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  {H:L[X]} (hn:H≠0) (eq:z43_rhs D=z43_lhs D*H)
  (k:ℕ) (ck:k≤3) (strong:k=3→hasseD 2 (z43J D H) (H*z43_poly (z43_sites D 1)).derivative=0)
  (off:ℕ) (d:(∑ i,H.rootMultiplicity (z43_node i))+4*off≤ H.natDegree):
  let exc:=(Finset.univ.filter fun i:I=> D.k i=2 ∧
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0).map z43_node
  k*D.n1+(∑ x∈exc,H.rootMultiplicity x)+16*D.n3+4*off ≤
   k*((z43_sites D 1).filter fun x=> H.rootMultiplicity x=0).card+H.natDegree:=by
 intro exc
 let clean:=(z43_sites D 1).filter fun x=> H.rootMultiplicity x=0
 let cost (i:I):=(if D.k i=2∧D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0 then
   H.rootMultiplicity (z43_node i) else 0)+(if 3≤ D.k i then 16 else 0)
 have pt: ∀ i∈(Finset.univ:Finset I),
   k*(if D.k i=1 then 1 else 0)+cost i ≤
   k*(if z43_node i∈clean then 1 else 0)+H.rootMultiplicity (z43_node i):=by
  intro i _
  have hl:=(z43_local S mid cap R T normal i).1
  have hh:=z43_eqnode D hn eq i
  by_cases hk:D.k i=1
  ·have nb:cost i=0:=by simp [cost,hk]
   have no:=no_single48 S mid cap R T normal hn eq i hk
   have no2 (h3:k=3):=no_double52 S mid R T normal hn eq (strong h3) i hk
   simp only [clean,Finset.mem_filter,z43_site,hk,true_and,nb,↓reduceIte]
   split_ifs<;>simp only [mul_one,mul_zero]<;>omega
  ·rw [ite_eq_right hk,mul_zero]
   unfold cost z43bonus at *
   split_ifs at hl ⊢<;>omega
 have hb: ∑ i,cost i=(∑ x∈exc,H.rootMultiplicity x)+16*D.n3:=by
  unfold cost exc KerD45Data.n3
  rw [Finset.sum_add_distrib,Finset.sum_map,← Finset.sum_filter,← Finset.sum_filter,
   Finset.sum_const,smul_eq_mul]
  ring
 have h:=Finset.sum_le_sum pt
 rw [Finset.sum_add_distrib,hb,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at h
 have hc: ∑ i,(if z43_node i∈clean then (1:ℕ) else 0)≤ clean.card:=by
  have f: ∑ x∈Finset.univ.map z43_node,(if x∈clean then (1:ℕ) else 0)≤ clean.card:=by
   rw [←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
   exact Finset.card_le_card fun _ h=> (Finset.mem_filter.mp h).2
  simpa only [Finset.sum_map] using f
 have c1: ∑ i,(if D.k i=1 then (1:ℕ) else 0)=D.n1:=by
  unfold KerD45Data.n1
  rw [Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,smul_eq_mul,mul_one]
 change k*D.n1+(∑ x∈exc,H.rootMultiplicity x)+16*D.n3+4*off≤k*clean.card+_
 rw [c1] at h
 have cut:=Nat.mul_le_mul_left k hc
 omega
theorem z46_charge {D:KerD45Data} (S:KerD45Syzygy D)
  (mid:D.gj 1=0) (cap: ∀ i,D.k i≤3)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  {H:L[X]} (hn:H≠0) (eq:z43_rhs D=z43_lhs D*H)
  (off:ℕ) (d:(∑ i,H.rootMultiplicity (z43_node i))+4*off≤ H.natDegree):
  D.n1+nativeExceptional D+16*D.n3+4*off ≤
   ((z43_sites D 1).filter fun x=> H.rootMultiplicity x=0).card+H.natDegree:=by
 let clean:=(z43_sites D 1).filter fun x=> H.rootMultiplicity x=0
 have pt: ∀ i∈(Finset.univ:Finset I),
   (if D.k i=1 then 1 else 0)+z43bonus D i ≤
   (if z43_node i∈clean then 1 else 0)+H.rootMultiplicity (z43_node i):=by
  intro i _
  have hl:=(z43_local S mid cap R T normal i).1
  have hh:=z43_eqnode D hn eq i
  by_cases hk:D.k i=1
  ·have nb:z43bonus D i=0:=by simp [z43bonus,hk]
   simp only [clean,Finset.mem_filter,z43_site,hk,true_and,nb,↓reduceIte]
   split_ifs<;>omega
  ·rw [ite_eq_right hk]
   omega
 have hb: ∑ i,z43bonus D i=nativeExceptional D+16*D.n3:=by
  simp only [z43bonus,Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one]
  unfold nativeExceptional KerD45Data.n3
  ring
 have h:=Finset.sum_le_sum pt
 rw [Finset.sum_add_distrib,Finset.sum_add_distrib,hb] at h
 have hc: ∑ i,(if z43_node i∈clean then (1:ℕ) else 0)≤ clean.card:=by
  have f: ∑ x∈Finset.univ.map z43_node,(if x∈clean then (1:ℕ) else 0)≤ clean.card:=by
   rw [←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
   exact Finset.card_le_card fun _ h=> (Finset.mem_filter.mp h).2
  simpa only [Finset.sum_map] using f
 have c1: ∑ i,(if D.k i=1 then (1:ℕ) else 0)=D.n1:=by
  unfold KerD45Data.n1
  rw [Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,smul_eq_mul,mul_one]
 change D.n1+nativeExceptional D+16*D.n3+4*off≤ clean.card+_
 omega
theorem z45_extra {D:KerD45Data} (S:KerD45Syzygy D)
  (mid:D.gj 1=0) (cap: ∀ i,D.k i≤3)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  {H:L[X]} (hn:H≠0) (eq:z43_rhs D=z43_lhs D*H)
  (off:ℕ) (d:(∑ i,H.rootMultiplicity (z43_node i))+4*off≤ H.natDegree):
  D.n1+2*nativeExceptional D+16*D.n3+4*off≤(simple_sites D H).card+H.natDegree:=by
 let B:=H*z43_poly (z43_sites D 1)
 let A:=simple_sites D H
 have bn:B≠0:=mul_ne_zero hn (z43_poly_n _)
 have incl (i:I) (sm:B.rootMultiplicity (z43_node i)=1):z43_node i∈A:=by
  refine Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩,
   (rootMultiplicity_pos bn).mp (by omega),z43_unit1 B _ bn sm⟩
 let cost (i:I):=(if D.k i=2∧D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0 then (2:ℕ) else 0)
   + (if 3≤ D.k i then 16 else 0)
 have pt (i:I) (_:i∈(Finset.univ:Finset I)):
   (if D.k i=1 then 1 else 0)+cost i ≤
    (if z43_node i∈A then 1 else 0)+H.rootMultiplicity (z43_node i):=by
  have hl:=(z43_local S mid cap R T normal i).1
  have hh:=z43_eqnode D hn eq i
  have sm:H.rootMultiplicity (z43_node i)+(if D.k i=1 then 1 else 0)=1→z43_node i∈A:=by
   intro one
   apply incl
   unfold B
   rw [rootMultiplicity_mul bn,z43_order0]
   exact one
  have rest:z43bonus D i≤ H.rootMultiplicity (z43_node i):=by omega
  unfold z43bonus at rest
  unfold cost
  by_cases mem:z43_node i∈A
  ·rw [ite_eq_left mem]
   split_ifs at rest ⊢<;>omega
  rw [ite_eq_right mem]
  have neg:=mt sm mem
  split_ifs at neg rest ⊢<;>omega
 have cc: ∑ i,cost i=2*nativeExceptional D+16*D.n3:=by
  simp only [cost,Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul]
  unfold nativeExceptional KerD45Data.n3
  ring
 have h:=Finset.sum_le_sum pt
 rw [Finset.sum_add_distrib,cc,Finset.sum_add_distrib] at h
 have hc:(∑ i,if z43_node i∈A then (1:ℕ) else 0)≤ A.card:=by
  have f:(∑ x∈Finset.univ.map z43_node,if x∈A then (1:ℕ) else 0)≤ A.card:=by
   rw [←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
   exact Finset.card_le_card fun _ h=> (Finset.mem_filter.mp h).2
  simpa only [Finset.sum_map] using f
 have c1: ∑ i,(if D.k i=1 then (1:ℕ) else 0)=D.n1:=by
  unfold KerD45Data.n1
  rw [Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,smul_eq_mul,mul_one]
 change D.n1+2*nativeExceptional D+16*D.n3+4*off≤ A.card+_
 omega
end
section
theorem split45:Ndom.map ι =
  linear (ι.comp (algebraMap BF64 K)) low5+(linear (ι.comp (algebraMap BF64 K)) high5)^(2^7):=by
 have map (xs:List BF64):(linear (algebraMap BF64 K) xs).map ι =
    linear (ι.comp (algebraMap BF64 K)) xs:=by
  have e:(mapRingHom ι).comp (C.comp (algebraMap BF64 K)) =
    C.comp (ι.comp (algebraMap BF64 K)):=by ext;simp
  unfold linear
  have h:=leval_map (C.comp (algebraMap BF64 K)) (mapRingHom ι) xs (Polynomial.X:K[X])
  rw [e] at h
  simpa using h
 rw [split5,Polynomial.map_add,Polynomial.map_pow,map,map]
theorem z45_global {D:KerD45Data} (S:KerD45Syzygy D)
  (mid:D.gj 1=0) (cap: ∀ i,D.k i≤3)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (outside:Finset L) (common: ∀ x∈outside,(∀ i:I,ι (BinaryIRSProfile.domain i)≠x) ∧
   ((D.gj 2).map ι).eval x=0∧((D.gj 0).map ι).eval x=0)
  (h:ℕ) (upper:8*(D.W_F-5242874)+12*D.n0+7*D.n1≤ h+2097176)
  (low:D.n1+h≤200000)
  (room:32*(D.W_F-5242874)+178*D.n1+210*h<12*2097152+48*nativeExceptional D+1668*D.n3):
  (4*D.n1+5*(nativeExceptional D)+32*D.n3+4*outside.card≤37200+3*h ∧
   127*D.n1+64*((nativeExceptional D)+16*D.n3+4*outside.card)≤2097152+65*h ∧
   127*D.n1+128*(2*nativeExceptional D+16*D.n3+4*outside.card)≤2097152+129*h ∧
   2*D.n1+2*nativeExceptional D+8*D.n3≤18600+h ∧
   381*D.n1+128*(nativeExceptional D+16*D.n3+4*outside.card)≤6291456+131*h) ∨
  15*D.n1+8*((nativeExceptional D)+16*D.n3+4*outside.card)≤9*h ∨
  (280*D.n1+48*(nativeExceptional D)+136*((nativeExceptional D)+16*D.n3+4*outside.card)≤4194352+144*h ∧
   759*D.n1+256*((nativeExceptional D)+16*D.n3+4*outside.card)+48*(BetaKernel.Table.ZeroMiddle.tax D)≤48*(D.W_F-5242874)+265*h ∧
   63*D.n1+64*(2*nativeExceptional D+16*D.n3+4*outside.card)≤2097152+65*h ∧
   807*D.n1+144*nativeExceptional D+272*(nativeExceptional D+16*D.n3+4*outside.card)≤48*(D.W_F-5242874)+281*h ∧
   150*D.n1+48*(nativeExceptional D)+48*(nativeExceptional D+16*D.n3+4*outside.card)≤48+186*h):=by
 obtain ⟨H,hn,eq⟩:=z43_construct S mid cap R T normal
 have deg:H.natDegree≤ h:=by
  have d:=z43_factor_deg D hn eq
  omega
 have loss:=z46_off_domain S mid R T normal hn eq outside common
 have charge:=z46_charge S mid cap R T normal hn eq outside.card loss
 have jn:=(z43_gradient_native S mid eq).1
 obtain ⟨md,nn,_⟩:=B6407ExteriorNative.locator_structure
 have nn':ι (Ndom.coeff 1)≠0:=fun z=> nn (ι.injective (z.trans (map_zero ι).symm))
 have md':(Ndom.map ι).derivative=C (ι (Ndom.coeff 1)):=by
  rw [derivative_map,md,Polynomial.map_C]
 have extra:=z45_extra S mid cap R T normal hn eq outside.card loss
 let B:=H*z43_poly (z43_sites D 1)
 have bn:B≠0:=mul_ne_zero hn (z43_poly_n _)
 have hit: ∀ x∈simple_sites D H,
   (Ndom.map ι).eval x=0∧B.eval x=0∧B.derivative.eval x≠0:=by
  intro x hx
  obtain ⟨mem,h⟩:=Finset.mem_filter.mp hx
  obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp mem
  refine ⟨?_,h⟩
  exact (rootMultiplicity_pos z43_mn).mp (by change 0<(Ndom.map ι).rootMultiplicity (ι (BinaryIRSProfile.domain i));rw [rootMultiplicity_Ndom_node i];decide)
 have doubled:=doubled48 S mid cap R T normal hn eq 2 (by decide) (by omega) outside.card loss
 have triples:(z43_sites D 3).card=D.n3:=by
  rw [z43_sites,Finset.card_map]
  unfold KerD45Data.n3
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  have:=cap i
  omega
 have sep:Disjoint (z43_sites D 1) (z43_sites D 3):=by
  refine Finset.disjoint_left.mpr ?_
  intro x h hx
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  have:=(z43_site D 1 i).mp h
  have:=(Finset.mem_filter.mp hi).2
  omega
 have ht (x:L) (hx:x∈z43_sites D 3):16≤ H.rootMultiplicity x:=by
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  have h3:=(Finset.mem_filter.mp hi).2
  have hl:=(z43_local S mid cap R T normal i).1
  have hh:=z43_eqnode D hn eq i
  simp [z43bonus,h3] at hl hh
  omega
 let exc:=(Finset.univ.filter fun i:I=> D.k i=2 ∧
  D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0).map z43_node
 have count:exc.card=nativeExceptional D:=Finset.card_map _
 have hx (x:L) (hx:x∈exc):0<((D.gj 2).map ι).rootMultiplicity x ∧
   0<H.rootMultiplicity x:=by
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  have mem:=(Finset.mem_filter.mp hi).2
  constructor
  ·apply (rootMultiplicity_pos (z43_an D)).mpr
   change ((D.gj 2).map ι).eval (ι (BinaryIRSProfile.domain i))=0
   rw [eval_map_apply,zero_middle_leading_eval_zero_of_exc D mid i mem.2,map_zero]
  ·have hl:=(z43_local S mid cap R T normal i).1
   have hh:=z43_eqnode D hn eq i
   have hb:1≤ z43bonus D i:=by rw [z43bonus,ite_eq_left mem];omega
   omega
 have sepExc:Disjoint (z43_sites D 1) exc:=by
  refine Finset.disjoint_left.mpr ?_
  intro x h1 h2
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp h2
  have h1':=(z43_site D 1 i).mp h1
  have h2':=(Finset.mem_filter.mp hi).2.1
  omega
 have weighted:2*D.n1+(∑ x∈exc,H.rootMultiplicity x)+16*D.n3+4*outside.card≤
   2*((z43_sites D 1).filter fun x=>H.rootMultiplicity x=0).card+h:=
  doubled.trans (Nat.add_le_add_left deg _)
 have payExc:nativeExceptional D≤∑ x∈exc,H.rootMultiplicity x:=by
  have pt (x:L) (hh:x∈exc):1≤H.rootMultiplicity x:=(hx x hh).2
  simpa only [Finset.sum_const,smul_eq_mul,mul_one,count] using Finset.sum_le_sum pt
 have grad (x:L) (hx:x∈exc):∃ w:ℕ,2*((D.gj 2).map ι).rootMultiplicity x+10+
   (z43J D H).rootMultiplicity x=5*w ∧
   w%4=(2*((D.gj 2).map ι).rootMultiplicity x+2)%4:=by
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  have hk:=(Finset.mem_filter.mp hi).2.1
  have hM:(Ndom.map ι).rootMultiplicity (z43_node i)=1:=rootMultiplicity_Ndom_node i
  have g:=(z43_gradient_native S mid eq).2 (z43_node i)
  have c:=(z43_normal S mid R T normal (D.y i) (z43_node i)).1
  refine ⟨(z43W D).rootMultiplicity (z43_node i),?_,?_⟩
  ·simpa only [z43_site,hk,show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide,↓reduceIte,hM,mul_one,add_zero] using g
  simpa only [hM,mul_one,z43W] using c
 have sepTriple:Disjoint exc (z43_sites D 3):=by
  refine Finset.disjoint_left.mpr ?_
  intro x h2 h3
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp h2
  have h3':=(z43_site D 3 i).mp h3
  have h2':=(Finset.mem_filter.mp hi).2.1
  omega
 have first: ∀ x∈z43_sites D 1 ∪ exc,x∉simple_sites D H→B.eval x=0∧B.derivative.eval x=0:=by
  intro x hy miss
  have mem:x∈Finset.univ.map z43_node:=by
   rcases Finset.mem_union.mp hy with h1|h2
   ·obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp h1
    exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
   ·obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp h2
    exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have xr:B.eval x=0:=by
   apply (rootMultiplicity_pos bn).mp
   unfold B
   rw [rootMultiplicity_mul bn,z43_poly_ord]
   rcases Finset.mem_union.mp hy with h1|h2
   ·rw [ite_eq_left h1]; omega
   ·exact (hx x h2).2.trans_le (Nat.le_add_right _ _)
  refine ⟨xr,?_⟩
  by_contra n
  exact miss (Finset.mem_filter.mpr ⟨mem,xr,n⟩)
 have taxBound (C:Finset L):
   (∑ x∈C,((D.gj 2).map ι).rootMultiplicity x)+BetaKernel.Table.ZeroMiddle.tax D≤
    ((D.gj 2).map ι).natDegree+C.card:=by
  let a:=(D.gj 2).map ι
  let T:=a.roots.toFinset ∪ C
  have sub:C⊆T:=Finset.subset_union_right
  have deg:=sum_multiplicities_eq_degree a T Finset.subset_union_left
  have red:=B6407NativePlace.reduced_leading_degree_eq_odd_sum ι (D.gj 2) D.g2_ne_zero T Finset.subset_union_left
  change BetaKernel.Table.ZeroMiddle.tax D=∑ x∈T,a.rootMultiplicity x%2 at red
  have p0:(∑ x∈T \ C,a.rootMultiplicity x%2)≤∑ x∈T \ C,a.rootMultiplicity x:=
    Finset.sum_le_sum (fun x _=>Nat.mod_le _ _)
  have p1:(∑ x∈C,a.rootMultiplicity x%2)≤C.card:=by
   have h:=(Finset.sum_le_sum (s:=C) (f:=fun x=>a.rootMultiplicity x%2)
     (g:=fun _=>1) (fun x _=>by omega))
   simpa using h
  change (∑ x∈C,a.rootMultiplicity x)+BetaKernel.Table.ZeroMiddle.tax D≤a.natDegree+C.card
  rw [←Finset.sum_sdiff sub] at deg red
  clear * - deg red p0 p1;omega
 have dirty (hz:hasseD 2 (z43J D H) B.derivative=0) (x:L)
   (hx:x∈z43_sites D 1) (miss:x∉simple_sites D H):4≤B.rootMultiplicity x:=by
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  have hk:=(Finset.mem_filter.mp hi).2
  have no:=no_single48 S mid cap R T normal hn eq i hk
  have no2:=no_double52 S mid R T normal hn eq hz i hk
  have zero:=(first _ (Finset.mem_union_left _ ((z43_site D 1 i).mpr hk)) miss).2
  have small:B.rootMultiplicity (z43_node i)≠1:=fun h=>z43_unit1 B _ bn h zero
  unfold B at small ⊢
  rw [rootMultiplicity_mul bn,z43_order0,hk] at small ⊢
  simp only [↓reduceIte] at small ⊢
  omega
 have bd:=jet_limit (Ndom.map ι) ((D.gj 2).map ι) H (ι (Ndom.coeff 1))
  (z43_sites D 1) (D.W_F-5242874) h (BetaKernel.Table.ZeroMiddle.tax D) taxBound z43_mn hn nn' z43_linear md' deg (z43_t D)
  _ (simple_sites D H) (nativeExceptional D) D.n3 outside.card dirty split45 z43_M
  (by rw [z43_first];omega) (by rw [z43_first,z43_M];exact room)
  exc count hx grad (by rw [z43_first];exact weighted) (by
   intro hz
   rw [z43_first]
   exact (doubled48 S mid cap R T normal hn eq 3 (by decide) (fun _=>hz) outside.card loss).trans
    (Nat.add_le_add_left deg _)) (by rw [z43_first];omega)
  (by rw [z43_first];omega) (exceptional48 D mid) (by rw [z43_first];omega)
  (z43_sites D 3) triples sep ht (by rw [z43_first];omega)
  hit sepExc sepTriple first jn (z43_good S mid cap R T normal hn eq) (z43_rest S mid R T normal hn eq)
 simp only [z43_first] at bd
 exact bd
end
end ProximityPrize.SubmissionBinaryLower.B6445Zero
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
open B6401Params (wY Ndom)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree
open B6401FactorBound (G_val)
open B6407Table4Common B6407NativePlace B6407ScaledShearPullback B6407SmallGateOrdinary
open B6407GradedShear B6407HomogeneousShear
open B6407MixedTotal (three regular)
open B6407GateOrdinary (count same_counts)
open B6407H16Total (exceptionalCount)
open B6407TerminalResultant (planeMap planeValue)
open scoped Classical BigOperators
set_option maxHeartbeats 2300000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
variable {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
variable {S:Finset K} {P:K→ K[X]} {Az:K→ Finset I} {z:K}
private theorem zband49 (w n m v e h u:ℕ) (wl:5242874≤ w)
  (basic:2097176+16*v+e≤8*(w - 5242874)+12*n+7*m)
  (eq:h=8*(w-5242874)+12*n+7*m-2097176):
  (16777120+(48*e+1668*v)≤214*h+150*m+1150*n→16777120+(48*((e):ℤ)+1668*(v:ℤ))≤214*(8*(((w:ℤ) - 5242874))+12*(n:ℤ)+7*(m:ℤ)-2097176)+150*(m:ℤ)+1150*(n:ℤ)) ∧
  (¬16777120+(48*e+1668*v)≤214*h+150*m+1150*n →
   32*(w-5242874)+178*m+210*h<12*2097152+48*e+1668*v ∧
   8*(w-5242874)+12*n+7*m≤ h+2097176∧m+h≤200000 ∧
   w≤5524874∧e+3*v≤101200∧v≤33734 ∧
   (∀ b:ℕ,(15*m+8*(e+16*v+4*b)≤9*h ∨
    (280*m+48*e+136*(e+16*v+4*b)≤4194352+144*h∧759*m+256*(e+16*v+4*b)+48*u≤48*(w-5242874)+265*h∧63*m+64*(2*e+16*v+4*b)≤2097152+65*h∧807*m+144*e+272*(e+16*v+4*b)≤48*(w-5242874)+281*h∧150*m+48*e+48*(e+16*v+4*b)≤48+186*h)) →
    214*(8*(((w:ℤ) - 5242874))+12*(n:ℤ)+7*(m:ℤ)-2097176)+150*(m:ℤ)+1150*(n:ℤ)≤16777120+(48*((e):ℤ)+1668*(v:ℤ))∧(15*(m:ℤ)+8*(((e):ℤ)+16*(v:ℤ)+4*(b:ℤ))≤9*(8*(((w:ℤ) - 5242874))+12*(n:ℤ)+7*(m:ℤ)-2097176)∨(280*(m:ℤ)+48*((e):ℤ)+136*(((e):ℤ)+16*(v:ℤ)+4*(b:ℤ))≤4194352+144*(8*(((w:ℤ) - 5242874))+12*(n:ℤ)+7*(m:ℤ)-2097176)∧759*(m:ℤ)+256*(((e):ℤ)+16*(v:ℤ)+4*(b:ℤ))+48*(u:ℤ)≤48*((w:ℤ)-5242874)+265*(8*(((w:ℤ) - 5242874))+12*(n:ℤ)+7*(m:ℤ)-2097176)∧63*(m:ℤ)+64*(2*((e):ℤ)+16*(v:ℤ)+4*(b:ℤ))≤2097152+65*(8*(((w:ℤ) - 5242874))+12*(n:ℤ)+7*(m:ℤ)-2097176)∧807*(m:ℤ)+144*((e):ℤ)+272*(((e):ℤ)+16*(v:ℤ)+4*(b:ℤ))≤48*((w:ℤ)-5242874)+281*(8*(((w:ℤ) - 5242874))+12*(n:ℤ)+7*(m:ℤ)-2097176)∧150*(m:ℤ)+48*((e):ℤ)+48*(((e):ℤ)+16*(v:ℤ)+4*(b:ℤ))≤48+186*(8*(((w:ℤ) - 5242874))+12*(n:ℤ)+7*(m:ℤ)-2097176)))) ∧
   (∀ a b:ℕ,¬(15*m+8*(e+16*v+4*a)≤9*h ∨
    (280*m+48*e+136*(e+16*v+4*a)≤4194352+144*h∧759*m+256*(e+16*v+4*a)+48*u≤48*(w-5242874)+265*h∧63*m+64*(2*e+16*v+4*a)≤2097152+65*h∧807*m+144*e+272*(e+16*v+4*a)≤48*(w-5242874)+281*h∧150*m+48*e+48*(e+16*v+4*a)≤48+186*h)) →
    ((4*m+5*e+32*v+4*a≤37200+3*h∧127*m+64*(e+16*v+4*a)≤2097152+65*h∧127*m+128*(2*e+16*v+4*a)≤2097152+129*h∧2*m+2*e+8*v≤18600+h∧381*m+128*(e+16*v+4*a)≤6291456+131*h) ∨
     15*m+8*(e+16*v+4*a)≤9*h ∨
     (280*m+48*e+136*(e+16*v+4*a)≤4194352+144*h∧759*m+256*(e+16*v+4*a)+48*u≤48*(w-5242874)+265*h∧63*m+64*(2*e+16*v+4*a)≤2097152+65*h∧807*m+144*e+272*(e+16*v+4*a)≤48*(w-5242874)+281*h∧150*m+48*e+48*(e+16*v+4*a)≤48+186*h)) →
    ((4*m+5*e+32*v+4*b≤37200+3*h∧127*m+64*(e+16*v+4*b)≤2097152+65*h∧127*m+128*(2*e+16*v+4*b)≤2097152+129*h∧2*m+2*e+8*v≤18600+h∧381*m+128*(e+16*v+4*b)≤6291456+131*h) ∨
     15*m+8*(e+16*v+4*b)≤9*h ∨
     (280*m+48*e+136*(e+16*v+4*b)≤4194352+144*h∧759*m+256*(e+16*v+4*b)+48*u≤48*(w-5242874)+265*h∧63*m+64*(2*e+16*v+4*b)≤2097152+65*h∧807*m+144*e+272*(e+16*v+4*b)≤48*(w-5242874)+281*h∧150*m+48*e+48*(e+16*v+4*b)≤48+186*h)) →
    214*(8*(((w:ℤ) - 5242874))+12*(n:ℤ)+7*(m:ℤ)-2097176)+150*(m:ℤ)+1150*(n:ℤ)≤16777120+(48*((e):ℤ)+1668*(v:ℤ))∧4*(m:ℤ)+5*((e):ℤ)+32*(v:ℤ)+4*(b:ℤ)≤37200+3*(8*(((w:ℤ) - 5242874))+12*(n:ℤ)+7*(m:ℤ)-2097176)∧127*(m:ℤ)+64*(((e):ℤ)+16*(v:ℤ)+4*(b:ℤ))≤2097152+65*(8*(((w:ℤ) - 5242874))+12*(n:ℤ)+7*(m:ℤ)-2097176)∧127*(m:ℤ)+128*(2*((e):ℤ)+16*(v:ℤ)+4*(b:ℤ))≤2097152+129*(8*(((w:ℤ) - 5242874))+12*(n:ℤ)+7*(m:ℤ)-2097176)∧2*(m:ℤ)+2*((e):ℤ)+8*(v:ℤ)≤18600+(8*(((w:ℤ) - 5242874))+12*(n:ℤ)+7*(m:ℤ)-2097176)∧381*(m:ℤ)+128*(((e):ℤ)+16*(v:ℤ)+4*(b:ℤ))≤6291456+131*(8*(((w:ℤ) - 5242874))+12*(n:ℤ)+7*(m:ℤ)-2097176))):=by
 constructor
 ·intro;omega
 intro small
 refine ⟨by omega,by omega,by omega,by omega,by omega,by omega, ?_, ?_⟩
 ·intro b hb
  constructor
  ·omega
  rcases hb with h|h
  ·exact .inl (by omega)
  exact .inr (by omega)
 ·intro a b na ha hb
  rcases hb with hb|hb
  ·clear na ha;omega
  have ua:=ha.resolve_right na
  have le:b≤a:=by
   by_contra! lt
   apply na
   rcases hb with h|h
   ·exact .inl (by omega)
   exact .inr (by omega)
  clear na ha hb
  omega
private theorem vcap49 {e v:ℕ} (h:e+3*v≤205379):e+3*v≤205380∧v≤68460:=by omega
theorem payment_of_zero_middle6430 (hq:q=1∨q=2) (window:ResidualWindow f)
  (geom:Geometry f) (derivativeGate:B6407SmallGateOrdinary.DerivativeGate f)
  (plane:f.WF - 5242874+2*(count f.k 0+count f.k 1)≤482480)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<66601)
  (hz:z∈S) (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (s:KerD45Syzygy d.D) (mid:d.D.gj 1=0) (clean:MiddleStable f z)
  (R T:E) (normal:(d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2) =
    (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree):
  FamilyPayment u₀ u₁ q S P Az (coreBudget6430 q):=by
 by_cases large:1000000<S.card
 ·have ev:=window_charge6430 window
  have agreement (t:K) (ht:t∈S):B6430StrongFourthGates.A6430≤(Az t).card:=by
   obtain ⟨u⟩:=native t ht
   rw [←u.fitSet]
   exact u.D.hAz_card
  have cap (i:I):f.k i≤3:=d.orders ▸ low.orderCap i
  have counts:=same_counts d cap
  have nn0:=counts.1
  have nn1:=counts.2.1
  have nn3:d.D.n3=(three f).card:=counts.2.2.2
  have nw:=d.weight
  have wl:=window.lower
  have ne:=B6407H16Total.exceptional_eq_native d
  have basic:=B6430ZeroMiddleDirect.zero_middle_direct_row s mid low.orderCap R T normal
  let h:=8*(d.D.W_F-5242874)+12*d.D.n0+7*d.D.n1-2097176
  have bands:=zband49 d.D.W_F d.D.n0 d.D.n1 d.D.n3
   (B6407H16Total.nativeExceptional d.D) h (BetaKernel.Table.ZeroMiddle.tax d.D) (by rw [nw];exact wl) basic rfl
  by_cases outer:16777120+(48*B6407H16Total.nativeExceptional d.D +1668*d.D.n3) ≤
    214*h+150*d.D.n1+1150*d.D.n0
  ·have band:16777120+(48*((B6407H16Total.nativeExceptional d.D):ℤ)+1668*(d.D.n3:ℤ))≤214*(8*(((d.D.W_F:ℤ) - 5242874))+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)+150*(d.D.n1:ℤ)+1150*(d.D.n0:ℤ):=bands.1 outer
   obtain ⟨Q,F,qn,qd,exc,seed,wt,van,deficit⟩:=
    B6445Outer.native_jetcap1_certificate_6430 hq f window.lower
     window.weightCap window.height
     plane derivativeGate (vcap49 ev).1 (vcap49 ev).2 geom S P Az native agreement gap hz d low s mid clean
     R T normal band den red stable large
   have ticket:SliceTicket u₀ u₁ q (S \ F) P Az (5620000000000000000*q):=
    SliceTicket.lineOrder Q 2685 16542 (421508208*q) 17793424913 279884519
     (B6445Outer.jetcap1Witness q)
     (B6445Outer.jetcap1_allowance_receipt q hq) qn qd seed wt
     (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
     (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
   refine ⟨F,1,fun _=> S \ F,fun _=> 5620000000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
   ·intro v hv
    by_cases he:v∈F
    ·exact Finset.mem_union_left _ he
    ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hv,he⟩⟩)
   ·rw [Fin.sum_univ_one]
    unfold coreBudget6430 escapeReserve denominatorReserve
    omega
  obtain ⟨room,upper,lowerN,ww,ee,vv,bigRow,smallRow⟩:=bands.2 outer
  rw [nw] at ww
  rw [← ne,nn3] at ee
  rw [nn3] at vv
  let AtSite:=fun outside:Finset (AlgebraicClosure K)=>
   ∀ x∈outside,(∀ i:I,B6407ExteriorNative.ι (BinaryIRSProfile.domain i)≠x) ∧
    ((d.D.gj 2).map B6407ExteriorNative.ι).eval x=0∧((d.D.gj 0).map B6407ExteriorNative.ι).eval x=0
  have bounds (outside:Finset (AlgebraicClosure K)) (common:AtSite outside):=
   B6445Zero.z45_global s mid low.orderCap R T normal outside common h upper lowerN room
  let residual:=fun c:ℕ=> B6407H16Total.nativeExceptional d.D+16*d.D.n3+4*c
  let lower:=fun c:ℕ=>
   15*d.D.n1+8*residual c≤9*h ∨
   (280*d.D.n1+48*B6407H16Total.nativeExceptional d.D+136*residual c≤4194352+144*h ∧
    759*d.D.n1+256*residual c+48*(BetaKernel.Table.ZeroMiddle.tax d.D)≤48*(d.D.W_F-5242874)+265*h ∧
    63*d.D.n1+64*(2*B6407H16Total.nativeExceptional d.D+16*d.D.n3+4*c)≤2097152+65*h ∧
    807*d.D.n1+144*B6407H16Total.nativeExceptional d.D+272*residual c≤48*(d.D.W_F-5242874)+281*h ∧
    150*d.D.n1+48*B6407H16Total.nativeExceptional d.D+48*residual c≤48+186*h)
  by_cases all: ∀outside,AtSite outside→lower outside.card
  ·have band (outside:Finset (AlgebraicClosure K)) (common:AtSite outside):=
    bigRow outside.card (all outside common)
   obtain ⟨Q,F,qn,qd,exc,seed,wt,van,deficit⟩:=
    B6445Big.native_jetcap1_certificate_6430 hq f window.lower
     ww window.height
     plane derivativeGate ee vv geom S P Az native agreement gap hz d low s mid clean
     R T normal band den red stable large
   have ticket:SliceTicket u₀ u₁ q (S \ F) P Az (5620000000000000000*q):=
    SliceTicket.lineOrder Q 1560 13490 (497462964*q) 14295928119 237177999
     (B6445Big.jetcap1Witness q)
     (by rcases hq with rfl | rfl<;>decide +kernel) qn qd seed wt
     (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
     (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
   refine ⟨F,1,fun _=> S \ F,fun _=> 5620000000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
   ·intro v hv
    by_cases he:v∈F
    ·exact Finset.mem_union_left _ he
    ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hv,he⟩⟩)
   ·rw [Fin.sum_univ_one]
    unfold coreBudget6430 escapeReserve denominatorReserve
    omega
  push Not at all
  obtain ⟨u,hu,fail⟩:=all
  unfold lower residual at fail
  have band (outside:Finset (AlgebraicClosure K)) (common:AtSite outside):=
   smallRow u.card outside.card fail (bounds u hu) (bounds outside common)
  obtain ⟨Q,F,qn,qd,exc,seed,wt,van,deficit⟩:=
   B6445Small.native_jetcap1_certificate_6430 hq f window.lower
    ww window.height
    plane derivativeGate ee vv geom S P Az native agreement gap hz d low s mid clean
    R T normal band den red stable large
  have ticket:SliceTicket u₀ u₁ q (S \ F) P Az (5620000000000000000*q):=
   SliceTicket.lineOrder Q 1709 14662 (593678776*q) 15525823457 198763199
    (B6445Small.jetcap1Witness q)
    (by rcases hq with rfl | rfl<;>decide +kernel) qn qd seed wt
    (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
    (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
  refine ⟨F,1,fun _=> S \ F,fun _=> 5620000000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
  ·intro v hv
   by_cases he:v∈F
   ·exact Finset.mem_union_left _ he
   ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hv,he⟩⟩)
  ·rw [Fin.sum_univ_one]
   unfold coreBudget6430 escapeReserve denominatorReserve
   omega
 ·refine ⟨S,0,Fin.elim0,Fin.elim0,fun i=> Fin.elim0 i,Finset.subset_union_left,fun i=> Fin.elim0 i,?_⟩
  simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
end
section
open B6401Params (wY N)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6407Table4Common
open B6402HardFactor B6402MixedDegree B6402PrimarySystem B6402LocalInput P64LineOrder
open B6407HybridP64 (A linePow BadOn6407)
open B6401ListAndMCA (evalZBiPoly)
open B6401PointSurplus (evalZContact_sum_kerD resY_f0_f1_ne_zero_of_irred_deg1)
open B6401FactorBound (G_val resultant_54_ne_zero card_evalZBiPoly_natDegree_lt_le
 card_evalZ_poly_eq_zero_le degZ_resultant_biPoly_le)
open B6407LabelFibre (exceptional leading leading_ne leading_seed_cap order_three_fits order_three_exceptional)
open B6407TangentInterpolation (pivot pivot_exists pivot_degree)
open scoped Classical BigOperators
set_option maxHeartbeats 260000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
open B6407Prefix B6407ExteriorNative B6407ExteriorHasse B6401KerDOrders
variable {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q} {z:K} {P:K[X]} {Az:Finset I}
private theorem odd44 (D:KerD45Data) (x:K):
  (D.f0.map (evalRingHom x)).coeff 3=(D.gj 1).derivative.eval x ∧
  (D.f0.map (evalRingHom x)).coeff 5=(D.gj 2).derivative.eval x:=by
 have b:D.f0.coeff 3=(D.Bj 1).comp (X^2):=D.f0_coeff_odd 1
 have a:D.f0.coeff 5=(D.Bj 2).comp (X^2):=D.f0_coeff_odd 2
 rw [coeff_map,coeff_map,gj_derivative,gj_derivative,b,a]
 exact ⟨rfl,rfl⟩
private theorem double_zero44 (v:K[X]) (x:K) (n:v≠0) (h:2≤ v.rootMultiplicity x):
  v.eval x=0∧v.derivative.eval x=0:=by
 refine ⟨(rootMultiplicity_pos n).mp (by omega),?_⟩
 by_cases z:v.derivative=0
 ·rw [z,eval_zero]
 have r:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero v x z
 exact (rootMultiplicity_pos z).mp (by omega)
private theorem slope44 (D:KerD45Data) (x y:K)
  (a:(D.gj 2).eval x=0) (b:(D.gj 1).eval x=0)
  (low:((shiftBi x y D.f1).coeff 0).coeff 0=0):
  D.f1.map (evalRingHom x)=0:=by
 have c:D.f1.map (evalRingHom x)=C ((D.gj 0).eval x):=by
  rw [D.f1_eq_sum,Fin.sum_univ_three]
  simp only [Fin.val_zero,Fin.val_one,Fin.val_two,Polynomial.map_add,Polynomial.map_mul,
   Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,Polynomial.coe_evalRingHom,a,b]
  simp
 have z:(residue (shiftBi x y D.f1)).coeff 0=0:=by
  rw [residue,coeff_map,Polynomial.coe_evalRingHom,←coeff_zero_eq_eval_zero,low]
 rw [shifted_fibre,c,taylor_C,coeff_C_zero] at z
 rw [c,z,Polynomial.C_0]
/-- Exceptional simple orders with a vanishing degree-five coefficient. -/
noncomputable def shallowOnes {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i=> f.k i=1∧exceptional f i ∧
  (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 5=0
theorem mem_shallowOnes {i:I}:
  i∈shallowOnes f↔f.k i= 1∧exceptional f i ∧
  (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 5=0:=by
 simp only [shallowOnes,Finset.mem_filter,Finset.mem_univ,true_and]
theorem hit_shallowOnes45 (d:NativeAt f z P Az) (i:I) (two:d.D.k i=1)
  (bn:d.D.gj 1≠0)
  (a:2≤(d.D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i))
  (b:1≤(d.D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i)):i∈shallowOnes f:=by
 let x:=BinaryIRSProfile.domain i
 obtain ⟨v₂,w₂⟩:=double_zero44 _ _ d.D.g2_ne_zero a
 have v₁:=(rootMultiplicity_pos bn).mp b
 have l:=(d.D.local_biMult_f0_f1 i).2 0 0 (by rw [two];decide)
 exact mem_shallowOnes.mpr ⟨by rw [←d.orders,two],
  (d.slopeFibre i).mp (slope44 d.D x (d.D.y i) v₂ v₁ l),
  (d.oddStable i 5 (Or.inr rfl)).mp ((odd44 d.D x).2.trans w₂)⟩
/-- A cubic cancellation suffices to leave a linear tail at a double site. -/
noncomputable def thinTwos46 {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i=> f.k i=2∧exceptional f i ∧
  ((evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 3=0 ∨
   (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 5=0)
theorem mem_thinTwos46 {i:I}:
  i∈thinTwos46 f↔f.k i=2∧exceptional f i ∧
  ((evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 3=0 ∨
   (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 5=0):=by
 simp only [thinTwos46,Finset.mem_filter,Finset.mem_univ,true_and]
theorem hit_thinTwos46 (d:NativeAt f z P Az) (i:I) (two:d.D.k i=2)
  (bn:d.D.gj 1≠0)
  (a:1≤(d.D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i))
  (b:2≤(d.D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i)):i∈thinTwos46 f:=by
 let x:=BinaryIRSProfile.domain i
 have v₂:=(rootMultiplicity_pos d.D.g2_ne_zero).mp a
 obtain ⟨v₁,w₁⟩:=double_zero44 _ _ bn b
 have l:=(d.D.local_biMult_f0_f1 i).2 0 0 (by rw [two];decide)
 exact mem_thinTwos46.mpr ⟨by rw [←d.orders,two],
  (d.slopeFibre i).mp (slope44 d.D x (d.D.y i) v₂ v₁ l),
  Or.inl ((d.oddStable i 3 (Or.inl rfl)).mp ((odd44 d.D x).1.trans w₁))⟩
theorem hit_even54 (d:NativeAt f z P Az) (i:I) (two:f.k i=2) (ex:exceptional f i)
 (a:2≤(d.D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i)):i∈thinTwos46 f:=by
 obtain ⟨_,w₂⟩:=double_zero44 _ _ d.D.g2_ne_zero a
 exact mem_thinTwos46.mpr ⟨two,ex,
  Or.inr ((d.oddStable i 5 (Or.inr rfl)).mp ((odd44 d.D _).2.trans w₂))⟩
noncomputable def eligible46 {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 thinTwos46 f ∪ shallowOnes f
noncomputable def tightOnes54 {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 (shallowOnes f).filter fun i=> (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 4=0 ∧
    (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 3=0
theorem hit54 (d:NativeAt f z P Az) (i:I) (two:d.D.k i=1)
  (bn:d.D.gj 1≠0)
  (a:2≤(d.D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i))
  (b:2≤(d.D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i))
  (c:(d.D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 4=0):i∈tightOnes54 f:=by
 let x:=BinaryIRSProfile.domain i
 obtain ⟨_,w₁⟩:=double_zero44 _ _ bn b
 exact Finset.mem_filter.mpr ⟨hit_shallowOnes45 d i two bn a (by omega),(d.oddStable4 i).mp c,
   (d.oddStable i 3 (Or.inl rfl)).mp ((odd44 d.D x).1.trans w₁)⟩
theorem choose46 (f:Model u₀ u₁ q):
  ∃ S ⊆ eligible46 f,S.card=min 45000 (eligible46 f).card ∧
   min 45000 (tightOnes54 f).card≤(S ∩ tightOnes54 f).card:=by
 have h:tightOnes54 f⊆eligible46 f:=by
  intro i hi
  exact Finset.mem_union_right _ (Finset.mem_filter.mp hi).1
 obtain ⟨T,sub,eq⟩:=Finset.le_card_iff_exists_subset_card.mp (min_le_right 45000 (tightOnes54 f).card)
 obtain ⟨S,ss,su,size⟩:=Finset.exists_subsuperset_card_eq (sub.trans h)
   (show T.card≤min 45000 (eligible46 f).card by rw [eq];exact min_le_min le_rfl (Finset.card_le_card h))
   (min_le_right _ _)
 exact ⟨S,su,size,eq.ge.trans (Finset.card_le_card (Finset.subset_inter ss sub))⟩
noncomputable def selected46 {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 (choose46 f).choose
theorem selected46_sub:selected46 f ⊆ eligible46 f:=(choose46 f).choose_spec.1
theorem selected46_card:(selected46 f).card=min 45000 (eligible46 f).card:=
 (choose46 f).choose_spec.2.1
noncomputable def tightMarked54 {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 selected46 f ∩ tightOnes54 f
theorem tightMarked54_bound:min 45000 (tightOnes54 f).card≤(tightMarked54 f).card:=
 (choose46 f).choose_spec.2.2
noncomputable def markedOnes46 {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 selected46 f ∩ shallowOnes f
noncomputable def markedTwos46 {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 selected46 f ∩ thinTwos46 f
noncomputable def wideMarked54 {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 markedOnes46 f \ tightMarked54 f
theorem tightSub54:tightMarked54 f ⊆ markedOnes46 f:=by
 intro i hi
 obtain ⟨x,y⟩:=Finset.mem_inter.mp hi
 exact Finset.mem_inter.mpr ⟨x,(Finset.mem_filter.mp y).1⟩
theorem wideCard54:(markedOnes46 f).card=(wideMarked54 f).card+(tightMarked54 f).card:=
 (Finset.card_sdiff_add_card_eq_card tightSub54).symm
theorem credit_union46:
  selected46 f=markedTwos46 f ∪ markedOnes46 f:=by
 rw [markedTwos46,markedOnes46,←Finset.inter_union_distrib_left]
 exact (Finset.inter_eq_left.mpr selected46_sub).symm
theorem credit_card46:
  (selected46 f).card=(markedTwos46 f).card+(markedOnes46 f).card:=by
 rw [credit_union46]
 apply Finset.card_union_of_disjoint
 refine Finset.disjoint_left.mpr ?_
 intro i hi hj
 have two:=(mem_thinTwos46.mp (Finset.mem_inter.mp hi).2).1
 have one:=(mem_shallowOnes.mp (Finset.mem_inter.mp hj).2).1
 omega
end
end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear
open Polynomial B6401ContactKerD B6401QuotInterp B6402HardFactor
open B6402MixedDegree B6402PrimarySystem B6402FibreSlice
open B6402ExceptionalSystem B6402ExceptionalSupport P64Found P64LineOrder
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6407HybridP64 (linePow)
open scoped Classical BigOperators
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
open B6407NativeLabelAssembly
theorem shallow_fibre45 {u₀ u₁:I→ K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F≤ H) (i:I) (hsh:i∈shallowOnes f):
  ∃ L:Fibre K,L≠0∧Bounds L 0 (3) H ∧
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=
    (X:Fibre K)^(2*f.k i-1)*L:=by
 obtain ⟨one,bad,top⟩:=mem_shallowOnes.mp hsh
 let x:=BinaryIRSProfile.domain i
 let y:=linePow u₀ u₁ q i
 let g:=ordinateHom x y (f.F.coeff 0)
 let p:=(localized x y f.fc).coeff 0
 have h0:ordinateHom x y (f.F.coeff 1)=0:=by
  change taylor y (evalXAt (f.F.coeff 1) x)=0
  rw [show evalXAt (f.F.coeff 1) x=0 from bad,map_zero]
 have ep:p=g.map C:=by
  unfold p g
  rw [localized_slice,←f.eq,linear_slice x y f.F f.slope.le,h0,Polynomial.map_zero,zero_mul,add_zero]
 obtain ⟨L,deg,lc,form⟩:=B6407LabelFibre.tail_data f i bad
 have hn:L≠0:=leadingCoeff_ne_zero.mp (lc ▸ B6407LabelFibre.leading_ne f i bad)
 have max_deg:L.natDegree≤3:=by
  have d:=natDegree_mul (pow_ne_zero (2*f.k i-1) Polynomial.X_ne_zero) hn
  rw [←form,natDegree_X_pow] at d
  change (taylor y (evalXAt (f.F.coeff 0) x)).natDegree=_ at d
  rw [natDegree_taylor] at d
  have q5:(evalXAt (f.F.coeff 0) x).natDegree≤5:=
   natDegree_map_le.trans (f.degree 0)
  have q4:(evalXAt (f.F.coeff 0) x).natDegree≠5:=by
   intro eq
   have lead:(evalXAt (f.F.coeff 0) x).coeff _=(evalXAt (f.F.coeff 0) x).leadingCoeff:=Polynomial.coeff_natDegree
   rw [eq] at lead
   have zx:=leadingCoeff_eq_zero.mp (lead.symm.trans top)
   rw [zx,natDegree_zero] at eq
   omega
  omega
 have hs (b:ℕ):(L.coeff b).natDegree≤ H:=
  B6407LabelFibre.tail_seed_cap f i height bad L form b
 refine ⟨L.map C,(Polynomial.map_ne_zero_iff C_injective).mpr hn,?_,?_⟩
 ·have support (a b j:ℕ) (nz:c3 (L.map C:Fibre K) a b j≠0):
    a=0∧b≤3∧j≤ H:=by
   have az:a=0:=by
    by_contra n
    apply nz
    simp [c3,coeff_map,coeff_C,n]
   have e:(L.coeff b).coeff j≠0:=by
    simpa only [c3,coeff_map,coeff_C_zero,az] using nz
   have Cn:L.coeff b≠0:=fun z=> e (by rw [z,coeff_zero])
   exact ⟨az,(le_natDegree_of_ne_zero Cn).trans max_deg,(le_natDegree_of_ne_zero e).trans (hs b)⟩
  refine ⟨?_,?_,?_⟩
  ·intro a b j nz
   simp [(support a b j nz).1]
  ·intro a b j nz
   simpa using (support a b j nz).2.1
  ·intro a b j nz
   simpa using (support a b j nz).2.2
 ·change p=_
  rw [ep,show g=X^(2*f.k i-1)*L from form,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]
theorem tight_fibre54 {u₀ u₁:I→ K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F≤ H) (i:I) (hsh:i∈tightOnes54 f):
  ∃ L:Fibre K,L≠0∧Bounds L 0 (1) H ∧
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=
    (X:Fibre K)^(2*f.k i-1)*L:=by
 obtain ⟨sh,top4,top3⟩:=Finset.mem_filter.mp hsh
 obtain ⟨one,bad,top⟩:=mem_shallowOnes.mp sh
 let x:=BinaryIRSProfile.domain i
 let y:=linePow u₀ u₁ q i
 let g:=ordinateHom x y (f.F.coeff 0)
 let p:=(localized x y f.fc).coeff 0
 have h0:ordinateHom x y (f.F.coeff 1)=0:=by
  change taylor y (evalXAt (f.F.coeff 1) x)=0
  rw [show evalXAt (f.F.coeff 1) x=0 from bad,map_zero]
 have ep:p=g.map C:=by
  unfold p g
  rw [localized_slice,←f.eq,linear_slice x y f.F f.slope.le,h0,Polynomial.map_zero,zero_mul,add_zero]
 obtain ⟨L,deg,lc,form⟩:=B6407LabelFibre.tail_data f i bad
 have hn:L≠0:=leadingCoeff_ne_zero.mp (lc ▸ B6407LabelFibre.leading_ne f i bad)
 have max_deg:L.natDegree≤1:=by
  have d:=natDegree_mul (pow_ne_zero (2*f.k i-1) Polynomial.X_ne_zero) hn
  rw [←form,natDegree_X_pow] at d
  change (taylor y (evalXAt (f.F.coeff 0) x)).natDegree=_ at d
  rw [natDegree_taylor] at d
  have q5:(evalXAt (f.F.coeff 0) x).natDegree≤5:=
   natDegree_map_le.trans (f.degree 0)
  have q4:(evalXAt (f.F.coeff 0) x).natDegree≠5:=by
   intro eq
   have lead:(evalXAt (f.F.coeff 0) x).coeff _=(evalXAt (f.F.coeff 0) x).leadingCoeff:=Polynomial.coeff_natDegree
   rw [eq] at lead
   have zx:=leadingCoeff_eq_zero.mp (lead.symm.trans top)
   rw [zx,natDegree_zero] at eq
   omega
  have no (r:ℕ) (hr:0<r) (z:(evalXAt (f.F.coeff 0) x).coeff r=0):
    (evalXAt (f.F.coeff 0) x).natDegree≠r:=by
   intro eq
   rw [←eq,coeff_natDegree] at z
   rw [leadingCoeff_eq_zero.mp z,natDegree_zero] at eq
   omega
  have h4:=no 4 (by decide) top4
  have h3:=no 3 (by decide) top3
  rw [one] at d
  omega
 have hs (b:ℕ):(L.coeff b).natDegree≤ H:=
  B6407LabelFibre.tail_seed_cap f i height bad L form b
 refine ⟨L.map C,(Polynomial.map_ne_zero_iff C_injective).mpr hn,?_,?_⟩
 ·have support (a b j:ℕ) (nz:c3 (L.map C:Fibre K) a b j≠0):
    a=0∧b≤1∧j≤ H:=by
   have az:a=0:=by
    by_contra n
    apply nz
    simp [c3,coeff_map,coeff_C,n]
   have e:(L.coeff b).coeff j≠0:=by
    simpa only [c3,coeff_map,coeff_C_zero,az] using nz
   have Cn:L.coeff b≠0:=fun z=> e (by rw [z,coeff_zero])
   exact ⟨az,(le_natDegree_of_ne_zero Cn).trans max_deg,(le_natDegree_of_ne_zero e).trans (hs b)⟩
  refine ⟨?_,?_,?_⟩
  ·intro a b j nz
   simp [(support a b j nz).1]
  ·intro a b j nz
   simpa using (support a b j nz).2.1
  ·intro a b j nz
   simpa using (support a b j nz).2.2
 ·change p=_
  rw [ep,show g=X^(2*f.k i-1)*L from form,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]
private theorem taylor_coeff_sum {R:Type*} [CommRing R] (p:R[X]) (x:R) (n k:ℕ)
  (d:p.natDegree< n):
  (taylor x p).coeff k=∑ j∈Finset.range n,p.coeff j*(x^(j-k)*(j.choose k:R)):=by
 nth_rw 1 [p.as_sum_range' n d]
 simp only [map_sum,Polynomial.finsetSum_coeff,taylor_monomial,coeff_C_mul,coeff_X_add_C_pow]
private theorem cubic46 (p:K[X][X]) (x:K[X]) (de:p.natDegree≤5):
  (taylor x p).coeff 3=p.coeff 3:=by
 rw [taylor_coeff_sum _ _ 6 _ (de.trans_lt (by decide))]
 have four:(4:K[X])=0:=by
  rw [show (4:K[X])=2*2 by ring,CharTwo.two_eq_zero,zero_mul]
 have ten:(10:K[X])=0:=by
  rw [show (10:K[X])=2*5 by ring,CharTwo.two_eq_zero,zero_mul]
 simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,
  show Nat.choose 0 3=0 by decide,show Nat.choose 1 3=0 by decide,
  show Nat.choose 2 3=0 by decide,show Nat.choose 3 3=1 by decide,
  show Nat.choose 4 3=4 by decide,show Nat.choose 5 3=10 by decide,
  Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,four,ten,mul_zero,
  Nat.sub_self,pow_zero,mul_one,zero_add,add_zero]
theorem even_fibre54 {u₀ u₁:I→ K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F≤ H) (i:I) (one:f.k i=2) (bad:B6407LabelFibre.exceptional f i)
  (top:(evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 5=0):
  ∃ L:Fibre K,L≠0∧Bounds L 0 (1) H ∧
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=
    (X:Fibre K)^(2*f.k i-1)*L:=by
 let x:=BinaryIRSProfile.domain i
 let y:=linePow u₀ u₁ q i
 let g:=ordinateHom x y (f.F.coeff 0)
 let p:=(localized x y f.fc).coeff 0
 have h0:ordinateHom x y (f.F.coeff 1)=0:=by
  change taylor y (evalXAt (f.F.coeff 1) x)=0
  rw [show evalXAt (f.F.coeff 1) x=0 from bad,map_zero]
 have ep:p=g.map C:=by
  unfold p g
  rw [localized_slice,←f.eq,linear_slice x y f.F f.slope.le,h0,Polynomial.map_zero,zero_mul,add_zero]
 obtain ⟨L,deg,lc,form⟩:=B6407LabelFibre.tail_data f i bad
 have hn:L≠0:=leadingCoeff_ne_zero.mp (lc ▸ B6407LabelFibre.leading_ne f i bad)
 have max_deg:L.natDegree≤1:=by
  have d:=natDegree_mul (pow_ne_zero (2*f.k i-1) Polynomial.X_ne_zero) hn
  rw [←form,natDegree_X_pow] at d
  change (taylor y (evalXAt (f.F.coeff 0) x)).natDegree=_ at d
  rw [natDegree_taylor] at d
  have q5:(evalXAt (f.F.coeff 0) x).natDegree≤5:=
   natDegree_map_le.trans (f.degree 0)
  have q4:(evalXAt (f.F.coeff 0) x).natDegree≠5:=by
   intro eq
   have lead:(evalXAt (f.F.coeff 0) x).coeff _=(evalXAt (f.F.coeff 0) x).leadingCoeff:=Polynomial.coeff_natDegree
   rw [eq] at lead
   have zx:=leadingCoeff_eq_zero.mp (lead.symm.trans top)
   rw [zx,natDegree_zero] at eq
   omega
  rw [one] at d
  omega
 have hs (b:ℕ):(L.coeff b).natDegree≤ H:=
  B6407LabelFibre.tail_seed_cap f i height bad L form b
 refine ⟨L.map C,(Polynomial.map_ne_zero_iff C_injective).mpr hn,?_,?_⟩
 ·have support (a b j:ℕ) (nz:c3 (L.map C:Fibre K) a b j≠0):
    a=0∧b≤1∧j≤ H:=by
   have az:a=0:=by
    by_contra n
    apply nz
    simp [c3,coeff_map,coeff_C,n]
   have e:(L.coeff b).coeff j≠0:=by
    simpa only [c3,coeff_map,coeff_C_zero,az] using nz
   have Cn:L.coeff b≠0:=fun z=> e (by rw [z,coeff_zero])
   exact ⟨az,(le_natDegree_of_ne_zero Cn).trans max_deg,(le_natDegree_of_ne_zero e).trans (hs b)⟩
  refine ⟨?_,?_,?_⟩
  ·intro a b j nz
   simp [(support a b j nz).1]
  ·intro a b j nz
   simpa using (support a b j nz).2.1
  ·intro a b j nz
   simpa using (support a b j nz).2.2
 ·change p=_
  rw [ep,show g=X^(2*f.k i-1)*L from form,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]
theorem thin_fibre46 {u₀ u₁:I→ K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F≤ H) (i:I) (hi:i∈thinTwos46 f):
  ∃ r:ℕ,r≤5∧∃ L:Fibre K,L≠0∧Bounds L 0 1 H ∧
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=
    (X:Fibre K)^r*L:=by
 obtain ⟨two,bad,alt⟩:=mem_thinTwos46.mp hi
 rcases alt.symm with top|hc
 ·obtain ⟨L,n,b,h⟩:=even_fibre54 f height i two bad top
  rw [two] at h
  exact ⟨3,by decide,L,n,b,h⟩
 refine ⟨4,by decide,?_⟩
 let x:=BinaryIRSProfile.domain i
 let y:=linePow u₀ u₁ q i
 let g:=ordinateHom x y (f.F.coeff 0)
 let p:=(localized x y f.fc).coeff 0
 have h0:ordinateHom x y (f.F.coeff 1)=0:=by
  change taylor y (evalXAt (f.F.coeff 1) x)=0
  rw [show evalXAt (f.F.coeff 1) x=0 from bad,map_zero]
 have ep:p=g.map C:=by
  unfold p g
  rw [localized_slice,←f.eq,linear_slice x y f.F f.slope.le,h0,Polynomial.map_zero,zero_mul,add_zero]
 obtain ⟨L₀,deg₀,lc,form₀⟩:=B6407LabelFibre.tail_data f i bad
 rw [two] at deg₀ form₀
 change g=X^3*L₀ at form₀
 have h0c:L₀.coeff 0=0:=by
  have h:g.coeff 3=0:=(cubic46 _ y (natDegree_map_le.trans (f.degree 0))).trans hc
  rw [form₀,show (3:ℕ)=0+3 by decide] at h
  simpa only [coeff_X_pow_mul] using h
 let L:=L₀.divX
 have hdiv:L₀=X*L:=by
  simpa only [L,h0c,Polynomial.C_0,add_zero] using (Polynomial.X_mul_divX_add L₀).symm
 have deg:L.natDegree≤1:=by
  rw [show L=L₀.divX from rfl,natDegree_divX_eq_natDegree_tsub_one]
  omega
 have form:g=X^4*L:=by
  rw [form₀,hdiv,←mul_assoc,←pow_succ]
 have hn₀:L₀≠0:=leadingCoeff_ne_zero.mp (lc ▸ B6407LabelFibre.leading_ne f i bad)
 have hn:L≠0:=fun h=> hn₀ (by rw [hdiv,h,mul_zero])
 have hs (b:ℕ):(L.coeff b).natDegree≤ H:=
  by
   rw [show L=L₀.divX from rfl,coeff_divX]
   apply B6407LabelFibre.tail_seed_cap f i height bad L₀
   rw [two]
   exact form₀
 refine ⟨L.map C,(Polynomial.map_ne_zero_iff C_injective).mpr hn,?_,?_⟩
 ·have support (a b j:ℕ) (nz:c3 (L.map C:Fibre K) a b j≠0):
    a=0∧b≤1∧j≤ H:=by
   have az:a=0:=by
    by_contra n
    apply nz
    simp [c3,coeff_map,coeff_C,n]
   have e:(L.coeff b).coeff j≠0:=by
    simpa only [c3,coeff_map,coeff_C_zero,az] using nz
   have Cn:L.coeff b≠0:=fun z=> e (by rw [z,coeff_zero])
   exact ⟨az,(le_natDegree_of_ne_zero Cn).trans deg,(le_natDegree_of_ne_zero e).trans (hs b)⟩
  refine ⟨?_,?_,?_⟩
  ·intro a b j nz
   simp [(support a b j nz).1]
  ·intro a b j nz
   simpa using (support a b j nz).2.1
  ·intro a b j nz
   simpa using (support a b j nz).2.2
 ·change p=_
  rw [ep,form,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]
