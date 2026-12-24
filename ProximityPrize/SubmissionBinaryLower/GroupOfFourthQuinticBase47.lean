import ProximityPrize.SubmissionBinaryLower.PackOfFourthWeightedSlack47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401KerDOrders B6401ContactKerD B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:KerD45Data}
open B6401KerD2 (wdegBi natDegree_resultant_le_wdegBi)
theorem native_top51 (D:KerD45Data)
  (tail:WeightedCap 1048575 (D.W_F-1048576) D.f0.divX)
  (slope:WeightedCap 1048575 (D.W_F-1048575) D.f1):
  (D.f0.coeff 0).natDegree<D.W_F:=by
 have hp:D.P.natDegree≤1048575:=D.hPdeg
 have low:5242875≤ D.W_F+1:=D.hWF_lo
 have a:=eval_degree_le_of_cap _ _ _ _ hp tail
 have b:=eval_degree_le_of_cap _ _ _ _ hp slope
 have c:=natDegree_derivative_le D.P
 have e:D.f0.coeff 0=(D.f0.divX.eval D.P)*D.P+D.P.derivative*(D.f1.eval D.P):=by
  have top:=Projective47.at_real47 D
  have q:=congrArg (fun p:K[X][X]=>p.eval D.P) (divX_mul_X_add D.f0)
  simp only[eval_add,eval_mul,eval_C,eval_X] at q
  rw[←q] at top
  linear_combination CharTwo.add_self_eq_zero (D.f0.coeff 0)-top
 rw[e]
 apply lt_of_le_of_lt (natDegree_add_le _ _)
 have f:=natDegree_mul_le (p:=D.f0.divX.eval D.P) (q:=D.P)
 have h:=natDegree_mul_le (p:=D.P.derivative) (q:=D.f1.eval D.P)
 omega
theorem weighted_slack51 (ct:ChartNative47 D) (u:K[X]) (un:u≠0) (ix v:ℕ)
  (wf:v+wdegBi (1048575+ix+u.natDegree) (F47 D u)≤ D.W_F+5*(ix+u.natDegree))
  (wh:v+wdegBi (1048575+ix+u.natDegree) (H47 D u)≤ H D+4*(ix+u.natDegree)):
  v≤4*ix:=by
 unfold F47 at wf
 unfold H47 at wh
 by_contra! hi
 have low:5242875≤ D.W_F+1:=D.hWF_lo
 have cap:WeightedCap 1048575 (D.W_F-1048575) D.f1:=by
  intro j jn
  have n:(D.f1.map (mapRingHom ι)).coeff j≠0:=by
   rw[coeff_map]
   exact map_ne_zero jn
  have lw:=large_lower47 u D.f1_natDegree_eq.le un ix 1048575 j n
  rw[coeff_map,show mapRingHom ι (D.f1.coeff j)=(D.f1.coeff j).map ι from rfl,natDegree_map] at lw
  unfold N47.H at wh
  omega
 have tail:WeightedCap 1048575 (D.W_F-1048576) D.f0.divX:=by
  intro j jn
  rw[coeff_divX] at jn ⊢
  have n:(D.f0.map (mapRingHom ι)).coeff (j+1)≠0:=by
   rw[coeff_map]
   exact map_ne_zero jn
  have lw:=large_lower47 u D.f0_natDegree_le un ix 1048575 _ n
  rw[coeff_map,show mapRingHom ι (D.f0.coeff (j+1))=(D.f0.coeff (j+1)).map ι from rfl,natDegree_map,
   add_mul,add_mul,one_mul,one_mul] at lw
  omega
 rcases ct.inf with t|t
 ·obtain ⟨j,jn,eq⟩:=primitive_weight47 _ _ ct.fw t
  have lw:=large_lower47 u D.f0_natDegree_le un ix 1048575 j jn
  unfold f at eq
  by_cases h:j=0
  ·subst j
   have:=native_top51 D tail cap
   rw[coeff_map,show mapRingHom ι (D.f0.coeff 0)=(D.f0.coeff 0).map ι from rfl,natDegree_map] at eq
   omega
  have b:ix≤ j*ix:=by simpa using Nat.mul_le_mul_right ix (show 1≤ j by omega)
  omega
 ·obtain ⟨j,jn,eq⟩:=primitive_weight47 _ _ ct.hw t
  have lw:=large_lower47 u D.f1_natDegree_eq.le un ix 1048575 j jn
  unfold h at eq
  omega
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
section
open Polynomial B6401KerDOrders B6401ContactKerD B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:KerD45Data}
open B6401KerD2 (wdegBi natDegree_resultant_le_wdegBi)
section
theorem weighted_chart47 (w W H D:ℕ) (f h:BiPoly L)
  (wpos:0< w) (balanceW:W=H+(w-1)) (balance:W*4+H*5=D+w*(5*4))
  (fc:f.natDegree≤5) (hc:h.natDegree=4)
  (fw:WeightedCap w W f) (hw:WeightedCap w H h)
  (rn:resultant f h 5 4≠0) :
  ∃ (d:Deck L) (v:ℕ),v+wdegBi w f≤ W∧v+wdegBi w h≤ H ∧
   d.cost+9*10000^2*v≤10000^2*(D-(resultant f h 5 4).natDegree) ∧
   ∀P:L[X],P.natDegree≤ w → h.eval P≠0 → f.eval P=h.eval P*P.derivative →
    10000*(H-(h.eval P).natDegree)≤ d.reward (reflect w P)+10000*v ∧
    d.count (reflect w P)≤ H-(h.eval P).natDegree:=by
 let v:=min (W-wdegBi w f) (H-wdegBi w h)
 have wf:=(tight_weight47 f w W).mp fw
 have wh:=(tight_weight47 h w H).mp hw
 have vf:v+wdegBi w f≤ W:=by unfold v;omega
 have vh:v+wdegBi w h≤ H:=by unfold v;omega
 have nf:WeightedCap w (W-v) f:=(tight_weight47 f _ _).mpr (by omega)
 have nh:WeightedCap w (H-v) h:=(tight_weight47 h _ _).mpr (by omega)
 have pr:residue (infinityChart w (W-v) f)≠0∨residue (infinityChart w (H-v) h)≠0:=by
  rcases le_total (W-wdegBi w f) (H-wdegBi w h) with t|t
  ·have n:f≠0:=by intro e;apply rn;rw[e,resultant_zero_left];simp
   exact Or.inl (infinity_cap_primitive _ _ _ (attained47 n _ _ (by unfold v;omega)))
  ·have n:h≠0:=by intro e;apply rn;rw[e,resultant_zero_right];simp
   exact Or.inr (infinity_cap_primitive _ _ _ (attained47 n _ _ (by unfold v;omega)))
 have top:=nh h.natDegree (by
  rw[coeff_natDegree,ne_eq,leadingCoeff_eq_zero]
  intro e
  simp[e] at hc)
 rw[hc] at top
 have bal:(W-v)*4+(H-v)*5=D-9*v+w*(5*4):=by omega
 have rd:=(natDegree_resultant_le_wdegBi w (W-v) (H-v) 5 4 f h
  ((tight_weight47 f _ _).mp nf) ((tight_weight47 h _ _).mp nh) fc hc.le)
 obtain ⟨d,c,r⟩:=infinity_deck47 H w (W-v) (H-v) (D-9*v) f h wpos (by omega)
  bal fc hc.le nf nh rn (by omega) pr
 refine ⟨d,v,vf,vh,by omega,?_⟩
 intro P pd hn eq
 have lim:=eval_degree_le_of_cap _ _ h P pd nh
 obtain ⟨x,y⟩:=r P pd hn eq (by omega)
 constructor<;>omega
end
section
theorem weighted_scale47 (u:K[X]) (D:KerD45Data) :
  resultant (F47 D u) (H47 D u) 5 4=(u.map ι)^20*resultant47 D:=by
 have m:=S47.scaled D u 0
 rw[taylor_zero,taylor_zero] at m
 unfold F47 H47 large47
 rw[resultant_map_map,m]
 unfold resultant47 f h
 rw[resultant_map_map,map_mul,map_pow]
 rfl
theorem weighted_upper47 (u:K[X]) (D:KerD45Data) :
  (F47 D u).natDegree≤5∧(H47 D u).natDegree=4:=by
 constructor
 ·apply natDegree_map_le.trans
  unfold S47.sc
  apply (natDegree_C_mul_le _ _).trans
  rw[natDegree_scaleRoots]
  exact D.f0_natDegree_le
 ·unfold H47 large47
  rw[S47.hsc,natDegree_map_eq_of_injective (map_injective ι ι.injective),
   natDegree_scaleRoots,D.f1_natDegree_eq]
theorem weighted_inf47 (ct:ChartNative47 D) (u:K[X]) (un:u≠0) (ix:ℕ) (small:ix≤9000)
  (_ha:(D.gj 2).natDegree+4*ix+5242874≤ D.W_F)
  (_hb:(D.gj 1).natDegree+2*ix+2+5242874≤2097152+D.W_F) :
  ∃ (d:Deck L) (v:ℕ),v≤4*ix ∧
  d.cost+9*10000^2*v≤10000^2*(R D+20*ix-(resultant47 D).natDegree) ∧
  ∀P:L[X],P.natDegree≤1048575+ix+u.natDegree→(H47 D u).eval P≠0→
  (F47 D u).eval P=(H47 D u).eval P*P.derivative→
  let m:=H D+4*(ix+u.natDegree)-((H47 D u).eval P).natDegree
  10000*m≤ d.reward (reflect (1048575+ix+u.natDegree) P)+10000*v ∧
  d.count (reflect (1048575+ix+u.natDegree) P)≤ m:=by
 have low:5242875≤ D.W_F+1:=D.hWF_lo
 obtain ⟨fc,hc⟩:=weighted_upper47 u D
 have up:(u.map ι)^20≠0:=pow_ne_zero _ (map_ne_zero un)
 have rn:resultant (F47 D u) (H47 D u) 5 4≠0:=by
  rw[weighted_scale47]
  exact mul_ne_zero up ct.rn
 obtain ⟨d,v,vf,vh,b,earn⟩:=weighted_chart47 (1048575+ix+u.natDegree)
  (D.W_F+5*(ix+u.natDegree)) (H D+4*(ix+u.natDegree))
  (R D+20*(ix+u.natDegree)) _ _ (by omega) (by unfold N47.H;omega)
  (by unfold N47.R N47.H;omega) fc hc
  (large_weight47 u D.f0_natDegree_le ix ct.fw)
  (large_weight47 u D.f1_natDegree_eq.le ix ct.hw) rn
 refine ⟨d,v,weighted_slack51 ct u un ix v vf vh,?_,earn⟩
 rw[weighted_scale47,natDegree_mul up (show resultant47 D≠0 from ct.rn),
  natDegree_pow,natDegree_map] at b
 omega
end
end
end
section
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
open B6430Wall1R B6407NativePlace B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
attribute [local irreducible] Ndom
open B6407NativePlace.Fourth47.Projective47 (zcop zmap zapply)
variable {U:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix loss:ℕ}
namespace Graph47
noncomputable section
variable (a:Graph47 D U P S r t u g ix loss)
section
def stones (U:Finset K) (D:KerD45Data) (P S:K→ K[X]) (r t u g:K[X]):Finset K[X] :=
 insert r (insert t (insert u (insert g (insert D.ResY (U.image (hval D P S t))))))
def site (pool0:Finset K[X]):Finset L :=
 (Finset.univ.image x) ∪ pool0.biUnion (fun p=>(p.map ι).roots.toFinset)
def away (M:Finset L):=M \ (Finset.univ.image x)
def places (M:Finset L):Finset (Option L):=insert none (M.image some)
theorem split_fin (M:Finset L) (sub:Finset.univ.image x⊆M) (f:L→ℕ) :
  (∑v∈M,f v)=(∑i,f (x i))+(∑v∈away M,f v):=by
 rw[←Finset.sum_image x_inj.injOn,away,add_comm,Finset.sum_sdiff sub]
theorem split_inf (M:Finset L) (f:Option L→ℕ) :
  (∑v∈places M,f v)=f none+(∑v∈M,f (some v)):=by
 rw[places,Finset.sum_insert (by simp),Finset.sum_image (show Function.Injective (some:L→ Option L) from
  fun _ _ h=>Option.some.inj h).injOn]
theorem sum_roots (B:Finset L) (p:L[X]) (inc:p.roots.toFinset⊆B) :
  (∑z∈B,rootMultiplicity z p)=p.natDegree:=by
 simp_rw[←count_roots]
 rw[←Finset.sum_subset inc]
 ·rw[Multiset.toFinset_sum_count_eq,(IsAlgClosed.splits p).natDegree_eq_card_roots]
 ·intro z _ hz
  exact Multiset.count_eq_zero.mpr (fun hm=>hz (Multiset.mem_toFinset.mpr hm))
theorem upto (B:Finset L) (p:L[X]) :
  (∑z∈B,rootMultiplicity z p)≤ p.natDegree:=by
 let V:=B∪p.roots.toFinset
 rw[←sum_roots V p Finset.subset_union_right]
 exact Finset.sum_le_sum_of_subset Finset.subset_union_left
theorem upto_ord (B:Finset L) (p:K[X]) :
  (∑z∈B,ord z p)≤ p.natDegree:=(upto B _).trans_eq (natDegree_map ι)
theorem whole (pool0:Finset K[X]) {p:K[X]} (hp:p∈pool0) :
  (∑z∈site pool0,ord z p)=p.natDegree:=by
 have inc:(p.map ι).roots.toFinset⊆site pool0 :=
  fun z hz=>Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨p,hp,hz⟩))
 exact (sum_roots _ _ inc).trans (natDegree_map _)
structure Ground (M:Finset L) (U:Finset K) (D:KerD45Data) (P S:K→ K[X]) (r t u g:K[X]):Prop where
 grid:Finset.univ.image x⊆M
 cash:(D.ResY.map ι).roots.toFinset⊆M
 dr:(∑v∈M,ord v r)=r.natDegree
 spend:(∑v∈M,fee r t u g v)=20*r.natDegree+9*u.natDegree+19*t.natDegree+6*g.natDegree
 debit:(∑v∈M,take r t u g v)=4*r.natDegree+u.natDegree+4*t.natDegree+g.natDegree
 hdeg:∀j∈U,(∑v∈M,ord v (hval D P S t j))=(hval D P S t j).natDegree
theorem ground:∃M:Finset L,Ground M U D P S r t u g:=by
 let V:=stones U D P S r t u g
 have a0:=whole V (show r∈V by simp[V,stones])
 have b0:=whole V (show t∈V by simp[V,stones])
 have c0:=whole V (show u∈V by simp[V,stones])
 have d0:=whole V (show g∈V by simp[V,stones])
 refine ⟨site V,Finset.subset_union_left,?_,a0,?_,?_,?_⟩
 ·intro j hj
  exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨D.ResY,by simp[V,stones],hj⟩))
 ·simp only[fee,Finset.sum_add_distrib,←Finset.mul_sum,a0,b0,c0,d0]
 ·simp only[take,Finset.sum_add_distrib,←Finset.mul_sum,a0,b0,c0,d0]
 intro j hj
 apply whole
 exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
  (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hj)))))
theorem infReady47 (ct:ChartNative47 D) (sm:ix≤9000)
  (ha:(D.gj 2).natDegree+4*ix+5242874≤ D.W_F)
  (hb:(D.gj 1).natDegree+2*ix+2+5242874≤2097152+D.W_F):InfReady D ix :=
 fun c cn=>⟨weighted_height47 ct c cn ix sm,weighted_inf47 ct c cn ix sm ha hb⟩
end
section
structure Ledger (U:Finset K) (D:KerD45Data) (P S:K→ K[X]) (r t u g:K[X]) (ix:ℕ) (C:Finset I) where
 d:Option L→ Slot47
 c:I→ℕ
 cz:∀i,c i=0
 dry:∀i,t.eval (BinaryIRSProfile.domain i)=0→d (some (x i))=Slot47.blank
 low:∀i∈C,∀j∈U,(d (some (x i))).cnt j j≤ ord (x i) (hval D P S t j)
 l:ℕ
 lc:l≤4*ix
 inf:(d none).d.cost+9*10000^2*l≤10000^2*(R D+20*ix-(resultant47 D).natDegree)
 ina:∀i∈U,(hval D P S t i).natDegree≤ heightH D S t ix i ∧
    10000*(heightH D S t ix i-(hval D P S t i).natDegree)≤(d none).credit i+10000*l ∧
    (d none).cnt i i≤ heightH D S t ix i-(hval D P S t i).natDegree
 inp:∀i∈U,∀j∈U,i≠j→(d none).cnt i j≤ width S t ix i j-(dif P S i j).natDegree
 spend:∀i,(d (some (x i))).d.cost+gain49 D r t u (x i)+10000^2*fee r t u g (x i)+3050000000*zero D i+1420000000*one D i+2580250000*pilot D t i+820250000*flag (i∈C) ≤
   10000^2*rootMultiplicity (x i) (resultant47 D)+3870250000+3229750000*three D i+200000*c i
 mark:∀i,i∈regular D → [y D i]∈(d (some (x i))).d.keys∧(d (some (x i))).d.wt [y D i]=70500∧∀j∈U,
   (70500:ℤ)^2≤(d (some (x i))).value j [y D i]*(d (some (x i))).value j [y D i]+4100000000*(kept50 D P S t j C i:ℤ)
 mark13:∀i,t.eval (BinaryIRSProfile.domain i)≠0 →
   (D.k i=3 → [y D i]∈(d (some (x i))).d.keys∧(d (some (x i))).d.wt [y D i]=100000∧
     ∀j∈U,(d (some (x i))).scored j [y D i]→i∈fitsProjective47 D (P j) (S j*t) t) ∧
   (D.k i=1 → [y D i]∈(d (some (x i))).d.keys∧20250≤(d (some (x i))).d.wt [y D i]∧
     ∀j∈U,(d (some (x i))).scored j [y D i]→i∈fitsProjective47 D (P j) (S j*t) t)
 earn:∀i,∀j∈U,10000*ord (x i) (hval D P S t j)+40500*kept50 D P S t j C i+9500*three D i+c i ≤
    (d (some (x i))).credit j+10000*take r t u g (x i) ∧
    (d (some (x i))).cnt j j+2*kept50 D P S t j C i≤ord (x i) (hval D P S t j)+4*(zero D i+one D i)
 atp:∀i,∀j∈U,∀k∈U,j≠k→(d (some (x i))).cnt j k+ord (x i) r≤ ord (x i) (dif P S j k)
 out:∀v∉Finset.univ.image x,(d (some v)).d.cost+gain49 D r t u v+10000^2*fee r t u g v≤10000^2*rootMultiplicity v (resultant47 D) ∧
   (∀i∈U,10000*ord v (hval D P S t i)≤(d (some v)).credit i+10000*take r t u g v ∧
    (d (some v)).cnt i i≤ ord v (hval D P S t i)) ∧
   (∀i∈U,∀j∈U,i≠j→(d (some v)).cnt i j+ord v r≤ ord v (dif P S i j))
private theorem assemble {α β γ:Type} [Fintype α] (x:α→β) (x_inj:Function.Injective x) (de:γ) (q0:α→γ) (q1:β→γ) :
  ∃d:Option β→γ,d none=de∧(∀i,d (some (x i))=q0 i)∧(∀v∉Finset.univ.image x,d (some v)=q1 v):=by
 let onF (v:β):γ:=if h:∃i,x i=v then q0 h.choose else q1 v
 have onX (i:α):onF (x i)=q0 i:=by
  simp only[onF,dite_eq_left (show ∃j,x j=x i from ⟨i,rfl⟩)]
  exact congrArg q0 (x_inj (Exists.choose_spec (show ∃j,x j=x i from ⟨i,rfl⟩)))
 let d:Option β→γ:=fun v=>Option.elim v de onF
 refine ⟨d,rfl,onX,?_⟩
 intro v hv
 have hh:¬∃i,x i=v:=by simpa using hv
 simp only[d,Option.elim,onF,dite_eq_right hh]
include a
theorem ledger (ct:ChartNative47 D) (cap:∀i,D.k i≤3) (ready:InfReady D ix) (C:Finset I) (lo:∀j∈C,D.k j=0) :
  Nonempty (Ledger U D P S r t u g ix C):=by
 obtain ⟨de,l,lc,inf,ina,inp⟩:=a.infinite47 ready
 choose q0 c cz dry low sp mk mk13 er ap using fun i=>a.grid50 ct i (cap i) C lo
 choose q1 _ out using fun v=>a.finite_out47 ct v
 obtain ⟨d,hd,hx,hy⟩:=assemble x x_inj de q0 q1
 refine ⟨d,c,cz,?_,?_,l,lc,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·intro i;rw[hx];exact dry i
 ·intro i;rw[hx];exact low i
 ·rw[hd]; exact inf
 ·rw[hd]; exact ina
 ·rw[hd]; exact inp
 ·intro i;rw[hx];exact sp i
 ·intro i;rw[hx];exact mk i
 ·intro i;rw[hx];exact mk13 i
 ·intro i;rw[hx];exact er i
 ·intro i;rw[hx];exact ap i
 ·intro v hv;rw[hy v hv];exact out v
end
section
variable {M:Finset L}
namespace Ledger
variable {C:Finset I} (b:Ledger U D P S r t u g ix C) (w:Ground M U D P S r t u g)
section
def funds (M:Finset L) := ∑v∈places M,(b.d v).d.cost
def reward (M:Finset L) (i:K) := ∑v∈places M,(b.d v).credit i
def tally (M:Finset L) (i j:K) := ∑v∈places M,(b.d v).cnt i j
def charge := ∑i,b.c i
def good (D:KerD45Data) (P S:K→ K[X]) (t:K[X]) (j:K) (C:Finset I):=((fitsProjective47 D (P j) (S j*t) t)\C).card
theorem fits_sum (D:KerD45Data) (P S:K→ K[X]) (t:K[X]) (j:K) :
  (∑i,kept50 D P S t j C i)=good D P S t j C:=by
 simp only[kept50,flag_sum,good,Finset.filter_mem_eq_inter,Finset.univ_inter]
include w
theorem left49 (ct:ChartNative47 D) :
  b.funds M+20000000*back49 D r t u+10000^2*(20*r.natDegree+9*u.natDegree+19*t.natDegree+6*g.natDegree+9*b.l)+
   3050000000*D.n0+1420000000*D.n1+2580250000*Tloss47 D t+820250000*C.card ≤
  10000^2*(R D+20*ix)+3870250000*2097152+3229750000*D.n3+200000*b.charge:=by
 have grid:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>b.spend i
 have far0:=Finset.sum_le_sum (s:=away M) fun v hv=>(b.out v (Finset.mem_sdiff.mp hv).2).1
 simp only[Finset.sum_add_distrib,←Finset.mul_sum,sums0,sums1,sums3,pilot_sum,saved50,Finset.sum_const,
  Finset.card_univ,BinaryIRSProfile.card_index,smul_eq_mul] at grid far0
 have ub:=upto M (resultant47 D)
 have pay:=w.spend
 have deg:(resultant47 D).natDegree≤ R D:=ct.rd
 have inf:=b.inf
 rw[funds,charge,split_inf,split_fin M w.grid]
 have cash:20000000*back49 D r t u≤∑v∈M,gain49 D r t u v:=by
  simp only[gain49,←Finset.mul_sum]
  apply Nat.mul_le_mul_left
  unfold back49
  have rr:rebate49 D r (t^2*u)≤∑v∈M,refund49 D r (t^2*u) v:=
   Finset.sum_le_sum_of_subset w.cash
  have le (a b:ℕ):a≤ a-b+b:=by omega
  have de:=Finset.sum_le_sum (s:=M) fun v _=>le
   (refund49 D r (t^2*u) v) (ord v u+9*ord v t)
  simp only[Finset.sum_add_distrib,←Finset.mul_sum] at de
  have ut:=upto_ord M u
  have tt:=upto_ord M t
  omega
 rw[split_fin M w.grid] at ub pay cash
 omega
theorem right (j:K) (hj:j∈U) :
  10000*heightH D S t ix j+40500*good D P S t j C+9500*D.n3+b.charge ≤
   b.reward M j+10000*(4*r.natDegree+u.natDegree+4*t.natDegree+g.natDegree+b.l) ∧
  b.tally M j j+2*good D P S t j C≤heightH D S t ix j+4*(D.n0+D.n1):=by
 have g1:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>(b.earn i j hj).1
 have g2:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>(b.earn i j hj).2
 have f1:=Finset.sum_le_sum (s:=away M) fun v hv=>((b.out v (Finset.mem_sdiff.mp hv).2).2.1 j hj).1
 have f2:=Finset.sum_le_sum (s:=away M) fun v hv=>((b.out v (Finset.mem_sdiff.mp hv).2).2.1 j hj).2
 simp only[Finset.sum_add_distrib,←Finset.mul_sum,sums0,sums1,sums3,fits_sum] at g1 g2 f1
 have pay:=w.debit
 have ub:=w.hdeg j hj
 obtain ⟨hl,inf,bnd⟩:=b.ina j hj
 rw[split_fin M w.grid] at ub pay
 constructor
 ·rw[charge,reward,split_inf,split_fin M w.grid]
  omega
 ·rw[tally,split_inf,split_fin M w.grid]
  omega
include a
theorem pair (j:K) (hj:j∈U) (k:K) (hk:k∈U) (ne:j≠k) :
  b.tally M j k+r.natDegree≤width S t ix j k:=by
 have g1:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>b.atp i j hj k hk ne
 have f1:=Finset.sum_le_sum (s:=away M) fun v hv=>(b.out v (Finset.mem_sdiff.mp hv).2).2.2 j hj k hk ne
 simp only[Finset.sum_add_distrib] at g1 f1
 have pay:=w.dr
 have ub:=upto_ord M (dif P S j k)
 have inf:=b.inp j hj k hk ne
 have deg:=a.dd hj hk
 rw[split_fin M w.grid] at ub pay
 rw[tally,split_inf,split_fin M w.grid]
 omega
end
section
def sites (M:Finset L):=active (places M) fun v=>(b.d v).d
def row (j:K) (k:Coord L):=(b.d k.1).value j k.2
def bad (D:KerD45Data):=D.n0+D.n1+D.n3
theorem bad_cap (ar:Area D):bad D≤61527:=ar.exc
theorem gs (M:Finset L) (i j:K) :
  gram (b.sites M) b.row i j=(b.funds M:ℤ)+10000000000*(b.tally M i j:ℤ)-
   100000*((b.reward M i:ℤ)+(b.reward M j:ℤ)):=by
 unfold gram sites active row funds tally reward
 rw[Finset.sum_sigma]
 push_cast
 simp only[Slot47.trace,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
include w
theorem sub:targets D⊆b.sites M:=by
 intro k hk
 obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hk
 have hm:x i∈M:=w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
 have ss:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hm)
 exact Finset.mem_sigma.mpr ⟨ss,(b.mark i hi).1⟩
omit w in
theorem diag_exact63 (j:K) (hj:j∈U) (lim:good D P S t j C≤1480000) :
  4355369728000000-4970250000*(bad D:ℤ)≤gram (targets D) b.row j j:=by
 have sz:=sumsR D
 have g:=Finset.sum_le_sum (s:=regular D) fun i hi=>(b.mark i hi).2.2 j hj
 have hits:(∑i∈regular D,kept50 D P S t j C i)≤good D P S t j C:=by
  rw[←fits_sum]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
 have hits':(∑i∈regular D,(kept50 D P S t j C i:ℤ))≤1480000:=by
  exact_mod_cast hits.trans lim
 rw[Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib,←Finset.mul_sum] at g
 unfold gram targets
 rw[Finset.sum_image (target_inj D).injOn,bad]
 change _≤∑i∈regular D,(b.d (some (x i))).value j [y D i]*(b.d (some (x i))).value j [y D i]
 omega
omit w in
theorem diag (j:K) (hj:j∈U) (lim:good D P S t j C≤1480000) :
  4355000000000000-5000000000*(bad D:ℤ)≤gram (targets D) b.row j j:=by
 have d:=b.diag_exact63 j hj lim
 clear * - d
 omega
end
section
def rate (D:KerD45Data) (r t u:K[X]) (ix loss:ℕ) (s:ℤ) (drop:ℕ):Prop :=
 330408028000000-1100000000*((D.W_F:ℤ)-5242874)-3050000000*(D.n0:ℤ)-1420000000*(D.n1:ℤ)+
  1329750000*(D.n3:ℤ)+
  7000000*((D.n0:ℤ)+(D.n1:ℤ)+(D.n3:ℤ))+
  8000000000*(r.natDegree:ℤ)+9500000000*(t.natDegree:ℤ)+8400000000*(ix:ℤ)+
  1100000000*((HeightSlack47 D ix:ℤ)+(u.natDegree:ℤ))+8100000000*(loss:ℤ) ≤
  s*10000000000+2580250000*(Tloss47 D t:ℤ)+820250000*(drop:ℤ)+20000000*(back49 D r t u:ℤ)
def bill (M:Finset L) (j:K):ℤ :=
 (b.funds M:ℤ)+10000000000*((width S t ix j j:ℤ)-(r.natDegree:ℤ))-200000*(b.reward M j:ℤ)
variable {s:ℤ} (ct:ChartNative47 D) (ok:rate D r t u ix loss s C.card)
variable (fm:∀j∈U,1479061≤ good D P S t j C+loss)
include a w ct ok fm
theorem fee_bound (j:K) (hj:j∈U) :
  b.bill M j+8100000000*((good D P S t j C:ℤ)+(loss:ℤ)-1479061) ≤
   s*10000000000-7000000*(bad D:ℤ):=by
 have sp:=b.left49 w ct
 have er:=(b.right w j hj).1
 have sz:=D.hWF_lo
 norm_num[wY] at sz
 unfold R N47.H at sp
 unfold heightH cover N47.H at er
 have lc:=b.lc
 have gd:=natDegree_le_of_dvd a.gt a.tn
 have sd:=(a.base j hj).2.1
 unfold rate at ok
 unfold bill bad width
 omega
theorem side (j:K) (hj:j∈U) (k:K) (hk:k∈U) (ne:j≠k) :
  gram (b.sites M) b.row j k ≤ s*10000000000-7000000*(bad D:ℤ) ∧
  (s≤516 → 1480000< good D P S t j C → 1480000< good D P S t k C →
   gram (b.sites M) b.row j k ≤ -1000000000000):=by
 have jp:=b.fee_bound a w ct ok fm j hj
 have kp:=b.fee_bound a w ct ok fm k hk
 have js:1479061≤ good D P S t j C+loss:=fm j hj
 have ks:1479061≤ good D P S t k C+loss:=fm k hk
 have pair:=b.pair a w j hj k hk ne
 unfold bill width at jp kp
 unfold width at pair
 rw[gs]
 omega
