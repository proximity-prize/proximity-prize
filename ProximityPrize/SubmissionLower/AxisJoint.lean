import ProximityPrize.SubmissionLower.RibbonCues1
import ProximityPrize.SubmissionLower.Sky004
import ProximityPrize.SubmissionLower.TwoPane7112
set_option autoImplicit false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
noncomputable section
namespace Iris71.Geo.Radial.Sea
local instance modeAxisMoment:Mode:=⟨1108,0,47226,by decide,by decide,by decide⟩
open Finset Iris71.Certificate
/-- Summing the coordinate flags gives the two marginal first moments. -/
theorem mean_first{k:ℕ}(q:Tray){L t:ℚ}(ht:mass q k 0=0)(hg:Grid (mass q)):
  mean (mass q) (fun i j=>L*(t+((i:ℚ)+j)/88024)) k =
  L*(t*mass q 0 0+((∑i∈range k,mass q (i+1) 0) +
   (∑j∈range 14447,mass q 0 (j+1)))/88024):=by
 have place:Placed (mass q) k:=
  ⟨hg,fun i j hi=>le_antisymm ((hg.anti hi (Nat.zero_le j)).trans_eq ht) (hg.nonneg ..),
   fun _ _ hj=>grid_zero_at _ (Or.inr (Or.inl (by omega)))⟩
 let W:Form:=fun i j=>L*(t*flag 0 0 i j+(1/88024) *
  ((∑u∈range k,flag (u+1) 0 i j) + ∑u∈range 14447,flag 0 (u+1) i j))
 have eq:mean (mass q) (fun i j=>L*(t+((i:ℚ)+j)/88024)) k=mean (mass q) W k:=by
  unfold mean
  refine sum_congr rfl fun i hi=>sum_congr rfl fun j hj=> ?_
  have hx: ∑u∈range k,flag (u+1) 0 i j=(i:ℚ):=by
   simpa[flag] using tally i k (mem_range.mp hi).le
  have hy: ∑u∈range 14447,flag 0 (u+1) i j=(j:ℚ):=by
   simpa[flag] using tally j 14447 (mem_range.mp hj).le
  unfold W
  rw[hx,hy,show flag 0 0 i j=1 by simp[flag]]
  ring
 rw[eq]
 unfold W
 simp only[mean_mul,mean_add,flags_mean place,place.flag_sum]
 ring
structure AxisNode where
 x:ℕ
 y:ℕ
 a:ℕ
 b:ℕ
 A:ℕ
 B:ℕ
 p:ℕ
 n:ℕ
namespace AxisNode
def ink(o:AxisNode)(i:ℕ):ℕ:=
 jets6 (88022-o.x*i) (28893-o.y*i)*(3120000+o.A-1-o.a*i)*(276800+o.B-1-o.b*i)
def flat2(o:AxisNode):ℕ:=
 sumN o.n fun i=>(o.p-1)*o.ink (o.p*i)+(o.p+1)*o.ink (o.p*i+o.p)
def vertical(o:AxisNode):ℕ:=column (3120000+o.A-1) (276800+o.B-1) 0
def valid(o:AxisNode)(M R:ℕ):Bool:=
 decide (0<o.x∧0<o.y∧0<o.a∧0<o.b∧0<o.A∧0<o.B ∧
  0<o.p∧0<o.n∧o.ink (o.p*o.n)=0 ∧
  2*R*88024*o.ink 0+(o.flat2+2*o.vertical)*100000000 ≤
   2*M*88024*92151602049024*3120000*276800)
private theorem tri_mono{d e w v:ℕ}(hd:d≤e)(hw:w≤v):
  triRow d w≤triRow e v:=by
 unfold triRow
 exact(sum_le_sum (s:=range (min d w)) (fun i _=>Nat.sub_le_sub_right hd i)).trans
  (sum_le_sum_of_subset_of_nonneg (range_mono (min_le_min hd hw)) fun _ _ _=>Nat.zero_le _)
private theorem jets_mono{d e w v:ℕ}(hd:d≤e)(hw:w≤v):
  jets6 d w≤jets6 e v:=by
 rw[jets6_formula,jets6_formula]
 apply Nat.mul_le_mul_left
 unfold jets
 exact(sum_le_sum (s:=range d) (fun i _=>
  tri_mono (Nat.sub_le_sub_right hd i) (Nat.sub_le_sub_right hw (2*i)))).trans
  (sum_le_sum_of_subset_of_nonneg (range_mono hd) fun _ _ _=>Nat.zero_le _)
private theorem block{u v x m B i:ℕ}(hx:x≤u)(hB:u≤B)
  (hu:u*v< m+u):(v-i)*u≤ m+B-1-x*i:=by
 rw[Nat.sub_mul,mul_comm v u,mul_comm i u]
 have:=Nat.mul_le_mul_right i hx
 omega
variable{o:AxisNode}{q:Tray}{M R k:ℕ}{t L:ℚ}
theorem ink_bound(hx:o.x≤q.x)(hy:o.y≤q.y)
  (ha:o.a≤q.a)(hb:o.b≤q.b)(hA:q.a≤o.A)(hB:q.b≤o.B)
  (hau:q.a*q.A<3120000+q.a)(hbu:q.b*q.B<276800+q.b)(i:ℕ):
  mass q i 0*q.a*q.b≤o.ink i:=by
 have h:rawMass q.x q.y q.A q.B i 0*q.a*q.b≤o.ink i:=by
  simp only[rawMass,Nat.sub_zero,Nat.mul_zero,ink]
  rw[show ∀a b c d e:ℕ,a*b*c*d*e=a*(b*d)*(c*e) by intros;ring]
  exact Nat.mul_le_mul (Nat.mul_le_mul (jets_mono
   (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hx) _)
   (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hy) _))
   (block ha hA hau)) (block hb hB hbu)
 unfold mass
 exact_mod_cast h
private theorem segment_bound(hp:0<o.p)(hg:Grid (mass q))
  (cost:∀i,mass q i 0*q.a*q.b≤o.ink i)(l:ℕ):
  2*segment (fun i=>mass q i 0) l o.p*q.a*q.b ≤
   (((o.p-1)*o.ink l+(o.p+1)*o.ink (l+o.p):ℕ):ℚ):=by
 have h:2*segment (fun i=>mass q i 0) l o.p ≤
   ((o.p:ℚ)-1)*mass q l 0+(o.p+1)*mass q (l+o.p) 0:=by
  linarith only[flat_segment hg hp l]
 refine(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg q.a))
  (Nat.cast_nonneg q.b)).trans ?_
 rw[add_mul,add_mul]
 push_cast [Nat.cast_sub hp]
 have hp':1≤(o.p:ℚ):=by exact_mod_cast hp
 rw[mul_assoc ((o.p:ℚ)-1),mul_assoc ((o.p:ℚ)-1),mul_assoc ((o.p:ℚ)+1),mul_assoc ((o.p:ℚ)+1)]
 exact add_le_add (mul_le_mul_of_nonneg_left (cost l) (by linarith))
  (mul_le_mul_of_nonneg_left (cost (l+o.p)) (by positivity))
theorem horizontal(hp:0<o.p)(hpa:0<q.a)(hpb:0<q.b)
  (he:o.ink (o.p*o.n)=0)(hg:Grid (mass q))
  (cost:∀i,mass q i 0*q.a*q.b≤o.ink i)(k:ℕ):
  2*(∑i∈range k,mass q (i+1) 0)*q.a*q.b≤(o.flat2:ℚ):=by
 have hz:mass q (o.p*o.n) 0≤0:=by
  have z:=cost (o.p*o.n)
  rw[he,Nat.cast_zero] at z
  have pa:(0:ℚ)<q.a:=by exact_mod_cast hpa
  have pb:(0:ℚ)<q.b:=by exact_mod_cast hpb
  exact nonpos_of_mul_nonpos_left (nonpos_of_mul_nonpos_left z pb) pa
 have h:(∑i∈range k,mass q (i+1) 0) ≤
   series (o.p*o.n) (fun i=>mass q i 0):=by
  unfold series
  rcases le_total k (o.p*o.n) with hk|hk
  · exact sum_le_sum_of_subset_of_nonneg (range_mono hk) (fun _ _ _=>hg.nonneg ..)
  rw[←Nat.add_sub_of_le hk,sum_range_add]
  apply add_le_of_nonpos_right
  exact sum_nonpos fun i _=>(hg.anti (by omega:o.p*o.n≤o.p*o.n+i+1) le_rfl).trans hz
 have s:=sum_le_sum (s:=range o.n) fun i _=>segment_bound hp hg cost (o.p*i)
 rw[←Finset.sum_mul,←Finset.sum_mul,←Finset.mul_sum,total_segments] at s
 unfold flat2
 rw[sumN_eq,Nat.cast_sum]
 exact(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_left h (by norm_num)) (Nat.cast_nonneg q.a)) (Nat.cast_nonneg q.b)).trans s
theorem vertical_bound(hA:q.a≤o.A)(hB:q.b≤o.B)
  (hau:q.a*q.A<3120000+q.a)(hbu:q.b*q.B<276800+q.b):
  (∑j∈range 14447,mass q 0 (j+1))*q.a*q.b≤(o.vertical:ℚ):=by
 change series 14447 (mass q 0)*q.a*q.b≤_
 rw[first_full]
 have ha:q.A*q.a≤3120000+o.A-1:=by rw[mul_comm];omega
 have hb:q.B*q.b≤276800+o.B-1:=by rw[mul_comm];omega
 have h:column q.A q.B 0*q.a*q.b≤o.vertical:=by
  unfold vertical column
  rw[show ∀a b c d e f:ℕ,a*b*c*d*e*f=(a*e)*(b*f)*c*d by intros;ring]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul ha hb))
 exact_mod_cast h
theorem sound
  (h:o.valid M R=true)(hx:o.x≤q.x)(hy:o.y≤q.y)
  (ha:o.a≤q.a)(hb:o.b≤q.b)(hA:q.a≤o.A)(hB:q.b≤o.B)
  (hau:q.a*q.A<3120000+q.a)(hbu:q.b*q.B<276800+q.b)
  (hg:Grid (mass q))(h0:mass q k 0=0)(hL:0<L)(ht:0≤t)
  (hm:((M:ℚ)/100000000)*L*(92151602049024*3120000*276800) ≤
   mean (mass q) (fun i j=>L*(t+((i:ℚ)+j)/88024)) k*q.a*q.b):
  (R:ℚ)/100000000≤t:=by
 unfold valid at h
 obtain⟨_,_,hpa,hpb,_,_,hp,_,he,hr⟩:=of_decide_eq_true h
 have cost:=ink_bound hx hy ha hb hA hB hau hbu
 have hh:=horizontal hp (hpa.trans_le ha) (hpb.trans_le hb) he hg cost k
 have hv:=vertical_bound hA hB hau hbu
 have hfirst:=mul_le_mul_of_nonneg_left (cost 0) ht
 have hprice:2*(R:ℚ)*88024*o.ink 0+(o.flat2+2*(o.vertical:ℚ))*100000000 ≤
   2*(M:ℚ)*88024*92151602049024*3120000*276800:=by exact_mod_cast hr
 have hwall:0<o.ink 0:=by
  simp only[ink,Nat.mul_zero,Nat.sub_zero]
  exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
 rw[mean_first q h0 hg] at hm
 have hv':
   (M:ℚ)/100000000*(92151602049024*3120000*276800) ≤
    (t*mass q 0 0+((∑i∈range k,mass q (i+1) 0) +
     (∑j∈range 14447,mass q 0 (j+1)))/88024)*q.a*q.b:=by
  apply le_of_mul_le_mul_left _ hL
  linarith only[hm]
 apply le_of_mul_le_mul_right _ (show(0:ℚ)<o.ink 0 by exact_mod_cast hwall)
 linarith only[hh,hv,hfirst,hprice,hv']
end AxisNode
/-- The horizontal jet count after removing a factor of degrees at least 5 and 2. -/
private def axisTerm(j:ℕ):=3*j^2*(31576+8*j)
theorem axis_jets(i:ℕ):
  jets6 (88022-5*i) (28893-2*i)=3*(14447-i)^2*(31576+8*(14447-i)):=by
 by_cases h:i≤14446
 · rw[jets6,ite_eq_right (by omega),
     show(28893-2*i+1)/2=14447-i by omega,
     show(28893-2*i+2)/2=14447-i by omega,
     show 2*(88022-5*i)+1-(28893-2*i)=31576+8*(14447-i) by omega,
     show 28893-2*i-(88022-5*i)-1=0 by omega]
   unfold three
   ring
 rw[show 28893-2*i=0 by omega,show 14447-i=0 by omega]
 cases 88022-5*i<;>simp[jets6,three]
private theorem axisTerm_sum(n:ℕ):
  ∑i∈range n,axisTerm (n-i)=15788*n*(n+1)*(2*n+1)+6*n^2*(n+1)^2:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ']
  simp only[Nat.succ_sub_succ_eq_sub,Nat.sub_zero,ih]
  unfold axisTerm
  ring
theorem axis_jets_sum(N:ℕ):
  ∑i∈range N,jets6 (88022-5*(i+1)) (28893-2*(i+1))≤356539324448305872:=by
 have he:∀i,jets6 (88022-5*(i+1)) (28893-2*(i+1))=axisTerm (14446-i):=by
  intro i
  rw[axis_jets,show 14447-(i+1)=14446-i by omega]
  rfl
 simp only[he]
 have ht: ∑i∈range 14446,axisTerm (14446-i)=356539324448305872:=by
  rw[axisTerm_sum]
  decide
 rcases le_total N 14446 with h|h
 · exact(sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _=>Nat.zero_le _)).trans_eq ht
 rw[←Nat.add_sub_of_le h,sum_range_add,ht]
 have hz: ∑i∈range (N-14446),axisTerm (14446-(14446+i))=0:=by
  apply sum_eq_zero
  intro i _
  simp[axisTerm]
 rw[hz,add_zero]
private def axisBlock(j:ℕ):=jets6 (88022-5*(j/10)) (28893-2*(j/10))
private theorem axis_block_bound(n:ℕ):
  (∑j∈range n,axisBlock j)≤10*(356539324448305872+92138846177904):=by
 have unpack:∀a:ℕ,(∑j∈range (10*a),axisBlock j) =
    10*∑j∈range a,jets6 (88022-5*j) (28893-2*j):=by
  intro a
  induction a with
  | zero=>simp
  | succ a ih=>
    rw[Nat.mul_succ,sum_range_add,ih,sum_range_succ (f:=fun j=>jets6 (88022-5*j) (28893-2*j)),mul_add]
    congr 1
    have step:∀j<10,axisBlock (10*a+j)=jets6 (88022-5*a) (28893-2*a):=by
     intro j hj
     unfold axisBlock
     rw[show(10*a+j)/10=a by omega]
    rw[sum_congr rfl (fun j hj=>step j (mem_range.mp hj)),sum_const,card_range,smul_eq_mul]
 refine(sum_le_sum_of_subset_of_nonneg (range_mono (by omega:n≤10*(n+1))) (fun _ _ _=>Nat.zero_le _)).trans ?_
 rw[unpack,sum_range_succ']
 apply Nat.mul_le_mul_left
 exact Nat.add_le_add (axis_jets_sum n) (by decide)
theorem axis_plates(N:ℕ)(w x y:ℕ→ℕ)(h:∀i,w i≤2*x i∧w i≤5*y i):
  (∑i∈range N,w i*jets6 (88022-∑j∈range (i+1),x j) (28893-∑j∈range (i+1),y j)) ≤
    10*(356539324448305872+92138846177904):=by
 have part:∀n:ℕ,(∑i∈range n,
   w i*jets6 (88022-∑j∈range (i+1),x j) (28893-∑j∈range (i+1),y j)) ≤
   ∑j∈range (∑i∈range n,w i),axisBlock j:=by
  intro n
  induction n with
  | zero=>simp
  | succ n ih=>
   rw[sum_range_succ,sum_range_succ (f:=w),sum_range_add (f:=axisBlock)]
   apply Nat.add_le_add ih
   have hx:(∑i∈range n,w i)+w n≤2*(∑i∈range (n+1),x i):=by
    rw[←sum_range_succ,Finset.mul_sum]
    exact sum_le_sum fun i _=>(h i).1
   have hy:(∑i∈range n,w i)+w n≤5*(∑i∈range (n+1),y i):=by
    rw[←sum_range_succ,Finset.mul_sum]
    exact sum_le_sum fun i _=>(h i).2
   have hc:∀t:ℕ,w n*t= ∑_∈range (w n),t:=by intro t;simp
   rw[hc]
   apply sum_le_sum
   intro j hj
   have hj':=mem_range.mp hj
   unfold axisBlock
   exact AxisNode.jets_mono (by omega) (by omega)
 exact(part N).trans (axis_block_bound _)
end Iris71.Geo.Radial.Sea
end
end
section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
local instance modeAxisSteps:Mode:=⟨1108,0,47226,by decide,by decide,by decide⟩
open Atlas71 Atlas71.Multi Gauss Koala73.Geometry MvPolynomial Module Finset
open scoped Classical Pointwise
variable{P:Ideal R}{F J N D:R}{G:Root F}
variable{i j k n:ℕ}{U:System}{W:Form}
/-- Residual dimensions after the first i horizontal factors. -/
def axisTray(x y a b:ℕ→ℕ)(i:ℕ):Tray:=
 ⟨∑s∈range i,x s, ∑s∈range i,y s,1,1,
  (3120000 - ∑s∈range i,a s)+1,(276800 - ∑s∈range i,b s)+1⟩
abbrev axisMass(q:ℕ→Tray):Form:=fun i j=>mass (q i) 1 j
theorem axis_next(l:PlaneLaw P F 1){x y a b:ℕ→ℕ}
  (hx:x i=planeX F)(hy:y i=planeY F)
  (ha:a i=planeA F)(hb:b i=planeB F)(Q:R)(j:ℕ):
  F*Q∈bin (axisTray x y a b i) 1 j↔
   Q∈bin (axisTray x y a b (i+1)) 1 j:=by
 by_cases h:Q=0
 · simp[h]
 rw[mem_bin_weight (mul_ne_zero l.prime.ne_zero h),mem_bin_weight h,wt,wt,
  sup_weight_mul_field _ (jetF_add slots) l.prime.ne_zero h,
  sup_weight_mul_field _ (idxF_add slots) l.prime.ne_zero h,
  degreeOf_mul_eq l.prime.ne_zero h,degreeOf_mul_eq l.prime.ne_zero h]
 have hi:=l.index
 unfold wt at hi
 simp only[axisTray,sum_range_succ,hx,hy,ha,hb,planeX,planeA,planeB,wt,mul_one,one_mul]
 omega
variable{q:ℕ→Tray}
def Next(F:R)(q:ℕ→Tray)(i:ℕ):Prop:=
 ∀Q:R, ∀j:ℕ,F*Q∈bin (q i) 1 j↔Q∈bin (q (i+1)) 1 j
theorem Law.step_rank(p:Law F J N D G)
  (hu:U≤bin (q i) 1 0)(hstep:Next F q i)
  (hj:∀Q∈U, ¬F∣Q→j≤(vertical F Q).natDegree):
  finrank Ω U+finrank Ω (bin (q (i+1)) 1 j) ≤
   finrank Ω (successive U F 1)+finrank Ω (bin (q i) 1 j):=by
 let V:=times (MvPolynomial.X 2^j) (bin (q (i+1)) 1 j)
 let T:=fringe (q i) 1 j⊔times F V
 let L:=bin (q i) 1 0
 have hu₀:=Submodule.finiteDimensional_of_le hu
 have hs:successive U F 1≤bin (q (i+1)) 1 0:=by
  intro Q hQ
  change F^1*Q∈U at hQ
  rw[pow_one] at hQ
  exact(hstep Q 0).mp (hu hQ)
 have hu₁:=Submodule.finiteDimensional_of_le hs
 have h₀:times F V≤times (MvPolynomial.X 2^j) (bin (q i) 1 j):=by
  rintro _ ⟨_,⟨Q,hQ,rfl⟩,rfl⟩
  exact⟨F*Q,(hstep Q j).mpr hQ,mul_left_comm ..⟩
 have h₁:T⊔U≤L:=sup_le
  ((sup_le_sup_left h₀ _).trans_eq (split_jet (q i) 1 j)) hu
 have h₂:=Submodule.finrank_mono h₁
 have hsub:T⊓U≤times F (successive U F 1):=by
  rintro Q ⟨h,hq⟩
  suffices F∣Q by
   obtain⟨Q,rfl⟩:=this
   refine⟨Q,?_,rfl⟩
   change F^1*Q∈U
   rwa[pow_one]
  by_contra hn
  obtain⟨L,hl,_,⟨Q',_,rfl⟩,he⟩:=Submodule.mem_sup.mp h
  change L+F*Q'=Q at he
  have hd:¬ F∣L:=fun h=>hn (he ▸ dvd_add h (dvd_mul_right ..))
  have hv:vertical F F=0:=by
   have hr:residue F F=0:=AdjoinRoot.mk_eq_zero.mpr dvd_rfl
   rw[vertical_free F p.free,hr,map_zero]
  have ht:=hj Q hq hn
  rw[←he,map_add,map_mul,hv,zero_mul,add_zero] at ht
  exact(low_degree (show L≠0 by rintro rfl;exact hd (dvd_zero _)) hl).not_ge (ht.trans (Polynomial.natDegree_map_le.trans (unpack_degree 2 L)))
 have h₃:=Submodule.finrank_mono hsub
 have h₄:=Submodule.finrank_sup_add_finrank_inf_eq T U
 have h₅:=Submodule.finrank_sup_add_finrank_inf_eq (fringe (q i) 1 j) (times F V)
 have h₆:=Submodule.finrank_sup_add_finrank_inf_eq (fringe (q i) 1 j)
  (times (MvPolynomial.X 2^j) (bin (q i) 1 j))
 have h₇:=le_antisymm ((inf_le_inf_left (fringe (q i) 1 j) h₀).trans_eq
  (cut_disjoint _ _ _ _)) bot_le
 rw[h₇,finrank_bot,add_zero,rank_times p.prime.ne_zero] at h₅
 have hw:(MvPolynomial.X 2:R)^j≠0:=pow_ne_zero _ (X_ne_zero _)
 rw[cut_disjoint,finrank_bot,add_zero,split_jet,rank_times hw] at h₆
 rw[rank_times p.prime.ne_zero] at h₃
 dsimp only[T,V,L] at *
 rw[rank_times hw] at h₅
 omega
variable{m:Form}
def MassGrid(m:Form):Prop:=
 (∀i j,0≤cellMass m i j)∧(∀i j,14447≤j→first m i j=0)
def Units(q:ℕ→Tray):Prop:= ∀i,(q i).a=1∧(q i).b=1
theorem axis_six(hs:Units q)(i j:ℕ):
  6*(finrank Ω (bin (q i) 1 j):ℚ)=axisMass q i j:=by
 rw[mass_six,(hs i).1,(hs i).2,Nat.cast_one,mul_one,mul_one]
theorem axis_grid(hs:Units q)(hh:∀i, ∃F≠(0:R),Next F q i):
  MassGrid (axisMass q):=by
 constructor
 · intro i j
   obtain⟨F,hf,he⟩:=hh i
   have z:=(Nat.cast_le (α:=ℚ)).mpr (strip_rank hf
    (bin_anti (q i) (i:=1) le_rfl (Nat.le_succ j))
    (fun u=>he u j) (fun u=>he u (j+1)))
   rw[Nat.cast_add,Nat.cast_add] at z
   rw[cellMass,first,first,←axis_six hs, ←axis_six hs, ←axis_six hs, ←axis_six hs]
   linarith only[z]
 intro i j hj
 have hh (v:ℕ):axisMass q v j=0:=
  grid_zero_at _ (Or.inr (Or.inl (by omega)))
 rw[first,hh,hh,sub_zero]
theorem axis_paid_le(hg:MassGrid m)(hw:Monotone (W i))
  (hk:k=14447∨(n+1:ℚ)≤W i k):first m i k≤paid m W n i:=by
 have hp (j:ℕ):0≤ if (n+1:ℚ)≤W i j then cellMass m i j else 0:=
  ite_nonneg (hg.1 ..) le_rfl
 by_cases hl:14447≤k
 · rw[hg.2 i _ hl]
   exact sum_nonneg (fun j _=>hp j)
 have hk':=hk.resolve_left (fun h=>hl h.ge)
 have he:14447=k+(14447-k):=(Nat.add_sub_of_le (by omega)).symm
 unfold paid
 rw[he,sum_range_add]
 apply le_add_of_nonneg_of_le (sum_nonneg fun j _=>hp j)
 trans ∑j∈range (14447-k),cellMass m i (k+j)
 · unfold cellMass
   rw[sum_backward,←he,hg.2 i _ le_rfl,sub_zero]
 apply sum_le_sum
 intro j _
 rw[ite_eq_left (hk'.trans (hw (Nat.le_add_right _ _)))]
theorem axis_payments{t:ℕ}(hg:MassGrid m)(hw:∀i<k, ∀j,0≤W i j):
  (∑n∈range t, ∑i∈range k,paid m W n i)≤ mean m W k:=by
 unfold paid mean
 rw[sum_comm]
 apply sum_le_sum
 intro i hi
 rw[sum_comm]
 exact sum_le_sum fun j _=>steps_le (hg.1 ..) (hw _ (mem_range.mp hi) _)
theorem Law.axis_step(p:Law F J N D G)(hs:Units q)(he:Next F q i)
  (hu:U≤bin (q i) 1 0)
  (hg:MassGrid (axisMass q))(hw:Monotone (W i))
  (ho:∀Q∈U, ¬F∣Q→(n+1:ℚ)≤W i ((vertical F Q).natDegree)):
  6*((finrank Ω U:ℚ)-finrank Ω (successive U F 1)) ≤
   paid (axisMass q) W n i:=by
 obtain⟨k,hk,hg'⟩:∃k,(k=14447∨(n+1:ℚ)≤W i k) ∧
   ∀Q∈U, ¬F∣Q→k≤(vertical F Q).natDegree:=by
  by_cases hx:∃k,(n+1:ℚ)≤W i k
  · exact⟨Nat.find hx,Or.inr (Nat.find_spec hx),fun Q hQ hn=>Nat.find_min' hx (ho Q hQ hn)⟩
  exact⟨14447,Or.inl rfl,fun Q hQ hn=>(hx ⟨_,ho Q hQ hn⟩).elim⟩
 have hh:6*((finrank Ω U:ℚ)-finrank Ω (successive U F 1))≤first (axisMass q) i k:=by
  have h:=(Nat.cast_le (α:=ℚ)).mpr (Law.step_rank p hu he hg')
  rw[Nat.cast_add,Nat.cast_add] at h
  rw[first,←axis_six hs,←axis_six hs]
  linarith only[h]
 exact hh.trans (axis_paid_le hg hw hk)
end Iris71.Geo.Radial.Sea
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 24000
noncomputable section
namespace Iris71.Geo.Radial.Sea
local instance modeAxisMean:Mode:=⟨1108,0,47226,by decide,by decide,by decide⟩
open Finset
private theorem axis_parts(a g:ℕ→ℚ)(n:ℕ):
  ∑i∈range n,a i*(g i-g (i+1)) =
   a 0*g 0-a n*g n +
   ∑i∈range n,(a (i+1)-a i)*g (i+1):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ,ih,sum_range_succ]
  ring
theorem axis_mean(m:Form)(n:ℕ)(v:ℕ→ℕ)(L t W:ℚ)
  (h:∀j,m n j=0)(h':∀i,m i 14447=0):
  mean m (fun i j=>L*(t+((∑k∈range i,(v k:ℚ))/(88024*W)+(j:ℚ)/88024))) n =
  L*(t*m 0 0+(∑i∈range n,(v i:ℚ)*m (i+1) 0)/(88024*W) +
   (∑j∈range 14447,m 0 (j+1))/88024):=by
 let a (i:ℕ):ℚ:=t+(∑k∈range i,(v k:ℚ))/(88024*W)
 have row (i:ℕ):(∑j∈range 14447,
   L*(t+((∑k∈range i,(v k:ℚ))/(88024*W)+(j:ℚ)/88024))*cellMass m i j) =
   L*(a i*first m i 0+(∑j∈range 14447,first m i (j+1))/88024):=by
  let b (j:ℕ):ℚ:=L*(a i+(j:ℚ)/88024)
  have hb (j:ℕ):b (j+1)-b j=L/88024:=by
   simp only[b,Nat.cast_add,Nat.cast_one]
   ring
  have he:first m i 14447=0:=by rw[first,h',h',sub_zero]
  simp only[←add_assoc]
  change (∑j∈range 14447,b j*(first m i j-first m i (j+1)))=_
  rw[axis_parts b (first m i),he]
  simp only[hb, ←Finset.mul_sum,show b 0=L*a i by simp[b]]
  ring
 have ha (i:ℕ):a (i+1)-a i=(v i:ℚ)/(88024*W):=by
  simp only[a,sum_range_succ]
  ring
 have hh:(∑i∈range n,a i*first m i 0) =
   t*m 0 0+(∑i∈range n,(v i:ℚ)*m (i+1) 0)/(88024*W):=by
  unfold first
  rw[axis_parts a (fun i=>m i 0),h]
  simp only[ha,show a 0=t by simp[a],mul_zero,sub_zero,div_mul_eq_mul_div,←sum_div]
 have hv (j:ℕ): ∑i∈range n,first m i (j+1)=m 0 (j+1):=by
  simpa[first,h] using sum_backward (fun i=>m i (j+1)) 0 n
 unfold mean
 simp only[row, ←Finset.mul_sum,sum_add_distrib, ←sum_div]
 rw[hh,sum_comm (s:=range n) (t:=range 14447)]
 simp only[hv]
end Iris71.Geo.Radial.Sea
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 20000
noncomputable section
namespace Iris71.Geo.Radial.Sea
local instance modeAxisPayment:Mode:=⟨1108,0,47226,by decide,by decide,by decide⟩
open Finset
private theorem axis_origin(x y a b:ℕ→ℕ)(j:ℕ):
  axisMass (axisTray x y a b) 0 j =
   mass (⟨0,0,1,1,3120000,276800⟩:Tray) 0 j:=by
 simp[axisMass,axisTray,mass,rawMass]
theorem axis_payment_any(x y a b v:ℕ→ℕ)(n M:ℕ)(t L W C:ℚ)
  (hl:0<L)(ht:0≤t)(hw:0<W)
  (h:(∑i∈range n,(v i:ℚ)*axisMass (axisTray x y a b) (i+1) 0) ≤
    C*(92151602049024*3120000*276800))
  (h0:∀j,axisMass (axisTray x y a b) n j=0)
  (hm:(M:ℚ)/100000000*L*(92151602049024*3120000*276800) ≤
   mean (axisMass (axisTray x y a b))
    (fun i j=>L*(t+((∑k∈range i,(v k:ℚ))/(88024*W)+(j:ℚ)/88024))) n):
  ((M:ℚ)-5469532)/100000000-C/88024/W≤t:=by
 rw[axis_mean _ _ _ _ _ _ h0 (fun _=>grid_zero_at _ (Or.inr (Or.inl (by omega))))] at hm
 simp only[axis_origin] at hm
 let q:Tray:=⟨0,0,1,1,3120000,276800⟩
 have hv: ∑j∈range 14447,mass q 0 (j+1) =
   (443663901883923216*3120000*276800:ℚ):=by
  change series 14447 (mass q 0)=_
  rw[first_full]
  norm_num[q,column,squareSum]
 have hx:mass q 0 0=(92138846177904*3120000*276800:ℚ):=by
  norm_num[q,mass,rawMass,jets6,three]
 rw[hv,hx,mul_comm _ L,mul_assoc L] at hm
 have hb:=le_of_mul_le_mul_left hm hl
 have hp:(∑i∈range n,(v i:ℚ)*axisMass (axisTray x y a b) (i+1) 0)/(88024*W) ≤
   C/88024/W*(92151602049024*3120000*276800):=
  (div_le_div_of_nonneg_right h (by positivity:(0:ℚ)≤88024*W)).trans_eq (by ring)
 linarith only[hb,hp,ht]
theorem axis_horizontal(x y a b v:ℕ→ℕ)(n:ℕ)(C:ℚ)
  (h:(∑i∈range n,(v i:ℚ)*jets6 (88022-∑j∈range (i+1),x j)
   (28893-∑j∈range (i+1),y j))≤C*92151602049024):
  (∑i∈range n,(v i:ℚ)*axisMass (axisTray x y a b) (i+1) 0) ≤
    C*(92151602049024*3120000*276800):=by
 have h':=mul_le_mul_of_nonneg_right h (by norm_num:(0:ℚ)≤3120000*276800)
 rw[sum_mul] at h'
 refine le_trans ?_ (h'.trans_eq (by ring))
 apply sum_le_sum
 intro i _
 simp only[axisMass,axisTray,mass,rawMass,Nat.mul_one,Nat.sub_zero,Nat.add_sub_cancel,
  Nat.cast_mul,mul_assoc]
 apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
 apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
 exact mul_le_mul (by exact_mod_cast Nat.sub_le 3120000 _)
  (by exact_mod_cast Nat.sub_le 276800 _) (Nat.cast_nonneg _) (by norm_num)
end Iris71.Geo.Radial.Sea
end
end
section
set_option linter.all false
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
local instance modeAxisHorizontal:Mode:=⟨1108,0,47226,by decide,by decide,by decide⟩
open Finset
private theorem axis_rounded_body(d w:ℕ):
  4*(3*((w+1)/2)*((w+2)/2)*(2*d+1-w))≤3*(w+1)*(w+2)*(2*d+1-w):=by
 calc
  _=3*(2*((w+1)/2))*(2*((w+2)/2))*(2*d+1-w):=by ring
  _≤_:=by gcongr<;>omega
private theorem axis_jet_reduced(d w:ℕ)(h:w≤d):
  4*jets6 d w≤3*(w+2)^2*(2*(d+2)-(w+2)):=by
 rw[jets6]
 split
 · have hd:d=0:=by omega
   subst d
   simp[three]
 rw[show w-d-1=0 by omega,show three 0=0 by rfl,add_zero]
 apply(axis_rounded_body d w).trans
 rw[sq, ←mul_assoc 3]
 exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))) (by omega)
private theorem axis_jet_overshoot(d w:ℕ)(h:d<w):
  4*jets6 d w≤3*(d+2)^2*(w+2):=by
 rw[jets6]
 split
 next htop=>
  refine le_trans ?_ (Nat.mul_le_mul_left (3*(d+2)^2) (show 2*d+2≤w+2 by omega))
  unfold three
  linarith only[Nat.zero_le (2*(d+6)*(d+1)*(d+2))]
 next htop=>
  rw[mul_add]
  apply le_trans (Nat.add_le_add_right (axis_rounded_body d w) _)
  let s:=w-d
  have hs:w=d+s:=by omega
  have hl:three (w-d-1)≤ s^3:=by
   obtain⟨u,hu⟩:=Nat.exists_eq_succ_of_ne_zero (show w-d≠0 by omega)
   unfold three s
   rw[hu,Nat.succ_sub_one]
   linarith only[Nat.zero_le u]
  apply le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hl) _)
  have he:2*d+1-w+s=d+1:=by omega
  apply Nat.le_of_add_le_add_right (b:=3*(w+1)*(w+2)*s)
  rw[add_right_comm,←mul_add,he,hs]
  linarith only[Nat.zero_le ((d+s+2)*(2*d+3)),Nat.zero_le (s^2),Nat.zero_le (s^3),
   Nat.mul_le_mul_right (s^2) (show s≤d by omega)]
private theorem axis_amgm(D W J:ℚ)(h:0≤W)(hd:W≤D)
  (hj:4*J≤3*W^2*(2*D-W)):
  9*27*275^2*J≤8*(27*D+124*W)^3:=by
 have hp:=mul_nonneg (sq_nonneg (2*(27*(2*D-W))-275*W))
  (show 0≤27*(2*D-W)+4*(275*W) by linarith)
 linarith only[hp,hj]
private theorem axis_jet_bound(d w:ℕ):
  9*27*275^2*(jets6 d w:ℚ)≤8*(27*((d:ℚ)+2)+124*((w:ℚ)+2))^3:=by
 rcases le_or_gt w d with h|h
 · have hl:=Nat.cast_le (α:=ℚ) |>.mpr (axis_jet_reduced d w h)
   rw[Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega)] at hl
   push_cast at hl
   exact axis_amgm _ _ _ (by positivity) (by exact_mod_cast Nat.add_le_add_right h 2) hl
 have hl:=Nat.cast_le (α:=ℚ) |>.mpr (axis_jet_overshoot d w h)
 push_cast at hl
 have hh:(d:ℚ)≤w:=by exact_mod_cast h.le
 apply(axis_amgm (((d:ℚ)+2+((w:ℚ)+2))/2) ((d:ℚ)+2) _ (by positivity) (by linarith)
  (by linarith only[hl])).trans
 apply mul_le_mul_of_nonneg_left _ (by norm_num)
 exact pow_le_pow_left₀ (by positivity) (by linarith) _
private theorem axis_tail(coordX coordY:ℕ):
  9*27*275^2*(jets6 (88022-coordX) (28893-coordY):ℚ) ≤
   8*((5959628-(27*coordX+124*coordY):ℕ):ℚ)^3:=by
 by_cases hx:88022≤coordX
 · rw[Nat.sub_eq_zero_of_le hx,jets6,if_pos (by omega),show three 0=0 by rfl]
   simp only[Nat.cast_zero,mul_zero]
   positivity
 by_cases hy:28893≤coordY
 · rw[Nat.sub_eq_zero_of_le hy,jets6,if_neg (by omega)]
   simp only[Nat.zero_sub,show three 0=0 by rfl,show(0+1)/2=(0:ℕ) by rfl,
    Nat.mul_zero,Nat.zero_mul,Nat.add_zero,Nat.cast_zero,mul_zero]
   positivity
 have he:5959628-(27*coordX+124*coordY)=27*((88022-coordX)+2)+124*((28893-coordY)+2):=by omega
 rw[he]
 push_cast
 exact axis_jet_bound _ _
private theorem axis_fourth(x v:ℕ):
  4*(v:ℚ)*((x-v:ℕ):ℚ)^3+((x-v:ℕ):ℚ)^4≤(x:ℚ)^4:=by
 rcases le_total v x with h|h
 · have he:(x:ℚ)=((x-v:ℕ):ℚ)+(v:ℚ):=by exact_mod_cast (Nat.sub_add_cancel h).symm
   conv_rhs=>rw[he]
   have hp:0≤6*((x-v:ℕ):ℚ)^2*(v:ℚ)^2+4*((x-v:ℕ):ℚ)*(v:ℚ)^3+(v:ℚ)^4:=by
    positivity
   linarith only[hp]
 rw[Nat.sub_eq_zero_of_le h]
 simp only[Nat.cast_zero,zero_pow (by decide:3≠0),zero_pow (by decide:4≠0),
  mul_zero,add_zero]
 positivity
private theorem axis_series(x y:ℕ→ℕ)(n:ℕ):
  (∑i∈range n,((27*x i+124*y i:ℕ):ℚ)*jets6 (88022-∑j∈range (i+1),x j)
   (28893-∑j∈range (i+1),y j))≤1489907*92151602049024:=by
 let R (i:ℕ):=5959628-(27*(∑j∈range i,x j)+124*(∑j∈range i,y j))
 let v (i:ℕ):=27*x i+124*y i
 let M (i:ℕ):=jets6 (88022-∑j∈range i,x j) (28893-∑j∈range i,y j)
 have hstep (i:ℕ):
   (9*27*275^2:ℚ)*((v i:ℚ)*M (i+1)) ≤
    2*((R i:ℚ)^4-(R (i+1):ℚ)^4):=by
  have he:R (i+1)=R i-v i:=by
   simp only[R,v,sum_range_succ]
   omega
  have hq:9*27*275^2*(M (i+1):ℚ)≤8*(R (i+1):ℚ)^3:=axis_tail _ _
  have hs:=axis_fourth (R i) (v i)
  rw[←he] at hs
  linarith only[mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α:=ℚ) (v i)),hs]
 have ht:=sum_le_sum (s:=range n) fun i _=>hstep i
 rw[←mul_sum, ←mul_sum] at ht
 have he: ∑i∈range n,((R i:ℚ)^4-(R (i+1):ℚ)^4)=5959628^4-(R n:ℚ)^4:=by
  have hr:R 0=5959628:=by simp[R]
  simpa only[Nat.zero_add,hr,Nat.cast_ofNat] using sum_backward (fun i=>(R i:ℚ)^4) 0 n
 rw[he] at ht
 change (∑i∈range n,(v i:ℚ)*M (i+1))≤_
 linarith only[ht,show 0≤(R n:ℚ)^4 by positivity]
theorem nf2a(x y a b:ℕ→ℕ)(n:ℕ):
  (∑i∈range n,((27*x i+124*y i:ℕ):ℚ)*axisMass (axisTray x y a b) (i+1) 0) ≤
   1489907*(92151602049024*3120000*276800):=
 axis_horizontal x y a b (fun i=>27*x i+124*y i) n 1489907 (axis_series x y n)
private theorem axis_amgm4(x y:ℚ)(hx:0≤x)(hy:0≤y):
  256*x^3*y≤27*(x+y)^4:=by
 linarith only[mul_nonneg (sq_nonneg (x-3*y))
  (show 0≤27*x^2+14*x*y+3*y^2 by positivity)]
private theorem axis_fifth(x v:ℕ):
  5*(v:ℚ)*((x-v:ℕ):ℚ)^4+((x-v:ℕ):ℚ)^5≤(x:ℚ)^5:=by
 rcases le_total v x with h|h
 · have he:(x:ℚ)=((x-v:ℕ):ℚ)+(v:ℚ):=by exact_mod_cast (Nat.sub_add_cancel h).symm
   conv_rhs=>rw[he]
   have hp:0≤10*((x-v:ℕ):ℚ)^3*(v:ℚ)^2+10*((x-v:ℕ):ℚ)^2*(v:ℚ)^3 +
     5*((x-v:ℕ):ℚ)*(v:ℚ)^4+(v:ℚ)^5:=by positivity
   linarith only[hp]
 rw[Nat.sub_eq_zero_of_le h]
 simp only[Nat.cast_zero,zero_pow (by decide:4≠0),zero_pow (by decide:5≠0),
  mul_zero,add_zero]
 positivity
private theorem axis_seed_termB(coordX coordY K:ℕ):
  256*1^3*7*(9*27*275^2)*((jets6 (88022-coordX) (28893-coordY):ℚ)
   * ((276800-K:ℕ):ℚ))≤216*((7897228-(27*coordX+124*coordY+7*K):ℕ):ℚ)^4:=by
 by_cases hx:5959628≤27*coordX+124*coordY
 · have h:=axis_tail coordX coordY
   rw[Nat.sub_eq_zero_of_le hx,Nat.cast_zero] at h
   have hz:(jets6 (88022-coordX) (28893-coordY):ℚ)=0:=by
    linarith only[h,Nat.cast_nonneg (α:=ℚ) (jets6 (88022-coordX) (28893-coordY))]
   rw[hz,zero_mul,mul_zero]
   positivity
 by_cases hk:276800≤K
 · rw[Nat.sub_eq_zero_of_le hk,Nat.cast_zero,mul_zero,mul_zero];positivity
 let r:=5959628-(27*coordX+124*coordY)
 let u:=276800-K
 have hq:=mul_le_mul_of_nonneg_right (axis_tail coordX coordY) (Nat.cast_nonneg (α:=ℚ) u)
 have h:=axis_amgm4 (1*(r:ℚ)) (7*(u:ℚ)) (by positivity) (by positivity)
 have he:7897228-(27*coordX+124*coordY+7*K)=1*r+7*u:=by unfold r u;omega
 rw[he]
 push_cast
 unfold r u at *
 linarith only[h,hq]
private theorem axis_seed_seriesB(x y k:ℕ→ℕ)(n:ℕ):
  (∑i∈range n,((27*x i+124*y i+7*k i:ℕ):ℚ) *
   ((jets6 (88022-∑j∈range (i+1),x j) (28893-∑j∈range (i+1),y j):ℚ) *
   ((276800-∑j∈range (i+1),k j:ℕ):ℚ)))≤1579715*92151602049024*276800:=by
 let R (i:ℕ):=7897228-(27*(∑j∈range i,x j)+124*(∑j∈range i,y j)
  + 7*(∑j∈range i,k j))
 let v (i:ℕ):=27*x i+124*y i+7*k i
 let M (i:ℕ):=(jets6 (88022-∑j∈range i,x j) (28893-∑j∈range i,y j):ℚ) *
  ((276800-∑j∈range i,k j:ℕ):ℚ)
 have hstep (i:ℕ):
   (5*256*1^3*7*(9*27*275^2):ℚ)*((v i:ℚ)*M (i+1)) ≤
    216*((R i:ℚ)^5-(R (i+1):ℚ)^5):=by
  have he:R (i+1)=R i-v i:=by
   simp only[R,v,sum_range_succ]
   omega
  have hq:256*1^3*7*(9*27*275^2)*M (i+1)≤216*(R (i+1):ℚ)^4:=
   axis_seed_termB _ _ _
  have hs:=axis_fifth (R i) (v i)
  rw[←he] at hs
  linarith only[mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α:=ℚ) (v i)),hs]
 have ht:=sum_le_sum (s:=range n) fun i _=>hstep i
 rw[←mul_sum, ←mul_sum] at ht
 have he: ∑i∈range n,((R i:ℚ)^5-(R (i+1):ℚ)^5)=7897228^5-(R n:ℚ)^5:=by
  have hr:R 0=7897228:=by simp[R]
  simpa only[Nat.zero_add,hr,Nat.cast_ofNat] using sum_backward (fun i=>(R i:ℚ)^5) 0 n
 rw[he] at ht
 change (∑i∈range n,(v i:ℚ)*M (i+1))≤_
 linarith only[ht,show 0≤(R n:ℚ)^5 by positivity]
theorem axis_horizontalB(x y a b:ℕ→ℕ)(n:ℕ):
  (∑i∈range n,((27*x i+124*y i+7*b i:ℕ):ℚ)*axisMass (axisTray x y a b) (i+1) 0) ≤
   1579715*(92151602049024*3120000*276800):=by
 have hh:=mul_le_mul_of_nonneg_right (axis_seed_seriesB x y b n)
  (by norm_num:(0:ℚ)≤3120000)
 rw[sum_mul] at hh
 refine le_trans ?_ (hh.trans_eq (by ring))
 apply sum_le_sum
 intro i _
 simp only[axisMass,axisTray,mass,rawMass,Nat.mul_one,Nat.mul_zero,Nat.sub_zero,Nat.add_sub_cancel,Nat.cast_mul]
 have hc:((3120000-∑j∈range (i+1),a j:ℕ):ℚ)≤3120000:=by
  exact_mod_cast Nat.sub_le 3120000 _
 have he:=mul_le_mul_of_nonneg_left hc
  (show 0≤(((27*x i+124*y i+7*b i:ℕ):ℚ) *
   ((jets6 (88022-∑j∈range (i+1),x j) (28893-∑j∈range (i+1),y j):ℚ) *
   ((276800-∑j∈range (i+1),b j:ℕ):ℚ))) by positivity)
 convert he using 1<;>push_cast<;>ring
end Iris71.Geo.Radial.Sea
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
local instance modeAxisRigid:Mode:=⟨1108,0,47226,by decide,by decide,by decide⟩
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry MvPolynomial
open scoped Classical
variable{F Q J N D:R}{G:Root F}{P:Ideal R}
variable{net:Net Ω (Fin 5)}{g c:ℕ}
/-- Discard all vertical terms above the degree in the residue field. -/
private theorem axis_representative(p:Law F J N D G)(Q:R):
  ∃H:R,degreeOf 2 H≤(vertical F Q).natDegree∧F∣Q-H:=by
 let j:=(vertical F Q).natDegree
 let H:R:= ∑i∈Finset.range (j+1),(unpack 2 Q).coeff i*MvPolynomial.X 2^i
 refine⟨H,?_,?_⟩
 · unfold H
   refine(degreeOf_sum_le ..).trans (Finset.sup_le fun i hi=> ?_)
   refine(degreeOf_mul_le ..).trans ?_
   rw[unpack_clean,zero_add]
   apply(degreeOf_pow_le ..).trans
   simpa[degreeOf_X] using (Nat.le_of_lt_succ (Finset.mem_range.mp hi):i≤j)
 · apply vertical_dvd p.prime p.free p.balance.positive
   have hx:vertical F (MvPolynomial.X 2)=Polynomial.X:=by
    change (unpack 2 (MvPolynomial.X 2)).map (residue F)=_
    rw[unpack,aeval_X,ite_eq_left rfl,Polynomial.map_X]
   rw[map_sub,sub_eq_zero]
   refine((vertical F Q).as_sum_range_C_mul_X_pow).trans ?_
   unfold H
   rw[map_sum]
   refine Finset.sum_congr rfl fun i _=> ?_
   rw[vertical_coeff,map_mul,vertical_free _ (unpack_clean ..),map_pow,hx]
private theorem axis_vertical(p:Law F J N D G)(l:PlaneLaw P F 1)
  (q:Weigh net g c)(hp:Parent P true)(hu:SmallFactor Q)(hn:¬F∣Q):
  van net P Q≤c*(vertical F Q).natDegree:=by
 have hQ:Q≠0:=by rintro rfl;exact hn (dvd_zero _)
 have hd:jetPlaces.card=dim P:=by rw[hp.size];decide
 have hj:(vertical F Q).natDegree<p7000:=
  lt_of_le_of_lt (Polynomial.natDegree_map_le.trans (unpack_degree 2 Q)) (small_var hu 2)
 by_contra! hv
 have hs:=rigid_step (j:=2) hp.prime (q.solves hp.prime hp.light) hd q.outside hQ hv
 obtain⟨H,hH,hf⟩:=axis_representative p Q
 have hf':Atlas71.Multi.Stable P 2 F (vertical F Q).natDegree:=by
  intro a ha
  cases a with
  | zero=>exact l.mem
  | succ a=>
   rw[Function.iterate_succ_apply,pderiv_eq_zero_of_notMem_vars
    (fun h=>mem_vars_iff_degreeOf_ne_zero.mp h p.free)]
   exact Atlas71.Multi.Stable.zero P 2 a a le_rfl
 have hh:Atlas71.Multi.Stable P 2 (Q-H) (vertical F Q).natDegree:=by
  obtain⟨U,hu⟩:=hf
  rw[hu,mul_comm]
  exact hf'.mul U
 have ht:=hs.sub hh
 rw[sub_sub_cancel] at ht
 exact hn ((dvd_sub_left (l.polar.extract hH hj ht)).mp hf)
theorem Law.axis_rigid(p:Law F J N D G)(l:PlaneLaw P F 1)
  (q:Weigh net g c)(hp:Parent P true)(i:ℕ)
  (hsm:SmallFactor (F^i*Q))(hn:¬F∣Q):
  van net P (F^i*Q)≤c*(i+(vertical F Q).natDegree):=by
 have hQ:Q≠0:=by rintro rfl;exact hn (dvd_zero _)
 induction i with
 | zero=>
  rw[pow_zero,one_mul] at hsm ⊢
  rw[zero_add]
  exact axis_vertical p l q hp hsm hn
 | succ i ih=>
  rw[pow_succ',mul_assoc] at hsm ⊢
  have hu:F^i*Q≠0:=mul_ne_zero (pow_ne_zero _ p.prime.ne_zero) hQ
  have hn':=mul_ne_zero p.prime.ne_zero hu
  have hs:SmallFactor F:=factorBox (dvd_mul_right _ _) hn' hsm
  have hrec:=ih (factorBox (dvd_mul_left _ _) hn' hsm)
  obtain⟨a,ha⟩:=factor_deriv hs p.prime
  have hd:jetPlaces.card=dim P:=by rw[hp.size];decide
  have hf:=Polar.bound (p:=p7000) hp.prime (q.solves hp.prime hp.light) hd q.outside
   p.prime ha l.polar p.free p.prime.not_isUnit (small_var hs 2)
  rw[p.free,max_eq_right (Nat.zero_le 1),mul_one] at hf
  rw[van_mul net P p.prime.ne_zero hu,Nat.succ_add,Nat.mul_succ]
  omega
theorem Law.axis_rigid_add(p:Law F J N D G)(l:PlaneLaw P F 1)
  (q:Weigh net g c)(hp:Parent P true){otherProduct:R}(i:ℕ)
  (hsm:SmallFactor (otherProduct*(F^i*Q)))(hn:¬F∣Q)(hv:otherProduct∉P):
  van net P (otherProduct*(F^i*Q))≤c*(i+(vertical F Q).natDegree):=by
 have hZ:otherProduct≠0:=by rintro rfl;exact hv P.zero_mem
 have hQ:Q≠0:=by rintro rfl;exact hn (dvd_zero _)
 have hU:=mul_ne_zero (pow_ne_zero i p.prime.ne_zero) hQ
 have hb:SmallFactor (F^i*Q):=factorBox (dvd_mul_left _ _) (mul_ne_zero hZ hU) hsm
 rw[van_mul net P hZ hU,Nat.eq_zero_of_not_pos (mt (van_pos net hp.prime hZ).mp hv),zero_add]
 exact Law.axis_rigid p l q hp i hb hn
section Graphs
open Flow Ruling
variable{P':Ideal R}{F' B:R}{H H':Raw}
-- The two graph equations reduce to the same prime plane equation.
private theorem axis_graph_le(v:Graph P H)(v':Graph P' H')
  (hb:Prime B)(hd:degreeOf 2 B=0)(h:B∈P)(h':B∈P'):P≤P':=by
 have h₁:B∣includeRaw H:=
  ((hb.irreducible.dvd_iff.mp ((v.test B hd).mp h)).resolve_left
   (fun ht=>v.prime.ne_top (Ideal.eq_top_of_isUnit_mem _ v.main ht))).dvd
 have h₂:B∣includeRaw H':=
  ((hb.irreducible.dvd_iff.mp ((v'.test B hd).mp h')).resolve_left
   (fun ht=>v'.prime.ne_top (Ideal.eq_top_of_isUnit_mem _ v'.main ht))).dvd
 have hm:includeRaw H∈P':=P'.mem_of_dvd h₁ h'
 have hl:includeRaw (move H)∈P':=by
  have ht:=v'.tangent (f:=H) hm
  have hz:pderiv 2 H=0:=
   pderiv_eq_zero_of_notMem_vars (fun hx=>mem_vars_iff_degreeOf_ne_zero.mp hx v.free)
  rw[Motor.turn,hz,mul_zero,sub_zero] at ht
  change includeRaw (Flow.slope H'*move H)∈P' at ht
  rw[map_mul] at ht
  exact(v'.prime.mem_or_mem ht).resolve_left v'.live
 have hd':degreeOf 2 (includeRaw (Flow.slope H))=0:=by
  rw[raw_var,Flow.slope,two_mul]
  have hz:degreeOf 2 (pderiv 1 H)≤0:=(deriv_degree _ _ H).trans v.free.le
  exact Nat.eq_zero_of_le_zero ((degreeOf_add_le ..).trans (max_le hz hz))
 have hn':includeRaw (Flow.slope H)∉P':=
  fun hs=>v.live (P.mem_of_dvd (h₂.trans ((v'.test _ hd').mp hs)) h)
 intro f hf
 obtain⟨n,a,b,hf'⟩:=v.eliminate hf
 have hs:f*includeRaw (Flow.slope H)^n∈P':=by
  rw[←map_pow,hf']
  exact P'.add_mem (P'.mul_mem_left _ hl) (P'.mul_mem_left _ hm)
 exact(v'.prime.mem_or_mem hs).resolve_right fun hs'=>hn' (v'.prime.mem_of_pow_mem n hs')
theorem axis_graph_ne(l:PlaneLaw P F 1)(hp:Parent P true)(gr:InGraph P F H)
  (l':PlaneLaw P' F' 1)(hp':Parent P' true)(gr':InGraph P' F' H')
  (hne:P≠P'):F∉P':=by
 intro he
 exact hne (le_antisymm (axis_graph_le gr.graph gr'.graph l.prime l.free l.mem he)
  (axis_graph_le gr'.graph gr.graph l.prime l.free he l.mem))
end Graphs
/-- A section's filtration index is bounded by the last surviving layer
at the generic point and its weighted order of vanishing there. -/
theorem axis_van_bound{D:Ideal R}{f:R}{j:ℕ}
  (hv:net.Valid p7000)(hp:D.IsPrime)(hj:j≤net.T)
  (hf:f∈net.V j)(hn:f≠0):
  j≤net.top D+van net D f:=by
 have h:j-net.top D≤van net D f:=by
  letI:=hp
  letI:=through_char Ω (FractionRing (R ⧸ D)) p7000
  rw[van_eq net hp,orderAt_iff hn]
  have h':=net.order (geomPoint D) hv hj hf
  rwa[ker_geomPoint] at h'
 omega
open Finset in
theorem axis_split{α:Type} [DecidableEq α](f:ℕ→α)(F:α→R)(i:ℕ)
  (hp:P.IsPrime)(hne:∀j< i,f j≠f i→F (f j)∉P):
  ∃Z₀∉P,(∏j∈range i,F (f j)) =
   Z₀*(F (f i))^((range i).filter (fun j=>f j=f i)).card:=by
 letI:=hp
 refine⟨∏j∈(range i).filter (fun j=> ¬ f j=f i),F (f j),?_,?_⟩
 · intro h
   obtain⟨j,hj,hm⟩:=Ideal.IsPrime.prod_mem_iff.mp h
   obtain⟨hji,hd⟩:=mem_filter.mp hj
   exact hne j (mem_range.mp hji) hd hm
 · refine(prod_filter_not_mul_prod_filter (range i) (fun j=>f j=f i)
    (fun j=>F (f j))).symm.trans ?_
   apply congrArg (_ * ·)
   rw[←prod_const]
   exact prod_congr rfl fun j hj=>congrArg F (mem_filter.mp hj).2
end Iris71.Geo.Radial.Sea
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Iris71
open Finset
/-- Choose an axis with minimum current time, increasing its next time by one tick. -/
theorem axis_greedy{α:Type*} [DecidableEq α](I:Finset α)(w:α→ℕ)(t:α→ℚ)
  (hw:0 < ∑a∈I,(w a:ℚ)):
  ∃f:ℕ→α,(∀k,f k∈I)∧ ∀k,
   t (f k)+(((range k).filter (fun j=>f j=f k)).card:ℚ)/88024 ≤
    mean I (fun a=>(w a:ℚ)) t +
     (∑j∈range k,(w (f j):ℚ))/(88024 * ∑a∈I,(w a:ℚ)):=by
 have hI:I.Nonempty:=by
  by_contra h
  rw[not_nonempty_iff_eq_empty.mp h,sum_empty] at hw
  exact lt_irrefl _ hw
 let time (c:α→ℕ) (a:α):=t a+(c a:ℚ)/88024
 choose pick hp hmin using fun c=>exists_min_image I (time c) hI
 let C:ℕ→α→ℕ:=Nat.rec (motive:=fun _=>α→ℕ) (fun _=>0)
  (fun _ c a=>c a+if pick c=a then 1 else 0)
 let f:ℕ→α:=fun k=>pick (C k)
 have hc (k:ℕ) (a:α):C k a=((range k).filter (fun j=>f j=a)).card:=by
  induction k with
  | zero=>simp[C]
  | succ k ih=>
   change C k a+(if f k=a then 1 else 0)=_
   simp only[Finset.card_filter,sum_range_succ] at ih ⊢
   rw[ih]
 have hs (k:ℕ): ∑a∈I,(w a:ℚ)*(Nat.cast (R:=ℚ) (C k a)) =
   ∑j∈range k,(w (f j):ℚ):=by
  induction k with
  | zero=>simp[C]
  | succ k ih=>
   change ∑a∈I,(w a:ℚ)*(Nat.cast (R:=ℚ) (C k a+if f k=a then 1 else 0))=_
   simp only[Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mul_add,
    mul_ite,mul_one,mul_zero,sum_add_distrib,sum_range_succ]
   rw[ih,sum_ite_eq,if_pos (show f k∈I from hp _)]
 refine⟨f,fun k=>hp _,fun k=> ?_⟩
 rw[←hc]
 have hm:=le_mean (w:=fun a=>(w a:ℚ)) (I:=I) (t:=time (C k))
  (fun _ _=>Nat.cast_nonneg _) (hmin (C k)) hw
 apply hm.trans
 simp only[mean,time,mul_add, ←mul_div_assoc,sum_add_distrib, ←Finset.sum_div]
 rw[hs,add_div,div_div]
end Iris71
end
end
section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
local instance modeAxisJoint:Mode:=⟨1108,0,47226,by decide,by decide,by decide⟩
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry MvPolynomial Module Finset Flow Ruling
open scoped Classical Pointwise
variable{P:Ideal R}{F Q:R}{H:Raw}
variable{i j k n C G M:ℕ}{net:Net Ω (Fin 5)}
variable{E:ℚ}{tab:Layers (Dual.val M)}
local notation "unitC" => Atlas71.Physical.factor
local notation "axisCap" => (92151602049024*3120000*276800 : ℚ)
private theorem axis_witness(ss:WindowSurvey net G C E tab)(hi:i<tab.n)(hr:0<tab.R i):
  ∃j:ℕ,j≤net.T∧(j:ℚ)/unitC C=tab.level i ∧
   tab.R i*axisCap≤6*finrank Ω (net.V j):=by
 obtain⟨j,he,hj⟩:=ss.raw i hi
 obtain⟨k,d,hk,hk',_⟩:=ss.base.layer i hi hr
 have heq:=he.trans hk'.symm
 rw[div_eq_div_iff ss.scale.fac.ne' ss.scale.fac.ne'] at heq
 have hjk:j=k:=Nat.cast_injective (R:=ℚ) (mul_right_cancel₀ ss.scale.fac.ne' heq)
 refine⟨j,hjk.symm ▸ hk,he,?_⟩
 apply(le_div_iff₀ (show 0<axisCap by norm_num)).mp
 convert hj using 2<;>norm_num[Fin.prod_univ_two,Atlas71.Physical.Revised.limits]
private theorem axis_small(ss:WindowSurvey net G C E tab)(hf:F∈net.V j):
  SmallFactor F:=by
 obtain⟨ha,hb,hc⟩:=(box_mem slots).mp (ss.box j hf)
 exact(box_mem slots).mpr ⟨ha,hb,fun i=>(hc i).trans (by fin_cases i<;>decide)⟩
private theorem axis_level(ss:WindowSurvey net G C E tab)(hp:Parent P true)
  {q t:ℚ}(ht:age net C P≤t)(lo:ℕ)(h:t+(lo:ℚ)/88024≤q)
  (hj:j≤net.T)(he:(j:ℚ)/unitC C=tab.level n)
  (hf:F∈net.V j)(hn:F≠0)(hv:van net P F≤C*(lo+i)):
  (n+1:ℚ)≤tab.scale*(q+(i:ℚ)/88024):=by
 have hw:=axis_van_bound ss.weights.valid hp.prime hj hf hn
 have hr:(j:ℚ)≤(net.top P:ℚ)+C*((lo:ℚ)+i):=by
  exact_mod_cast hw.trans (Nat.add_le_add_left hv _)
 rw[mul_comm,←div_le_iff₀ tab.pos]
 change tab.level n≤_
 rw[←he]
 have hp':(0:ℚ)<C:=Nat.cast_pos.mpr ss.scale.pos
 unfold age at ht
 refine(div_le_div_of_nonneg_right hr ss.scale.fac.le).trans ?_
 rw[add_div,Atlas71.Physical.factor,
  show(C:ℚ)*((lo:ℚ)+i)/(C*88024)=(lo:ℚ)/88024+(i:ℚ)/88024 by field_simp]
 unfold Atlas71.Physical.factor at ht
 linarith only[ht,h]
private theorem axis_initial(ss:WindowSurvey net G C E tab)
  (x y a b:ℕ→ℕ):
  net.V j≤bin (axisTray x y a b 0) 1 0:=by
 intro f hf
 refine mem_bin.mpr ?_
 intro e he
 have hs:=ss.box j hf
 rw[boxSpace,mem_restrictSupport_iff] at hs
 obtain⟨hx,hy,hz⟩:=hs he
 change e 0+e 1+e 2≤88021 at hx
 change e 1+2*e 2≤28892 at hy
 have ha:e 3≤3119999:=hz 0
 have hb:e 4≤276799:=hz 1
 simp only[allowed,axisTray,range_zero,sum_empty]
 omega
structure AxisAt(net:Net Ω (Fin 5)) (C:ℕ) (P:Ideal R) (F:R) (t:ℚ):Prop where
 hp:Parent P true
 plane:PlaneLaw P F 1
 graph:∃H,InGraph P F H
 pos:0<planeY F
 time:age net C P≤t
variable{α:Type} [DecidableEq α]
variable{I:Finset α}{A:α→Ideal R}{D:α→R}{t:α→ℚ}{w:α→ℕ}
private def used(f:ℕ→α)(i:ℕ):=
 ((range i).filter (fun j=>f j=f i)).card
private theorem one_step{U:System}{R₀:R}(h:Q∈successive U R₀ 1):R₀*Q∈U:=by
 change R₀^1*Q∈U at h
 rwa[pow_one] at h
private theorem axis_layer(ss:WindowSurvey net G C E tab)
  (hc:∀a∈I,AxisAt net C (A a) (D a) (t a))
  (hn:Set.InjOn A I)
  (f:ℕ→α)(hf:∀k,f k∈I)
  {q:ℕ→Tray}(hs:Units q)(he:∀i,Next (D (f i)) q i)
  {W:Form}(hw:∀i,Monotone (W i))
  (ho:∀i j:ℕ,tab.scale*(t (f i)+(used f i:ℚ)/88024+(j:ℚ)/88024)≤W i j)
  (h0:axisMass q k 0=0)
  (hV:∀j,net.V j≤bin (q 0) 1 0)
  (hg:MassGrid (axisMass q))(n:ℕ)(hnr:n<tab.n):
  tab.R n*axisCap≤ ∑i∈range k,paid (axisMass q) W n i:=by
 by_cases hpos:0<tab.R n
 swap
 · exact(mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hpos) (by positivity)).trans
    (sum_nonneg fun _ _=>sum_nonneg fun _ _=>ite_nonneg (hg.1 ..) le_rfl)
 obtain⟨j,hj,hlev,hcost⟩:=axis_witness ss hnr hpos
 let Z₀:ℕ→R:=fun i=> ∏r∈range i,D (f r)
 let V:ℕ→ System:=fun i=>discount (net.V j) (Z₀ i)
 have hz:V 0=net.V j:=by
  ext Q
  change Z₀ 0*Q∈net.V j↔_
  simp[Z₀]
 have hv (i:ℕ):V (i+1)=successive (V i) (D (f i)) 1:=by
  ext Q
  change Z₀ (i+1)*Q∈net.V j↔Z₀ i*(D (f i)^1*Q)∈net.V j
  simp only[Z₀,prod_range_succ,pow_one,mul_assoc]
 have hinc (i:ℕ):V i≤bin (q i) 1 0:=by
  induction i with
  | zero=>rw[hz];exact hV j
  | succ i ih=>
   rw[hv i]
   intro Q hQ
   exact(he i Q 0).mp (ih (one_step (U:=V i) (R₀:=D (f i)) hQ))
 let d (i:ℕ):=(finrank Ω (V i):ℚ)
 have hk:d k=0:=by
  have h₁:=axis_six hs k 0
  rw[h0] at h₁
  have h₂:=(Nat.cast_le (α:=ℚ)).mpr (Submodule.finrank_mono (hinc k))
  exact le_antisymm (by unfold d;linarith only[h₁,h₂]) (Nat.cast_nonneg _)
 have hstep (i:ℕ):6*(d i-d (i+1))≤paid (axisMass q) W n i:=by
  have hi:=hc (f i) (hf i)
  obtain⟨H,hH⟩:=hi.graph
  obtain⟨r,hr⟩:=make_law hi.plane hH hi.pos
  unfold d
  rw[hv i]
  apply Law.axis_step hr hs (he i) (hinc i) hg (hw i)
  intro Q hQ hnd
  apply le_trans _ (ho i _)
  have hd (s:ℕ) (_:s< i) (hne:f s≠f i):D (f s)∉A (f i):=by
   have hs:=hc (f s) (hf s)
   exact axis_graph_ne hs.plane hs.hp (Classical.choose_spec hs.graph)
    hi.plane hi.hp hH (fun he=>hne (hn (hf s) (hf i) he))
  obtain⟨B₀,hB,hZ⟩:=axis_split f D i hi.hp.prime hd
  change Z₀ i*Q∈net.V j at hQ
  change Z₀ i=B₀*D (f i)^used f i at hZ
  have hvq:Z₀ i*Q≠0:=mul_ne_zero
   (Finset.prod_ne_zero_iff.mpr (fun s _=>(hc (f s) (hf s)).plane.prime.ne_zero))
   (by rintro rfl;exact hnd (dvd_zero _))
  rw[hZ,mul_assoc] at hQ hvq
  have hv':=Law.axis_rigid_add hr hi.plane ss.weights hi.hp (used f i)
   (axis_small ss hQ) hnd hB
  exact axis_level ss hi.hp hi.time (used f i) le_rfl hj hlev hQ hvq hv'
 have hs':=sum_le_sum (s:=range k) (fun i _=>hstep i)
 rw[←Finset.mul_sum] at hs'
 have ht:=sum_backward d 0 k
 simp only[zero_add,hk,sub_zero] at ht
 rw[ht,show d 0=(finrank Ω (net.V j):ℚ) by unfold d;rw[hz]] at hs'
 exact hcost.trans hs'
private theorem axis_empty(x y a b:ℕ→ℕ)(h:∀i,0<y i)
  (n:ℕ)(hn:28893≤n)(j:ℕ):
  axisMass (axisTray x y a b) n j=0:=by
 apply grid_zero_at
 right;left
 have hy:n≤ ∑r∈range n,y r:=by
  simpa using (sum_le_sum (s:=range n) (f:=fun _=>1) (g:=y) (fun r _=>h r))
 change 28893≤(∑r∈range n,y r)*1+2*j
 omega
private theorem axis_sum(ss:WindowSurvey net G C E tab)
  (hc:∀a∈I,AxisAt net C (A a) (D a) (t a))
  (hn:Set.InjOn A I)
  (f:ℕ→α)(hf:∀k,f k∈I)
  {T B:ℚ}(ht:0≤T)(hb:0<B)
  (hs:∀i,t (f i)+(used f i:ℚ)/88024 ≤
   T+(∑j∈range i,(w (f j):ℚ))/(88024*B)):
  let x:=fun k=>planeX (D (f k))
  let y:=fun k=>planeY (D (f k))
  let a:=fun k=>planeA (D (f k))
  let b:=fun k=>planeB (D (f k))
  let q:=axisTray x y a b
  let W:=fun i j:ℕ=>tab.scale*(T+((∑k∈range i,(w (f k):ℚ))/(88024*B)+(j:ℚ)/88024))
  (∀j,axisMass q 28893 j=0)∧Dual.val M*tab.scale*axisCap≤ mean (axisMass q) W 28893:=by
 intro x y a b q W
 have hu:Units q:=fun _=>⟨rfl,rfl⟩
 have he (i:ℕ):Next (D (f i)) q i:=
  axis_next (x:=x) (y:=y) (a:=a) (b:=b) (i:=i)
   (hc (f i) (hf i)).plane rfl rfl rfl rfl
 have hg:=axis_grid hu (fun i=>⟨_,(hc (f i) (hf i)).plane.prime.ne_zero,he i⟩)
 have h0:∀j,axisMass q 28893 j=0:=
  axis_empty x y a b (fun r=>(hc (f r) (hf r)).pos) 28893 le_rfl
 refine⟨h0,?_⟩
 have hw (i:ℕ):Monotone (W i):=by
  intro j k hj
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
   (add_le_add le_rfl (div_le_div_of_nonneg_right (Nat.cast_le.mpr hj) (by norm_num)))) tab.pos.le
 have ho (i j:ℕ):tab.scale*(t (f i)+(used f i:ℚ)/88024+(j:ℚ)/88024)≤W i j:=by
  unfold W
  rw[←add_assoc T]
  exact mul_le_mul_of_nonneg_left (add_le_add (hs i) le_rfl) tab.pos.le
 have raw (i:ℕ) (hi:i∈range tab.n):=
  axis_layer ss hc hn f hf hu he hw ho (h0 0) (fun _=>axis_initial ss x y a b)
   hg i (mem_range.mp hi)
 apply(mul_le_mul_of_nonneg_right tab.total (show 0≤axisCap by norm_num)).trans
 rw[Finset.sum_mul]
 apply(sum_le_sum raw).trans
 exact axis_payments hg (fun _ _ _=>
  mul_nonneg tab.pos.le (add_nonneg ht (by positivity)))
def axisWidth(F:R):ℕ:=27*planeX F+124*planeY F
theorem axis_linear(ss:WindowSurvey net G C E tab)
  (hc:∀a∈I,AxisAt net C (A a) (D a) (t a))
  (hn:Set.InjOn A I)
  (hw:0 < ∑u∈I,(axisWidth (D u):ℚ)):
  ((M:ℚ)-5469532)/100000000-1489907/88024/(∑u∈I,(axisWidth (D u):ℚ)) ≤
   Iris71.mean I (fun u=>(axisWidth (D u):ℚ)) t:=by
 let w:=fun a=>axisWidth (D a)
 let B:= ∑u∈I,(w u:ℚ)
 let T:=Iris71.mean I (fun u=>(w u:ℚ)) t
 obtain⟨f,hf,hstep⟩:=axis_greedy I w t hw
 have ht:0≤T:=
  Iris71.le_mean (fun _ _=>Nat.cast_nonneg _) (fun a h=>
   (show 0≤age net C (A a) by unfold age Atlas71.Physical.factor;positivity).trans
   (hc a h).time) hw
 obtain⟨h0,hm⟩:=axis_sum ss hc hn f hf (w:=w) ht hw hstep
 let x:=fun k=>planeX (D (f k))
 let y:=fun k=>planeY (D (f k))
 let a:=fun k=>planeA (D (f k))
 let b:=fun k=>planeB (D (f k))
 exact axis_payment_any x y a b (fun i=>w (f i)) 28893 M T tab.scale B 1489907
  tab.pos ht hw (nf2a x y a b 28893) h0 hm
theorem axis_single(ss:WindowSurvey net G C E tab)
  (l:PlaneLaw P F 1)(hp:Parent P true)(gr:InGraph P F H)
  (hy:0<planeY F):
  ((M:ℚ)-5469532)/100000000-1489907/88024/((27*planeX F+124*planeY F:ℕ):ℚ) ≤
   age net C P:=by
 have hw:0<(axisWidth F:ℚ):=by
  exact Nat.cast_pos.mpr (by unfold axisWidth;omega)
 have hc:∀a∈({P}:Finset (Ideal R)),
   AxisAt net C (id a) F (age net C a):=by
  intro a ha
  obtain rfl:=mem_singleton.mp ha
  exact⟨hp,l,⟨H,gr⟩,hy,le_rfl⟩
 have h:=axis_linear (A:=id) (D:=fun _=>F) (t:=age net C) ss hc
  (fun _ _ _ _ h=>h) (by simpa using hw)
 rw[sum_singleton,Iris71.mean,sum_singleton,sum_singleton,
   mul_comm (axisWidth F:ℚ),mul_div_cancel_right₀ _ hw.ne'] at h
 exact h
def axisWidthB(F:R):ℕ:=27*planeX F+124*planeY F+7*planeB F
theorem axis_linearB(ss:WindowSurvey net G C E tab)
  (hc:∀a∈I,AxisAt net C (A a) (D a) (t a))
  (hn:Set.InjOn A I)
  (hw:0 < ∑u∈I,(axisWidthB (D u):ℚ)):
  ((M:ℚ)-5469532)/100000000-1579715/88024/(∑u∈I,(axisWidthB (D u):ℚ)) ≤
   Iris71.mean I (fun u=>(axisWidthB (D u):ℚ)) t:=by
 let w:=fun a=>axisWidthB (D a)
 let B:= ∑u∈I,(w u:ℚ)
 let T:=Iris71.mean I (fun u=>(w u:ℚ)) t
 obtain⟨f,hf,hstep⟩:=axis_greedy I w t hw
 have ht:0≤T:=
  Iris71.le_mean (fun _ _=>Nat.cast_nonneg _) (fun a h=>
   (show 0≤age net C (A a) by unfold age Atlas71.Physical.factor;positivity).trans
   (hc a h).time) hw
 obtain⟨h0,hm⟩:=axis_sum ss hc hn f hf (w:=w) ht hw hstep
 let x:=fun k=>planeX (D (f k))
 let y:=fun k=>planeY (D (f k))
 let a:=fun k=>planeA (D (f k))
 let b:=fun k=>planeB (D (f k))
 exact axis_payment_any x y a b (fun i=>w (f i)) 28893 M T tab.scale B 1579715
  tab.pos ht hw (axis_horizontalB x y a b 28893) h0 hm
theorem axis_singleB(ss:WindowSurvey net G C E tab)
  (l:PlaneLaw P F 1)(hp:Parent P true)(gr:InGraph P F H)
  (hy:0<planeY F):
  ((M:ℚ)-5469532)/100000000-1579715/88024/((27*planeX F+124*planeY F+7*planeB F:ℕ):ℚ) ≤
   age net C P:=by
 have hw:0<(axisWidthB F:ℚ):=by
  exact Nat.cast_pos.mpr (by unfold axisWidthB;omega)
 have hc:∀a∈({P}:Finset (Ideal R)),
   AxisAt net C (id a) F (age net C a):=by
  intro a ha
  obtain rfl:=mem_singleton.mp ha
  exact⟨hp,l,⟨H,gr⟩,hy,le_rfl⟩
 have h:=axis_linearB (A:=id) (D:=fun _=>F) (t:=age net C) ss hc
  (fun _ _ _ _ h=>h) (by simpa using hw)
 rw[sum_singleton,Iris71.mean,sum_singleton,sum_singleton,
   mul_comm (axisWidthB F:ℚ),mul_div_cancel_right₀ _ hw.ne'] at h
 exact h
end Iris71.Geo.Radial.Sea
end
end
