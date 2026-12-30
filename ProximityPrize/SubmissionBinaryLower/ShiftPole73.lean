import ProximityPrize.SubmissionBinaryLower.Root67
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2700000
set_option maxRecDepth 5500
namespace ProximityPrize.SubmissionBinaryLower.ucG.uxY
open ucw uk4
open Polynomial hiding leval
open scoped Classical BigOperators
noncomputable section
variable {F R:Type} [Field F] [CommRing R] [Algebra F R]
lemma uDGo (x y:R)(e:Red F x y 64 5 (x^64))(f:Red F x y 121 5 (y^8))(d:∀M:Submodule F R,(∀i:ℕ,x^i∈M)→⊤<=M)(g:64*8=Module.finrank F R):LinearIndependent F (xy x y 64 8):=by
 let V:=Submodule.span F (Set.range (xy x y 64 8))
 have c (n:ℕ) (i j:ℕ) (eq:2*i+31*j=n):x^i*y^j∈V:=by
  induction n using Nat.strong_induction_on generalizing i j with
  | ind n ih =>
   by_cases u:64<= i
   .obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le u
    have h:=e (V.comap (LinearMap.mulRight F (x^i*y^j)));rw[pow_add,mul_assoc];apply h
    .intro a ha
     change x^a*(x^i*y^j)∈V;rw[<-mul_assoc,<-pow_add];apply ih _ _ _ _ rfl;omega
    .intro b hb
     change y^b*(x^i*y^j)∈V;rw[mul_left_comm,<-pow_add];apply ih _ _ _ _ rfl;omega
   by_cases v:8<=j
   .obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le v
    have h:=f (V.comap (LinearMap.mulRight F (x^i*y^j)));rw[pow_add,mul_left_comm];apply h
    .intro a ha
     change x^a*(x^i*y^j)∈V;rw[<-mul_assoc,<-pow_add];apply ih _ _ _ _ rfl;omega
    .intro b hb
     change y^b*(x^i*y^j)∈V;rw[mul_left_comm,<-pow_add];apply ih _ _ _ _ rfl;omega
   exact Submodule.subset_span ⟨(⟨i,by omega⟩,⟨j,by omega⟩),rfl⟩
 apply linearIndependent_of_top_le_span_of_card_eq_finrank
 .apply d
  intro i;simpa using c _ i 0 rfl
 .simpa using g
section
variable [CharP R 2](η:BF64 →+* F)
private theorem short (M:Submodule F R) (y:R) (hy:∀i:ℕ,i<5->(i=3->False)->y^i∈M)
  (cs:List BF64) (i:ℕ) (h:i+cs.length<=3):
  leval ((algebraMap F R).comp η) cs (y^(2^i))∈M:=by
 induction cs generalizing i with
 | nil=>exact M.zero_mem
 | cons c cs ih=>
  rw[List.length_cons] at h
  rw[leval,<-pow_mul,<-pow_succ]
  refine M.add_mem ?_ (ih _ (by omega))
  have lt:2^i<5:=by
   have g:2^i<=(2:ℕ)^2:=Nat.pow_le_pow_right (by decide) (by omega)
   omega
  simpa only [Algebra.smul_def,RingHom.comp_apply] using M.smul_mem (η c) (hy _ lt (by have ii:i<=2:=by omega
                                                                                       interval_cases i <;> decide))
lemma narrow {b:List BF64}(a:Certificate 6 3 b)(x:R)(α:F)(e:x^(2^(6+3))=algebraMap F R α) :
  let y:=leval ((algebraMap F R).comp η) b x
  (∀M:Submodule F R,(∀i:ℕ,i<64->x^i∈M)->(∀j:ℕ,j<5->(j=3->False)->y^j∈M)-> (x^(2^6))∈M)/\(∀M:Submodule F R,(∀i:ℕ,i<64->x^i∈M)->(∀j:ℕ,j<5->(j=3->False)->y^j∈M)-> (y^(2^3))∈M):=by
 intro y
 have c (M:Submodule F R) (hx:∀i:ℕ,i<2^6->x^i∈M) (hy:∀j:ℕ,j<5->(j=3->False)->y^j∈M)
   (q cs:List BF64) (cl:cs.length<=3) (cc:clean 6 (6+3) 0 (plus q (mix cs b))) :
   leval ((algebraMap F R).comp η) q x∈M:=by
  have d (i:ℕ) (hi:6+3<= i):x^(2^i)∈M:=by
   obtain ⟨v,rfl⟩:=Nat.exists_eq_add_of_le hi;rw[pow_add,pow_mul,e,<-map_pow]
   simpa only [Algebra.smul_def,pow_zero,mul_one] using
    M.smul_mem (α^(2^v)) (hx 0 (by positivity))
  have v:=small_val η M x hx d _ 0 cc;have u:=short η M y hy cs 0 (by simpa using cl)
  simp only[pow_zero,pow_one,lplus,mix_val] at v u;simpa only [y,add_sub_cancel_right] using M.sub_mem v u
 constructor
 .intro M hx hy
  have w:=c M hx hy _ _ a.cl a.cu;simpa [lshift,leval] using w
 .intro M hx hy
  have w:=c M hx hy _ _ a.dl a.du;simpa only [lshift,y] using w
end
variable [CharP F 2]
private lemma evalspan (q:F[X])(M:Submodule F (AdjoinRoot q))(t:F[X])(k:ℕ)(b:t.natDegree<k)(a:∀i:ℕ,i<k->(AdjoinRoot.root q)^i∈M):
 AdjoinRoot.mk q t∈M:=by
 rw[as_sum_range_C_mul_X_pow t,map_sum];apply M.sum_mem;intro i hi;rw[map_mul,AdjoinRoot.mk_C,map_pow,AdjoinRoot.mk_X];have c:=Finset.mem_range.mp hi;simpa only[Algebra.smul_def,AdjoinRoot.algebraMap_eq] using M.smul_mem (t.coeff i) (a i (by omega))
lemma uBUz [CharP F 2](η:BF64 →+* F)  {c:List BF64}(j:Certificate 6 3 c)(T:F[X])(g:T.natDegree<=15)(α:F):
  let q:F[X]:=(Polynomial.X-C α)^(2^(6+3))
  LinearIndependent F (xy (AdjoinRoot.root q) (AdjoinRoot.mk q (linear η c+T)) (2^6) (2^3)):=by
 intro q;have deg:q.natDegree=2^(6+3):=by unfold q;rw[natDegree_pow,natDegree_X_sub_C,mul_one]
 have k:q.degree≠0:=fun z=>by
  have v:q.natDegree=0:=by rw[natDegree,z];rfl
  rw[deg] at v;exact (by positivity:0<(2:ℕ)^(6+3)).ne' v
 haveI:CharP (AdjoinRoot q) 2:=charP_of_injective_ringHom (AdjoinRoot.coe_injective k) 2
 have m:(AdjoinRoot.root q)^(2^(6+3))=algebraMap F (AdjoinRoot q) (α^(2^(6+3))):=by
  have u:=AdjoinRoot.mk_self (f:=q);change AdjoinRoot.mk q ((Polynomial.X-C α)^(2^(6+3)))=0 at u;rw[map_pow,map_sub,AdjoinRoot.mk_X,AdjoinRoot.mk_C,sub_pow_char_pow,sub_eq_zero] at u;rw[map_pow];exact u
 have eq:AdjoinRoot.mk q (linear η c)=leval ((algebraMap F (AdjoinRoot q)).comp η) c (AdjoinRoot.root q):=by
  rw[<-AdjoinRoot.aeval_eq,aeval_def,u0T]
 have s:=narrow η j _ _ m;rw[<-eq] at s;let x:=AdjoinRoot.root q;let y:=AdjoinRoot.mk q (linear η c);let u:=AdjoinRoot.mk q T
 have pow (M:Submodule F (AdjoinRoot q)) (hx:∀i:ℕ,i<64->x^i∈M)
   (hy:∀i:ℕ,i<5->(y+u)^i∈M):
   ∀i:ℕ,i<5-> (i=3 -> False) -> y^i∈M:=by
  have e (r:ℕ) (hr:2^r<=4):y^(2^r)∈M:=by
   have a:=hy (2^r) (by omega)
   rw[add_pow_char_pow _ _ 2] at a
   have b:u^(2^r)∈M:=by
    unfold u;rw[<-map_pow]
    apply evalspan q M _ 64 _ hx;rw[natDegree_pow];exact lt_of_le_of_lt (Nat.mul_le_mul hr g) (by decide)
   simpa using M.sub_mem a b
  intro i hi ne;have n:i≠3:=ne;have d:i=0 \/ i=1 \/ i=2 \/ i=4:=by omega
  rcases d with rfl|rfl|rfl|rfl
  .simpa using hy 0 (by decide)
  .exact e 0 (by decide)
  .exact e 1 (by decide)
  .exact e 2 (by decide)
 rw[map_add];apply uDGo
 .intro M hx hy
  apply s.1 M hx;exact pow M hx hy
 .intro M hx hy
  change (y+u)^(2^3)∈M;rw[add_pow_char_pow _ _ 2];have h:∀i:ℕ,i<64->x^i∈M:=fun i hi=>hx i (by omega)
  refine M.add_mem (s.2 M h (pow M h hy)) ?_;unfold u;rw[<-map_pow]
  apply evalspan q M _ 121 _ hx;rw[natDegree_pow];exact lt_of_le_of_lt (Nat.mul_le_mul_left _ g) (by decide)
 .intro M gen u _
  obtain ⟨p,rfl⟩:=AdjoinRoot.mk_surjective u;rw[as_sum_range_C_mul_X_pow p,map_sum];apply M.sum_mem;intro i _;rw[map_mul,AdjoinRoot.mk_C,map_pow,AdjoinRoot.mk_X];simpa only [Algebra.smul_def,AdjoinRoot.algebraMap_eq] using M.smul_mem (p.coeff i) (gen i)
 .have l:q≠0:=by intro z;rw[z,natDegree_zero] at deg;exact (by positivity:0<(2:ℕ)^(6+3)).ne deg
  rw[(AdjoinRoot.powerBasis l).finrank,AdjoinRoot.powerBasis_dim,deg,pow_add];decide
lemma uCOF [CharP F 2](η:BF64 →+* F)  {a b:ℕ}(p:a=6)(r:b=3) {d:List BF64}(f:Certificate 6 3 d)(T:F[X])(n:T.natDegree<=15) {e:F[X]}(o:0<e.natDegree)(c:Fin (2^a) × Fin (2^b) -> F)(l:e^(2^(a+b)) ∣ ∑ i,C (c i)*xy Polynomial.X (linear η d+T) (2^a) (2^b) i) :
  ∀i,c i=0:=by
 let L:=AlgebraicClosure F;let σ:=algebraMap F L
 have k:(e.map σ).degree≠0:=by
  intro z;have h:(e.map σ).natDegree=0:=by rw[natDegree,z];rfl
  rw[natDegree_map] at h;omega
 obtain ⟨α,ar⟩:=IsAlgClosed.exists_root (e.map σ) k;let q:L[X]:=(Polynomial.X-C α)^(2^(a+b));let φ:F[X]→+*L[X]:=mapRingHom σ;let ψ:L[X]→+*AdjoinRoot q:=AdjoinRoot.mk q
 have j:q∣φ (∑ i,C (c i)*xy Polynomial.X (linear η d+T) (2^a) (2^b) i):=by
  refine dvd_trans ?_ (map_dvd φ l);rw[map_pow];exact pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr ar) _
 have z:=AdjoinRoot.mk_eq_zero.mpr j
 have m:φ (linear η d)=linear (σ.comp η) d:=by
  unfold linear;rw[leval_map]
  have g:φ.comp (C.comp η)=C.comp (σ.comp η):=by
   ext t;simp[φ]
  rw[g];simp[φ]
 have eq:∑ i,σ (c i) • xy (AdjoinRoot.root q) (ψ (linear (σ.comp η) d+T.map σ)) (2^a) (2^b) i=0:=by
  rw[map_sum,map_sum] at z;refine Eq.trans (Finset.sum_congr rfl ?_) z;intro i _;unfold xy;simp only[Algebra.smul_def,map_mul,map_pow,map_add,m];simp[φ,ψ,AdjoinRoot.algebraMap_eq]
 subst a b;intro i
 exact σ.injective ((Fintype.linearIndependent_iff.mp (uBUz (σ.comp η) f (T.map σ) (by rw[natDegree_map];exact n) α)
  (fun i=>σ (c i)) eq i).trans (map_zero σ).symm)
variable {S:Source F} {D:ℕ} {l p:F[X]}
lemma offsetCut (η:BF64 →+* F) {a b:ℕ} {o:List BF64}(ha:a=6)(hb:b=3)(y:Certificate 6 3 o)(T:F[X])(ht:T.natDegree<=15)(f:Frame S (2^(a+b)) D (linear η o) l p)(hd:(linear η o+T).natDegree=D)(ep:0<S.e.natDegree)(m k c n r M:ℕ)(em:2^b=m+1)(ek:2^a=k+1)(e0:Packed S 1 0 c 1)(e1:Packed S 1 0 c (linear η o+T))(ad:0<r)(ae:r<=2^(a+b))(aa:k+m*D+n*S.U.natDegree<(M+1)*r)(x:(m*c+k+1)*r<(n+1)*((k+1)*(m+1))):Cut S M:=by
 let h:=linear η o+T;obtain ⟨_,_,pu,pv⟩:=f.pack (le_refl _);have dv:(S.e^S.ℓ).natDegree<=S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega
 let I:=Fin (2^a) × Fin (2^b);let v:=S.e^S.ℓ;let R (z:Fin (n+1) × I):=xy Polynomial.X h (2^a) (2^b) z.2*S.U^z.1.val*v^(n-z.1.val)
 have pk (z:Fin (n+1) × I):Packed S m (n*S.ℓ) (m*c+k) (R z):=by
  have q:z.2.1.val<=k:=by have:=z.2.1.isLt;omega
  have s:z.2.2.val<=m:=by have:=z.2.2.isLt;omega
  have p1:Packed S m 0 (m*c) (h^z.2.2.val):=by
   have u:=(e0.pow (m-z.2.2.val)).mul (e1.pow z.2.2.val)
   rw[one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
    <-add_mul,Nat.sub_add_cancel s] at u
   exact u
  have p2:Packed S m 0 (m*c+k) (xy Polynomial.X h (2^a) (2^b) z.2):=by
   rw[xy,mul_comm (Polynomial.X^z.2.1.val)];exact (p1.shift z.2.1.val).raise (Nat.add_le_add_left q _)
  have u:=(p2.mul (pu.pow z.1.val)).mul (pv.pow (n-z.1.val));simp only[mul_zero,add_zero,zero_add] at u;rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)] at u
  exact u
 have top (z:Fin (n+1) × I):(R z).natDegree<=k+m*D+n*S.U.natDegree:=by
  have q:z.2.1.val<=k:=by have:=z.2.1.isLt;omega
  have s:z.2.2.val<=m:=by have:=z.2.2.isLt;omega
  apply natDegree_mul_le.trans;apply (Nat.add_le_add natDegree_mul_le le_rfl).trans;rw[add_assoc];refine Nat.add_le_add ?_ ?_
  .apply natDegree_mul_le.trans
   rw[natDegree_X_pow,natDegree_pow,show h.natDegree=D from hd];exact Nat.add_le_add q (Nat.mul_le_mul_right D s)
  .rw[natDegree_pow,natDegree_pow]
   apply le_trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ dv));rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)]
 have ac (w:Fin (n+1) × I->F) (ne:w≠0) :(∑ z,C (w z)*R z)≠0:=by
  let W (j:Fin (n+1)):=∑i:I,C (w (j,i))*xy Polynomial.X h (2^a) (2^b) i
  have t (j:Fin (n+1)) (e:v∣W j):∀i,w (j,i)=0:=by
   unfold v at e;rw[f.len] at e;exact uCOF η ha hb y T ht ep (fun i=>w (j,i)) e
  have ab (j) (d:v∣W j):W j=0:=by
   unfold W;simp only[t j d,map_zero,zero_mul,Finset.sum_const_zero]
  intro zero
  have u:(∑j:Fin (n+1),W j*S.U^j.val*v^(n-j.val))=0:=by
   rw[<-zero,Fintype.sum_prod_type];apply Finset.sum_congr rfl;intro j _;unfold W;rw[Finset.sum_mul,Finset.sum_mul];apply Finset.sum_congr rfl;intro i _;simp only[R,mul_assoc]
  have z:=layers (pow_ne_zero S.ℓ f.en) f.redU.symm n W ab u;apply ne;funext ⟨j,i⟩;exact t j (by rw[z];exact dvd_zero _) i
 have nc:(m*c+k+1)*r<Fintype.card (Fin (n+1) × I):=by
  simpa only [I,Fintype.card_prod,Fintype.card_fin,ek,em] using x
 obtain ⟨g,gn,dg,w⟩:=interpolateWith S R m (n*S.ℓ) (m*c+k) r _ pk top ac (by rwa [f.len]) nc
 exact ⟨r,ad,g,gn,dg.trans_lt aa,w⟩
