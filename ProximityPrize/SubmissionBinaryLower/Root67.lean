import ProximityPrize.SubmissionBinaryLower.JGrid53
set_option Elab.async false

set_option linter.all false

section UnitJLinear53
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 4500
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] {S:Source F} {P D:ℕ} {h l p:F[X]}
private theorem outer53 {m:ℕ} (hn:h≠0) (v:Fin (m+1)→F[X])
  (cap:∀i,(v i).natDegree<h.natDegree) (z:(∑ i,h^i.val*v i)=0):∀i,v i=0:=by
 intro i
 by_contra hi
 have ne:(Finset.univ.filter (fun j=> v j≠0)).Nonempty:=
  ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
 obtain ⟨j,hj,mx⟩:=Finset.exists_max_image _ (fun t=>t.val) ne
 have nz:=(Finset.mem_filter.mp hj).2
 have dn:=natDegree_mul (pow_ne_zero j.val hn) nz
 rw[natDegree_pow] at dn
 have e:=congrArg (fun q:F[X]=>q.coeff (h^j.val*v j).natDegree) z
 rw[finsetSum_coeff,coeff_zero,Finset.sum_eq_single j] at e
 ·exact (leadingCoeff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hn) nz)) (by
   rwa [coeff_natDegree] at e)
 ·intro k _ kj
  by_cases zk:v k=0
  ·rw[zk,mul_zero,coeff_zero]
  have le:=mx k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,zk⟩)
  have lt:k.val+1≤j.val:=by have ne':k.val≠j.val:=fun t=> kj (Fin.ext t);omega
  have t:=Nat.mul_le_mul_right h.natDegree lt
  rw[add_mul,one_mul] at t
  apply coeff_eq_zero_of_natDegree_lt
  apply natDegree_mul_le.trans_lt
  rw[natDegree_pow,dn]
  have:=cap k
  omega
 ·simp
private def rect53 (h u v:F[X]) (m k:ℕ) (i:Fin (m+1) × Bool × Fin (k+1)):F[X] :=
 h^i.1.val*pick u v i.2.1*Polynomial.X^i.2.2.val
private theorem independent53 {u v:F[X]} (m k:ℕ) (hn:h≠0) (un:u≠0)
  (uc:IsCoprime u v) (dv:v.natDegree≤u.natDegree)
  (dk:k<u.natDegree) (du:u.natDegree+k<h.natDegree)
  (w:Fin (m+1) × Bool × Fin (k+1) → F) (ne:w≠0) :
  (∑ i,C (w i)*rect53 h u v m k i)≠0:=by
 let r (i:Fin (m+1)) (j:Bool):=row (fun t=>w (i,j,t))
 let q (i:Fin (m+1)):=∑ j,pick u v j*r i j
 have top (i):(q i).natDegree<h.natDegree:=by
  apply lt_of_le_of_lt _ du
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact natDegree_mul_le.trans (Nat.add_le_add
   (by unfold pick;split;exact le_rfl;exact dv) (row_deg _))
 have eq:(∑ i,C (w i)*rect53 h u v m k i)=∑ i,h^i.val*q i:=by
  rw[Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  unfold q
  rw[Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold r row
  rw[Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  unfold rect53
  ring
 rw[eq]
 intro z
 have qz:=outer53 hn q top z
 apply ne
 funext ⟨i,j,t⟩
 exact row_zero _ (pair_zero un uc (r i) ((row_deg _).trans_lt dk) (qz i) j) t
/- When the degree of u itself exceeds the degree of the whole
   outer block, use coprimality before separating the powers of h. -/
private theorem independentRev63 {u v:F[X]} (m k:ℕ) (hn:h≠0) (un:u≠0)
  (uc:IsCoprime u v) (hk:k<h.natDegree) (hu:m*h.natDegree+k<u.natDegree)
  (w:Fin (m+1) × Bool × Fin (k+1) → F) (ne:w≠0) :
  (∑ i,C (w i)*rect53 h u v m k i)≠0:=by
 let r (i:Fin (m+1)) (j:Bool):=row (fun t=>w (i,j,t))
 let q (j:Bool):=∑ i:Fin (m+1),h^i.val*r i j
 have top (j:Bool):(q j).natDegree<u.natDegree:=by
  apply lt_of_le_of_lt _ hu
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply natDegree_mul_le.trans
  rw[natDegree_pow]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (row_deg _)
 have eq:(∑ i,C (w i)*rect53 h u v m k i)=∑ j,pick u v j*q j:=by
  unfold q
  simp only[Finset.mul_sum]
  rw[Finset.sum_comm,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw[Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  unfold r row
  rw[Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  unfold rect53
  ring
 rw[eq]
 intro z
 have qq:=pair_zero un uc q (top _) z
 apply ne
 funext ⟨i,j,t⟩
 have rr:=outer53 hn (fun i=>r i j) (fun i=>(row_deg _).trans_lt hk) (qq j)
 exact row_zero _ (rr i) t
theorem Frame.splitCut63 (f:Frame S P D h l p) (hd:h.natDegree=D) (m c k r M:ℕ)
  (cc:max S.e.natDegree p.natDegree≤c)
  (side:(k<S.U.natDegree ∧ S.U.natDegree+k<D) ∨ (k<D ∧ m*D+k<S.U.natDegree))
  (pos:0<r) (low:r≤P) (high:m*D+S.U.natDegree+k<(M+1)*r)
  (count:(m*c+k+1)*r<(m+1)*(2*(k+1))):Cut S M:=by
 have hn:h≠0:=by intro z;rw[z,natDegree_zero] at hd;rcases side with a|a<;>omega
 have e0:Packed S 1 0 c (1:F[X]):=by
  refine ⟨here S.e,(here_deg S.e).trans ((le_max_left _ _).trans cc),?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw[map_one,see_here,pow_one,pow_zero,mul_one,one_mul]
 have e1:Packed S 1 0 c h:=by
  refine ⟨here S.e*C h-here p,?_,?_⟩
  ·apply (natDegree_sub_le _ _).trans
   apply le_trans _ cc
   apply max_le_max _ (here_deg p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (here_deg S.e) (natDegree_C h).le)
  intro R _ _ σ x y nil hJ hU he
  rw[f.ej,eval₂_add,eval₂_mul] at hJ
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,see_here,see_eval]
  change S.e.eval₂ σ x*(h.eval₂ σ (x+y))=_
  rw[f.high R σ x y]
  linear_combination hJ
 obtain ⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 have dv:(S.e^S.ℓ).natDegree≤S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega
 let R:=rect53 h S.U (S.e^S.ℓ) m k
 have pk (z):Packed S m S.ℓ (m*c+k) (R z):=by
  have a:Packed S m 0 (m*c) (h^z.1.val):=by
   have q:=(e0.pow (m-z.1.val)).mul (e1.pow z.1.val)
   rw[one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
    ←add_mul,Nat.sub_add_cancel (show z.1.val≤m by omega)] at q
   exact q
  have b:Packed S 0 S.ℓ 0 (pick S.U (S.e^S.ℓ) z.2.1):=by unfold pick;split;exact pu;exact pv
  simpa [R,rect53] using ((a.mul b).shift z.2.2.val).raise
   (show m*c+0+z.2.2.val≤m*c+k by omega)
 have top (z):(R z).natDegree≤m*D+S.U.natDegree+k:=by
  apply natDegree_mul_le.trans
  apply Nat.add_le_add
  ·apply natDegree_mul_le.trans
   refine Nat.add_le_add ?_ (by unfold pick;split;exact le_rfl;exact dv)
   rw[natDegree_pow,hd]
   exact Nat.mul_le_mul_right D (by omega)
  rw[natDegree_X_pow];omega
 have nc:(m*c+k+1)*r<Fintype.card (Fin (m+1) × Bool × Fin (k+1)):=by
  simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using count
 obtain ⟨g,gn,dg,w⟩:=interpolateWith S R m S.ℓ (m*c+k) r _ pk top
  (by
    rcases side with ⟨dk,du⟩|⟨dk,du⟩
    ·exact independent53 m k hn f.un f.redU dv dk (by rwa [hd])
    exact independentRev63 m k hn f.un f.redU (by rwa [hd]) (by rwa [hd])) (by rwa [f.len]) nc
 exact ⟨r,pos,g,gn,dg.trans_lt high,w⟩
theorem Frame.rectCut53 (f:Frame S P D h l p) (hd:h.natDegree=D) (m c k r M:ℕ)
  (cc:max S.e.natDegree p.natDegree≤c)
  (dk:k<S.U.natDegree) (du:S.U.natDegree+k<D)
  (pos:0<r) (low:r≤P) (high:m*D+S.U.natDegree+k<(M+1)*r)
  (count:(m*c+k+1)*r<(m+1)*(2*(k+1))):Cut S M:=by
 exact f.splitCut63 hd m c k r M cc (.inl ⟨dk,du⟩) pos low high count
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
end
section
set_option maxHeartbeats 2600000
set_option maxRecDepth 5100
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open B6444Field
open Polynomial hiding leval
open scoped Classical BigOperators
noncomputable section
namespace Pole53
variable {F R:Type} [Field F] [CommRing R] [Algebra F R]
def Red (F:Type) [Field F] {R:Type} [CommRing R] [Algebra F R] (x y:R) (k m:ℕ) (z:R):Prop:=
 ∀ M:Submodule F R,(∀i:ℕ,i<k→x^i∈M) → (∀j:ℕ,j<m→y^j∈M) → z∈M
def xy (x y:R) (k m:ℕ) (i:Fin k × Fin m):=x^i.1.val*y^i.2.val
theorem rectangular {k m:ℕ} (x y:R) (kp:0<k) (mp:0<m)
  (rx:Red F x y k m (x^k)) (ry:Red F x y k m (y^m))
  (gen:∀M:Submodule F R,(∀i:ℕ,x^i∈M)→⊤≤M)
  (sz:k*m=Module.finrank F R):LinearIndependent F (xy x y k m):=by
 let V:=Submodule.span F (Set.range (xy x y k m))
 have aux (n:ℕ) (i j:ℕ) (eq:i*m+j*k=n):x^i*y^j∈V:=by
  induction n using Nat.strong_induction_on generalizing i j with
  | ind n ih =>
   by_cases u:k≤ i
   ·obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le u
    have h:=rx (V.comap (LinearMap.mulRight F (x^i*y^j)))
    rw[pow_add,mul_assoc]
    apply h
    ·intro a ha
     change x^a*(x^i*y^j)∈V
     rw[←mul_assoc,←pow_add]
     apply ih _ _ _ _ rfl
     rw[add_mul] at eq ⊢
     have:=Nat.mul_lt_mul_of_pos_right ha mp
     omega
    ·intro b hb
     change y^b*(x^i*y^j)∈V
     rw[mul_left_comm,←pow_add]
     apply ih _ _ _ _ rfl
     rw[add_mul,mul_comm k m] at eq
     rw[add_mul]
     have:=Nat.mul_lt_mul_of_pos_right hb kp
     omega
   by_cases v:m≤j
   ·obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le v
    have h:=ry (V.comap (LinearMap.mulRight F (x^i*y^j)))
    rw[pow_add,mul_left_comm]
    apply h
    ·intro a ha
     change x^a*(x^i*y^j)∈V
     rw[←mul_assoc,←pow_add]
     apply ih _ _ _ _ rfl
     rw[add_mul,mul_comm m k] at eq
     rw[add_mul]
     have:=Nat.mul_lt_mul_of_pos_right ha mp
     omega
    ·intro b hb
     change y^b*(x^i*y^j)∈V
     rw[mul_left_comm,←pow_add]
     apply ih _ _ _ _ rfl
     rw[add_mul] at eq ⊢
     have:=Nat.mul_lt_mul_of_pos_right hb kp
     omega
   exact Submodule.subset_span ⟨(⟨i,by omega⟩,⟨j,by omega⟩),rfl⟩
 apply linearIndependent_of_top_le_span_of_card_eq_finrank
 ·apply gen
  intro i
  simpa using aux _ i 0 rfl
 ·simpa using sz
def mix:List BF64 → List BF64 → List BF64
 | [],_ => []
 | c::cs,hs => plus (scale c hs) (mix cs (sq hs))
def clean (a b:ℕ):ℕ → List BF64 → Bool
 | _,[] => true
 | i,c::cs => (decide (i<a∨b≤ i∨c=0)) && clean a b (i+1) cs
section
variable [CharP R 2] (η:BF64 →+* F)
theorem mix_val (η:BF64 →+* R) (x:R) (cs hs:List BF64) :
  leval η (mix cs hs) x=leval η cs (leval η hs x):=by
 induction cs generalizing hs with
 | nil=>rfl
 | cons c cs ih=>rw[mix,lplus,lscale,ih,lsq,leval]
theorem small_val {a t:ℕ} (M:Submodule F R) (x:R) (hx:∀i:ℕ,i<2^a→x^i∈M)
  (high:∀i:ℕ,t≤ i→x^(2^i)∈M) (cs:List BF64) (i:ℕ) (h:clean a t i cs):
  leval ((algebraMap F R).comp η) cs (x^(2^i))∈M:=by
 induction cs generalizing i with
 | nil=>exact M.zero_mem
 | cons c cs ih=>
  simp only[clean,Bool.and_eq_true,decide_eq_true_eq] at h
  rw[leval,←pow_mul,←pow_succ]
  refine M.add_mem ?_ (ih _ h.2)
  rcases h.1 with hl|hh|rfl
  ·simpa only [Algebra.smul_def,RingHom.comp_apply] using M.smul_mem (η c)
    (hx _ (Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) hl))
  ·simpa only [Algebra.smul_def,RingHom.comp_apply] using M.smul_mem (η c) (high _ hh)
  ·rw[map_zero,zero_mul];exact M.zero_mem
theorem small_list {b:ℕ} (M:Submodule F R) (y:R) (hy:∀i:ℕ,i<2^b→y^i∈M)
  (cs:List BF64) (i:ℕ) (h:i+cs.length≤b):
  leval ((algebraMap F R).comp η) cs (y^(2^i))∈M:=by
 induction cs generalizing i with
 | nil=>exact M.zero_mem
 | cons c cs ih=>
  rw[List.length_cons] at h
  rw[leval,←pow_mul,←pow_succ]
  refine M.add_mem ?_ (ih _ (by omega))
  simpa only [Algebra.smul_def,RingHom.comp_apply] using M.smul_mem (η c)
   (hy _ (Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) (show i<b by omega)))
structure Certificate (a b:ℕ) (hs:List BF64) where
 cs:List BF64
 ds:List BF64
 cl:cs.length≤b
 dl:ds.length≤b
 cu:clean a (a+b) 0 (plus (shift a [1]) (mix cs hs))
 du:clean a (a+b) 0 (plus (shift b hs) (mix ds hs))
theorem powers {a b:ℕ} {hs:List BF64} (cert:Certificate a b hs)
  (x:R) (α:F) (xp:x^(2^(a+b))=algebraMap F R α) :
  let y:=leval ((algebraMap F R).comp η) hs x
  Red F x y (2^a) (2^b) (x^(2^a))∧Red F x y (2^a) (2^b) (y^(2^b)):=by
 intro y
 have step (M:Submodule F R) (hx:∀i:ℕ,i<2^a→x^i∈M) (hy:∀j:ℕ,j<2^b→y^j∈M)
   (q cs:List BF64) (cl:cs.length≤b) (cc:clean a (a+b) 0 (plus q (mix cs hs))) :
   leval ((algebraMap F R).comp η) q x∈M:=by
  have high (i:ℕ) (hi:a+b≤ i):x^(2^i)∈M:=by
   obtain ⟨v,rfl⟩:=Nat.exists_eq_add_of_le hi
   rw[pow_add,pow_mul,xp,←map_pow]
   simpa only [Algebra.smul_def,pow_zero,mul_one] using
    M.smul_mem (α^(2^v)) (hx 0 (by positivity))
  have v:=small_val η M x hx high _ 0 cc
  have u:=small_list η M y hy cs 0 (by simpa using cl)
  simp only[pow_zero,pow_one,lplus,mix_val] at v u
  simpa only [y,add_sub_cancel_right] using M.sub_mem v u
 constructor
 ·intro M hx hy
  have w:=step M hx hy _ _ cert.cl cert.cu
  simpa [lshift,leval] using w
 ·intro M hx hy
  have w:=step M hx hy _ _ cert.dl cert.du
  simpa only [lshift,y] using w
end
theorem basis [CharP F 2] (η:BF64 →+* F) {a b:ℕ} {hs:List BF64}
  (cert:Certificate a b hs) (α:F):
  let q: F[X]:=(Polynomial.X-C α)^(2^(a+b))
  LinearIndependent F (xy (AdjoinRoot.root q) (AdjoinRoot.mk q (linear η hs)) (2^a) (2^b)):=by
 intro q
 have deg:q.natDegree=2^(a+b):=by unfold q;rw[natDegree_pow,natDegree_X_sub_C,mul_one]
 have hq:q.degree≠0:=fun z=>by
  have v:q.natDegree=0:=by rw[natDegree,z];rfl
  rw[deg] at v
  exact (by positivity:0<(2:ℕ)^(a+b)).ne' v
 haveI:CharP (AdjoinRoot q) 2:=charP_of_injective_ringHom (AdjoinRoot.coe_injective hq) 2
 have xp:(AdjoinRoot.root q)^(2^(a+b))=algebraMap F (AdjoinRoot q) (α^(2^(a+b))):=by
  have u:=AdjoinRoot.mk_self (f:=q)
  change AdjoinRoot.mk q ((Polynomial.X-C α)^(2^(a+b)))=0 at u
  rw[map_pow,map_sub,AdjoinRoot.mk_X,AdjoinRoot.mk_C,sub_pow_char_pow,sub_eq_zero] at u
  rw[map_pow];exact u
 have eq:AdjoinRoot.mk q (linear η hs)=leval ((algebraMap F (AdjoinRoot q)).comp η) hs (AdjoinRoot.root q):=by
  rw[←AdjoinRoot.aeval_eq,aeval_def,linear_eval]
 rw[eq]
 have s:=powers η cert _ _ xp
 apply rectangular _ _ (by positivity) (by positivity) s.1 s.2
 ·intro M gen u _
  obtain ⟨p,rfl⟩:=AdjoinRoot.mk_surjective u
  rw[as_sum_range_C_mul_X_pow p,map_sum]
  apply M.sum_mem
  intro i _
  rw[map_mul,AdjoinRoot.mk_C,map_pow,AdjoinRoot.mk_X]
  simpa only [Algebra.smul_def,AdjoinRoot.algebraMap_eq] using M.smul_mem (p.coeff i) (gen i)
 ·have qn:q≠0:=by intro z;rw[z,natDegree_zero] at deg;exact (by positivity:0<(2:ℕ)^(a+b)).ne deg
  rw[(AdjoinRoot.powerBasis qn).finrank,AdjoinRoot.powerBasis_dim,deg,pow_add]
theorem independent [CharP F 2] (η:BF64 →+* F) {a b:ℕ} {hs:List BF64}
  (cert:Certificate a b hs) {e:F[X]} (ep:0<e.natDegree)
  (c:Fin (2^a) × Fin (2^b) → F)
  (dv:e^(2^(a+b)) ∣ ∑ i,C (c i)*xy Polynomial.X (linear η hs) (2^a) (2^b) i) :
  ∀i,c i=0:=by
 let L:=AlgebraicClosure F
 let σ:=algebraMap F L
 have dp:(e.map σ).degree≠0:=by
  intro z
  have h:(e.map σ).natDegree=0:=by rw[natDegree,z];rfl
  rw[natDegree_map] at h
  omega
 obtain ⟨α,ar⟩:=IsAlgClosed.exists_root (e.map σ) dp
 let q: L[X]:=(Polynomial.X-C α)^(2^(a+b))
 let φ: F[X]→+*L[X]:=mapRingHom σ
 let ψ: L[X]→+*AdjoinRoot q:=AdjoinRoot.mk q
 have d':q∣φ (∑ i,C (c i)*xy Polynomial.X (linear η hs) (2^a) (2^b) i):=by
  refine dvd_trans ?_ (map_dvd φ dv)
  rw[map_pow]
  exact pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr ar) _
 have z:=AdjoinRoot.mk_eq_zero.mpr d'
 have hh:φ (linear η hs)=linear (σ.comp η) hs:=by
  unfold linear
  rw[leval_map]
  have cm:φ.comp (C.comp η)=C.comp (σ.comp η):=by
   ext t
   simp[φ]
  rw[cm]
  simp[φ]
 have eq:∑ i,σ (c i) • xy (AdjoinRoot.root q) (ψ (linear (σ.comp η) hs)) (2^a) (2^b) i=0:=by
  rw[map_sum,map_sum] at z
  refine Eq.trans (Finset.sum_congr rfl ?_) z
  intro i _
  unfold xy
  simp only[Algebra.smul_def,map_mul,map_pow,hh]
  simp[φ,ψ,AdjoinRoot.algebraMap_eq]
 intro i
 exact σ.injective ((Fintype.linearIndependent_iff.mp (basis (σ.comp η) cert α)
  (fun i=>σ (c i)) eq i).trans (map_zero σ).symm)
end Pole53
open Pole53
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {D:ℕ} {l p:F[X]}
theorem Frame.poleCut53 (η:BF64 →+* F) {a b:ℕ} {hs:List BF64}
  (cert:Certificate a b hs)
  (f:Frame S (2^(a+b)) D (linear η hs) l p)
  (hd:(linear η hs).natDegree=D) (ep:0<S.e.natDegree) (m k c n r M:ℕ)
  (em:2^b=m+1) (ek:2^a=k+1) (cc:max S.e.natDegree p.natDegree≤c)
  (pos:0<r) (low:r≤2^(a+b)) (high:k+m*D+n*S.U.natDegree<(M+1)*r)
  (count:(m*c+k+1)*r<(n+1)*((k+1)*(m+1))):Cut S M:=by
 let h:=linear η hs
 have e0:Packed S 1 0 c (1:F[X]):=by
  refine ⟨here S.e,(here_deg S.e).trans ((le_max_left _ _).trans cc),?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw[map_one,see_here,pow_one,pow_zero,mul_one,one_mul]
 have e1:Packed S 1 0 c h:=by
  refine ⟨here S.e*C h-here p,?_,?_⟩
  ·apply (natDegree_sub_le _ _).trans
   apply le_trans _ cc
   apply max_le_max _ (here_deg p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (here_deg S.e) (natDegree_C h).le)
  intro R _ _ σ x y nil hJ hU he
  rw[f.ej,eval₂_add,eval₂_mul] at hJ
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,see_here,see_eval]
  change S.e.eval₂ σ x*(h.eval₂ σ (x+y))=_
  unfold h;rw[f.high R σ x y]
  linear_combination hJ
 obtain ⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 have dv:(S.e^S.ℓ).natDegree≤S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega
 let I:=Fin (2^a) × Fin (2^b)
 let v:=S.e^S.ℓ
 let R (z:Fin (n+1) × I):=xy Polynomial.X h (2^a) (2^b) z.2*S.U^z.1.val*v^(n-z.1.val)
 have pk (z:Fin (n+1) × I):Packed S m (n*S.ℓ) (m*c+k) (R z):=by
  have d1:z.2.1.val≤k:=by have:=z.2.1.isLt;omega
  have d2:z.2.2.val≤m:=by have:=z.2.2.isLt;omega
  have p1:Packed S m 0 (m*c) (h^z.2.2.val):=by
   have u:=(e0.pow (m-z.2.2.val)).mul (e1.pow z.2.2.val)
   rw[one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
    ←add_mul,Nat.sub_add_cancel d2] at u
   exact u
  have p2:Packed S m 0 (m*c+k) (xy Polynomial.X h (2^a) (2^b) z.2):=by
   rw[xy,mul_comm (Polynomial.X^z.2.1.val)]
   exact (p1.shift z.2.1.val).raise (Nat.add_le_add_left d1 _)
  have u:=(p2.mul (pu.pow z.1.val)).mul (pv.pow (n-z.1.val))
  simp only[mul_zero,add_zero,zero_add] at u
  rw[←add_mul,Nat.add_sub_of_le (show z.1.val≤n by omega)] at u
  exact u
 have top (z:Fin (n+1) × I):(R z).natDegree≤k+m*D+n*S.U.natDegree:=by
  have d1:z.2.1.val≤k:=by have:=z.2.1.isLt;omega
  have d2:z.2.2.val≤m:=by have:=z.2.2.isLt;omega
  apply natDegree_mul_le.trans
  apply (Nat.add_le_add natDegree_mul_le le_rfl).trans
  rw[add_assoc]
  refine Nat.add_le_add ?_ ?_
  ·apply natDegree_mul_le.trans
   rw[natDegree_X_pow,natDegree_pow,show h.natDegree=D from hd]
   exact Nat.add_le_add d1 (Nat.mul_le_mul_right D d2)
  ·rw[natDegree_pow,natDegree_pow]
   apply le_trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ dv))
   rw[←add_mul,Nat.add_sub_of_le (show z.1.val≤n by omega)]
 have inj (w:Fin (n+1) × I→F) (ne:w≠0) :(∑ z,C (w z)*R z)≠0:=by
  let W (j:Fin (n+1)):=∑i:I,C (w (j,i))*xy Polynomial.X h (2^a) (2^b) i
  have red (j:Fin (n+1)) (e:v∣W j):∀i,w (j,i)=0:=by
   unfold v at e
   rw[f.len] at e
   exact independent η cert ep (fun i=>w (j,i)) e
  have pass (j) (d:v∣W j):W j=0:=by
   unfold W
   simp only[red j d,map_zero,zero_mul,Finset.sum_const_zero]
  intro zero
  have u:(∑j:Fin (n+1),W j*S.U^j.val*v^(n-j.val))=0:=by
   rw[←zero,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold W
   rw[Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro i _
   simp only[R,mul_assoc]
  have z:=layers (pow_ne_zero S.ℓ f.en) f.redU.symm n W pass u
  apply ne
  funext ⟨j,i⟩
  exact red j (by rw[z];exact dvd_zero _) i
 have nc:(m*c+k+1)*r<Fintype.card (Fin (n+1) × I):=by
  simpa only [I,Fintype.card_prod,Fintype.card_fin,ek,em] using count
 obtain ⟨g,gn,dg,w⟩:=interpolateWith S R m (n*S.ℓ) (m*c+k) r _ pk top inj (by rwa [f.len]) nc
 exact ⟨r,pos,g,gn,dg.trans_lt high,w⟩
namespace Pole53
set_option maxHeartbeats 4600000
private def cert61:Certificate 7 1 high6:=
 ⟨[elt 2562227299748795566],
  [elt 7162794615518869917],by decide,by decide,by decide +kernel,by decide +kernel⟩
theorem at6_9344 (η:BF64 →+* F)
  (f:Frame S 256 8192 (linear η high6) (linear η low6) p)
  (ep:0<S.e.natDegree) (lim:S.U.natDegree≤9344):
  Cut S ((8319+164*S.U.natDegree)/256):=by
 have t:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 have hd:(linear η high6).natDegree=8192:=linear_degree η high6 13 degreeCheck67high6.1 degreeCheck67high6.2
 exact Frame.poleCut53 η cert61 f hd ep 1 127 36 164 256 _
  (by decide) (by decide) (by omega) (by decide) (by decide) (by omega) (by decide)
theorem at6_10880 (η:BF64 →+* F)
  (f:Frame S 256 8192 (linear η high6) (linear η low6) p)
  (ep:0<S.e.natDegree) (lim:S.U.natDegree≤10880):
  Cut S ((8319+1*S.U.natDegree)/3):=by
 have t:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 have hd:(linear η high6).natDegree=8192:=linear_degree η high6 13 degreeCheck67high6.1 degreeCheck67high6.2
 exact Frame.poleCut53 η cert61 f hd ep 1 127 42 1 3 _
  (by decide) (by decide) (by omega) (by decide) (by decide) (by omega) (by decide)
private def cert73:Certificate 6 3 high7:=
 ⟨[elt 16521101737638755413,elt 2422357957737611825,elt 2990545450162614354],
  [elt 522772852359635064,elt 14325103950853898170,elt 11365852732186767204],by decide,by decide,by decide +kernel,by decide +kernel⟩
theorem at7_6400 (η:BF64 →+* F)
  (f:Frame S 512 4096 (linear η high7) (linear η low7) p)
  (ep:0<S.e.natDegree) (lim:S.U.natDegree≤6400):
  Cut S ((28735+148*S.U.natDegree)/512):=by
 have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 have hd:(linear η high7).natDegree=4096:=linear_degree η high7 12 degreeCheck67high7.1 degreeCheck67high7.2
 exact Frame.poleCut53 η cert73 f hd ep 7 63 12 148 512 _
  (by decide) (by decide) (by omega) (by decide) (by decide) (by omega) (by decide)
private def cert84:Certificate 6 4 high8:=
 ⟨[elt 8542211722908621158,elt 10187867019154914841,elt 11861957741012952159,elt 14513158262217778723],
  [elt 13311555161612622764,elt 11907540216788691547,elt 4127530190234881313,elt 1947129985300564261],by decide,by decide,by decide +kernel,by decide +kernel⟩
theorem at8_2560 (η:BF64 →+* F)
  (f:Frame S 1024 2048 (linear η high8) (linear η low8) p)
  (ep:0<S.e.natDegree) (lim:S.U.natDegree≤2560):
  Cut S ((30783+94*S.U.natDegree)/1024):=by
 have t:S.U.natDegree=max (1024*S.e.natDegree+512) (1024*p.natDegree):=f.top
 have hd:(linear η high8).natDegree=2048:=linear_degree η high8 11 degreeCheck67high8.1 degreeCheck67high8.2
 exact Frame.poleCut53 η cert84 f hd ep 15 63 2 94 1024 _
  (by decide) (by decide) (by omega) (by decide) (by decide) (by omega) (by decide)
theorem at8_5120 (η:BF64 →+* F)
  (f:Frame S 1024 2048 (linear η high8) (linear η low8) p)
  (ep:0<S.e.natDegree) (lim:S.U.natDegree≤5120):
  Cut S ((30783+139*S.U.natDegree)/1024):=by
 have t:S.U.natDegree=max (1024*S.e.natDegree+512) (1024*p.natDegree):=f.top
 have hd:(linear η high8).natDegree=2048:=linear_degree η high8 11 degreeCheck67high8.1 degreeCheck67high8.2
 exact Frame.poleCut53 η cert84 f hd ep 15 63 5 139 1024 _
  (by decide) (by decide) (by omega) (by decide) (by decide) (by omega) (by decide)
private def cert95:Certificate 6 5 high9:=
 ⟨[elt 3348391879536572598,elt 3678514060265569777,elt 15922918161983411569,elt 6456572746628595978,elt 6557172239744273133],
  [elt 9645992113161801127,elt 17795464645159555065,elt 11914166502144694313,elt 3464093762842752825,elt 11082509646057139594],by decide,by decide,by decide +kernel,by decide +kernel⟩
theorem at9_4096 (η:BF64 →+* F)
  (f:Frame S 2048 1024 (linear η high9) (linear η low9) p)
  (ep:0<S.e.natDegree) (lim:S.U.natDegree≤4096):
  Cut S ((31807+126*S.U.natDegree)/2048):=by
 have t:S.U.natDegree=max (2048*S.e.natDegree+1024) (2048*p.natDegree):=f.top
 have hd:(linear η high9).natDegree=1024:=linear_degree η high9 10 degreeCheck67high9.1 degreeCheck67high9.2
 exact Frame.poleCut53 η cert95 f hd ep 31 63 2 126 2048 _
  (by decide) (by decide) (by omega) (by decide) (by decide) (by omega) (by decide)
end Pole53
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
end
set_option maxHeartbeats 6500000
set_option maxRecDepth 6100
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open B6444Field
open Polynomial
open scoped Classical BigOperators
noncomputable section
namespace Affine53
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {D:ℕ} {p:F[X]}
section
variable (η:BF64 →+* F)
private def evalList (a:F):List BF64 → F
 | [] => 0
 | b::bs => η b+a*evalList a bs
private def probe (a:F) (P:F[X]):List (List BF64) → F
 | [] => 0
 | v::vs => readVec η 0 v P+a*probe a P vs
private theorem addProbe (a:F) (p q:F[X]) (W:List (List BF64)):
  probe η a (p+q) W=probe η a p W+probe η a q W:=by
 induction W with
 | nil => simp[probe]
 | cons v vs ih => rw[probe,probe,probe,ih,read_add];ring
private theorem scaleProbe (a c:F) (p:F[X]) (W:List (List BF64)):
  probe η a (C c*p) W=c*probe η a p W:=by
 induction W with
 | nil => simp[probe]
 | cons v vs ih => rw[probe,probe,ih,read_scale];ring
private theorem zeroProbe (a:F) (W:List (List BF64)):probe η a 0 W=0:=by
 induction W with
 | nil=>rfl
 | cons v vs ih=>rw[probe,ih,read_zero,mul_zero,add_zero]
private theorem pad (a:F) (xs:List BF64) (n:ℕ):
  evalList η a (List.replicate n 0 ++ xs)=a^n*evalList η a xs:=by
 induction n with
 | zero=>simp
 | succ n ih=>rw[List.replicate_succ,List.cons_append,evalList,ih,map_zero,zero_add,
   pow_succ',mul_assoc]
private theorem nils (a:F) (n:ℕ):evalList η a (List.replicate n 0)=0:=by
 simpa [evalList] using pad η a [] n
private theorem tailPad (a:F) (xs:List BF64) (n:ℕ):
  evalList η a (xs ++ List.replicate n 0)=evalList η a xs:=by
 induction xs with
 | nil=>exact nils η a n
 | cons c cs ih=>rw[List.cons_append,evalList,evalList,ih]
private theorem readMonomial (n:ℕ) (v:List BF64) (i:ℕ):
  readVec η n v (Polynomial.X^(2^(n+i)))=η (atIndex v i):=by
 induction v generalizing n i with
 | nil =>simp[readVec,atIndex]
 | cons c cs ih =>
  rw[readVec]
  cases i with
  | zero=>
   have h:readVec η (n+1) cs (Polynomial.X^(2^(n+0)))=0:=by
    rw[←read_zero η (n+1) cs]
    apply read_agree
    intro j lo hi
    have hlt:=Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) (show n+0<j by omega)
    rw[coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt (by rw[natDegree_X_pow];exact hlt)
   rw[h]
   simp[coeff_X_pow,atIndex]
  | succ i=>
   have hlt:=Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) (show n<n+i.succ by omega)
   have z:(Polynomial.X^(2^(n+i.succ)):F[X]).coeff (2^n)=0:=by
    simp[coeff_X_pow,hlt.ne,hlt.ne']
   rw[z,show n+i.succ=n+1+i by omega,ih,mul_zero,zero_add]
   simp[atIndex]
private theorem readSmall (q:F[X]) (dq:q.natDegree≤1) (v:List BF64) (i:ℕ):
  readVec η 0 v (q^(2^i))=η (atIndex v i)*q.coeff 1^(2^i):=by
 have e:q=C (q.coeff 1)*Polynomial.X+C (q.coeff 0):=by
  ext n
  rcases n with _|(_|n)
  ·simp
  ·simp
  simp[coeff_eq_zero_of_natDegree_lt (show q.natDegree<n+2 by omega)]
 have eq:q^(2^i)=C (q.coeff 1^(2^i))*Polynomial.X^(2^i)+C (q.coeff 0^(2^i)):=by
  calc
   _=(C (q.coeff 1)*Polynomial.X+C (q.coeff 0))^(2^i):=congrArg (·^(2^i)) e
   _=_:=by rw[add_pow_char_pow _ _ 2,mul_pow,map_pow,map_pow]
 have z:readVec η 0 v (C (q.coeff 0^(2^i)))=0:=by
  rw[←read_zero η 0 v]
  apply read_agree
  intro j _ _
  rw[coeff_zero]
  exact coeff_eq_zero_of_natDegree_lt (by rw[natDegree_C];positivity)
 have m:=readMonomial η 0 v i
 rw[zero_add] at m
 rw[eq,read_add,z,add_zero,read_scale,m,mul_comm]
private theorem readLarge (q:F[X]) (v:List BF64) (hv:v.length≤10) (i:ℕ):
  readVec η 0 v ((q^1024)^(2^i))=0:=by
 rw[←read_zero η 0 v]
 apply read_agree
 intro j lo hi
 have sw:(q^1024)^(2^i)=(q^(2^i))^(2^10):=by
  rw[←pow_mul,←pow_mul,Nat.mul_comm 1024];rfl
 rw[sw,coeff_zero]
 by_contra ne
 obtain ⟨r,hr,_⟩:=support_pow _ _ _ ne
 have lt:2^j<1024:=Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) (show j<10 by omega)
 have jp:0<2^j:=by positivity
 omega
private def dots (xs:List BF64) (W:List (List BF64)):= W.map (fun w=>dot 0 w xs)
private def colAt (i:ℕ) (W:List (List BF64)):=W.map (fun w=>atIndex w i)
private theorem smallEq (xs:List BF64) (q:F[X]) (dq:q.natDegree≤1) (W:List (List BF64))
  (i:ℕ):
  probe η (q.coeff 1) ((linear η xs+q)^(2^i)) W=
   evalList η (q.coeff 1) (dots (shift i xs) W)+
   q.coeff 1^(2^i)*evalList η (q.coeff 1) (colAt i W):=by
 induction W with
 | nil=> simp[probe,dots,colAt,evalList]
 | cons v vs ih=>
  rw[probe,ih]
  rw[add_pow_char_pow _ _ 2,read_add,readSmall η q dq,linear_shift,read_linear]
  simp only[dots,colAt,List.map_cons,evalList]
  ring
private theorem bigEq (xs:List BF64) (q:F[X]) (W:List (List BF64))
  (hw:∀ v∈W,v.length≤10) (i:ℕ):
  probe η (q.coeff 1) ((linear η xs+q^1024)^(2^i)) W=
   evalList η (q.coeff 1) (dots (shift i xs) W):=by
 induction W with
 | nil=>rfl
 | cons v vs ih=>
  rw[probe,ih (fun w hw'=>hw w (List.mem_cons_of_mem _ hw'))]
  rw[add_pow_char_pow _ _ 2,read_add,readLarge η q v (hw v (by simp)),linear_shift,read_linear]
  simp only[dots,List.map_cons,evalList,add_zero]
private def rows53:List (List BF64):=[
 [elt 7852310324287767303,elt 12043033739808493414,elt 13898959391313960207,elt 18416358893595638146,elt 11544011874792588364,elt 59019743937208713,elt 11669158112206699635,elt 17170850781187490610,elt 4260039850308597650,elt 2273440932794921194],
 [elt 12809802532536753683,elt 14200256694516101475,elt 12088813723617929954,elt 4395430522454156795,elt 13144750429006808333,elt 11087918111507534743,elt 6603981690816543452,elt 1230053824257328319,elt 14928671519750605493,elt 5998509531781232682],
 [elt 4174512203876641287,elt 2670241986482520211,elt 6394558868806601607,elt 5575644476514954382,elt 10230169768148598160,elt 16996264567126723909,elt 17133322641791615967,elt 5540711440036504784,elt 1245652119952361108,elt 9736378755208436663],
 [elt 7489309848904844024,elt 3568539310928925015,elt 10199204269786050096,elt 15462115881211422915,elt 13231666417223406852,elt 6825554199908322997,elt 5805624741696412743,elt 3789006315779369784,elt 2167907597364648053,elt 1729804171660132006],
 [elt 6948114270587743150,elt 15619533187678934267,elt 11965680917278920265,elt 5830479357383235582,elt 14258112750154676643,elt 10854856566238149735,elt 9885777110315339224,elt 16439565343570166589,elt 9812857238987017063,elt 18432687384143184206],
 [elt 8213219846566774027,elt 7733771167249986985,elt 17695286616235290315,elt 8182275281656945113,elt 14953231026539125904,elt 9254880741371652214,elt 9967896582630509462,elt 386579827148633768,elt 11363925866896967330,elt 10185847359731333579],
 [elt 10097962291555285129,elt 10621880356652581322,elt 2555641293379026806,elt 17600562697615441844,elt 14625770927326893172,elt 16461358727259719834,elt 12404273569416560748,elt 15041881266711751145,elt 48311890091932344,elt 1562147481139871528],
 [elt 17385961396133968254,elt 15190743184684187467,elt 11108818593965609896,0,elt 1383735384963366171,elt 3924305084943599314,elt 18158711411843953613,elt 11907094243259122696,elt 1079284009326482043,elt 15346994102084241805],
 [elt 6532027512494136786,elt 1516108659375710074,elt 487029059734666724,0,elt 1414781947753114213,elt 14336053744402514235,elt 17788572264766919276,elt 3361365554603524443,elt 14172997017752974288,elt 1933721844246596899],
 [elt 11194692672116782605,elt 9893105727812834799,elt 13553353376837607540,0,elt 1138704473370592881,elt 3066589391388227753,elt 17664432802596700599,elt 7389143686894835129,elt 17672276509961842893,elt 3421018778438319926],
 [elt 2310456222143986840,elt 10387152523753965565,elt 12697070341335273298,0,elt 4634381481075176855,elt 12952655649265962378,elt 715927362394855389,elt 8508209003587301166,elt 118197690338894010,elt 8933247140300179549],
 [elt 9803582698581779103,elt 16770007419684964699,0,0,elt 18318851733260060389,elt 7637948630968474987,elt 3439600518675167799,elt 11984076132348228416,elt 4937381632821835895,elt 9451754375678500205],
 [elt 8076712459857552035,elt 7442446022851430830,0,0,elt 17862513330509848944,elt 13282317699397725198,elt 4052661889097744557,elt 13621287641152619231,elt 4074597817227694349,elt 4408209947236770578],
 [elt 15000416682222935482,0,0,0,elt 15438734335470696139,elt 17490560110432210440,elt 25495502292095396,elt 3396494044571773600,elt 14702741013577514740,elt 2067830609603275891],
 [0,0,0,0,elt 4309576613974974766,elt 3754466516474568368,elt 6416773050869248817,elt 4023863500749034682,elt 16739288079887470568,elt 15169304151678704309]]
private theorem lengths53:∀ v∈rows53,v.length≤10:=by decide +kernel
private def fixed0:List BF64:=[elt 15106501456131604877,elt 16495366075478174036,elt 6968005807143142718,elt 6599959795977431681,elt 6318006798845402184,elt 9920348466408400594,elt 12386826283731707369,elt 2627256842609167987,elt 16505615542411941983,elt 2605943247650469149]
private theorem shift0eq:shift 0 low8=fixed0:=by decide +kernel
private theorem check0:dots fixed0 rows53=List.replicate 15 0:=by decide +kernel
private def fixed1:List BF64:=[0,elt 9158326827523393227,elt 6482736654892209697,elt 15876300802673912100,elt 13381561737605908189,elt 16992344487832168176,elt 9497451841950448962,elt 13830569347276752923,elt 2927571725181025902,elt 6465835359994121592,elt 3017810787958839846]
private theorem shift1eq:shift 1 low8=fixed1:=by decide +kernel
private theorem check1:dots fixed1 rows53=List.replicate 15 0:=by decide +kernel
private def fixed2:List BF64:=[0,0,elt 13853645106257191410,elt 17908870440224204909,elt 2969542794763813517,elt 11875116620339056907,elt 789391445589156737,elt 15286385353061923909,elt 13060815038639359912,elt 7752938063327597967,elt 16851890254278694235,elt 7964994287021530980]
private theorem shift2eq:shift 2 low8=fixed2:=by decide +kernel
private theorem check2:dots fixed2 rows53=List.replicate 15 0:=by decide +kernel
private def fixed3:List BF64:=[0,0,0,elt 8090118790907838002,elt 4959244458758202839,elt 8853641157121574737,elt 12242529151800618435,elt 1728827783438920413,elt 4512669367666593824,elt 13240499667915595434,elt 14980625566574664329,elt 6907510793186970840,elt 11195828344439769511]
private theorem shift3eq:shift 3 low8=fixed3:=by decide +kernel
private theorem check3:dots fixed3 rows53=List.replicate 15 0:=by decide +kernel
private def fixed4:List BF64:=[0,0,0,0,elt 15421980679815327348,elt 11593156244546491913,elt 15127147055285575873,elt 13514467798652784003,elt 6616145302695307258,elt 7303409578921105435,elt 16394756586811552425,elt 8574937998528191147,elt 12399655958283915419,elt 11089811789098746696]
private theorem shift4eq:shift 4 low8=fixed4:=by decide +kernel
private theorem check4:dots fixed4 rows53=1 :: List.replicate 14 0:=by decide +kernel
private def fixed5:List BF64:=[elt 1462363865569063631,elt 13441323501902239633,elt 2322049297448366215,elt 7356811269969866638,elt 495541006127658561,elt 7549703835726118081,elt 7048459002220392391,elt 17888673349677367955,elt 7210186885956321138,elt 6279147176467313812,elt 18061388202325500989,elt 1]
private theorem shift5eq:shift 0 high8=fixed5:=by decide +kernel
private theorem check5:dots fixed5 rows53 ++ List.replicate (2^0) 0=
  List.replicate (2^0) 0 ++ colAt 0 rows53:=by decide +kernel
private def fixed6:List BF64:=[0,elt 1996493105157908309,elt 17414174628332667191,elt 3175425424908977877,elt 15607252919758498888,elt 1556635814323292854,elt 14975067897373785197,elt 14708047315811519506,elt 42203700401925416,elt 11358436996113392820,elt 17277542053276244951,elt 1584895018686421264,elt 1]
private theorem shift6eq:shift 1 high8=fixed6:=by decide +kernel
private theorem check6:dots fixed6 rows53 ++ List.replicate (2^1) 0=
  List.replicate (2^1) 0 ++ colAt 1 rows53:=by decide +kernel
private def fixed7:List BF64:=[0,0,elt 6408802207450598605,elt 1394355242559128147,elt 3108625154537852106,elt 4073375863315135197,elt 6610380169721169096,elt 7445710693482303179,elt 7143937695300394226,elt 4990726079222186732,elt 11060270376076309754,elt 1950452029663107071,elt 840203972272512263,elt 1]
private theorem shift7eq:shift 2 high8=fixed7:=by decide +kernel
private theorem check7:dots fixed7 rows53 ++ List.replicate (2^2) 0=
  List.replicate (2^2) 0 ++ colAt 2 rows53:=by decide +kernel
private def fixed8:List BF64:=[0,0,0,elt 12520946048692256141,elt 6499741950313146293,elt 3163616784797158899,elt 8108592117424070881,elt 16764069514853605424,elt 15602645750351760181,elt 10193398186043413672,elt 11578650651619446560,elt 11082109901165224450,elt 644677884509234062,elt 4824954489184847634,elt 1]
private theorem shift8eq:shift 3 high8=fixed8:=by decide +kernel
private theorem check8:dots fixed8 rows53 ++ List.replicate (2^3) 0=
  List.replicate (2^3) 0 ++ colAt 3 rows53:=by decide +kernel
end
section
variable (η:BF64 →+* F)
private theorem onLow (q:F[X]) (i:ℕ) (hi:i≤4):
  probe η (q.coeff 1) ((linear η low8+q^1024)^(2^i)) rows53=
   if i=4 then 1 else 0:=by
 rw[bigEq η low8 q rows53 lengths53]
 interval_cases i
 ·rw[shift0eq,check0,nils];rfl
 ·rw[shift1eq,check1,nils];rfl
 ·rw[shift2eq,check2,nils];rfl
 ·rw[shift3eq,check3,nils];rfl
 ·rw[shift4eq,check4,evalList,nils,mul_zero,add_zero,map_one];rfl
private theorem onHigh (q:F[X]) (dq:q.natDegree≤1) (i:ℕ) (hi:i≤3):
  probe η (q.coeff 1) ((linear η high8+q)^(2^i)) rows53=0:=by
 have h:dots (shift i high8) rows53 ++ List.replicate (2^i) 0=
   List.replicate (2^i) 0 ++ colAt i rows53:=by
  interval_cases i
  ·rw[shift5eq];exact check5
  ·rw[shift6eq];exact check6
  ·rw[shift7eq];exact check7
  ·rw[shift8eq];exact check8
 have e:=congrArg (evalList η (q.coeff 1)) h
 rw[tailPad,pad] at e
 rw[smallEq η high8 q dq,e,CharTwo.add_self_eq_zero]
private def chain (u v:F[X]) (a b c d e f g h i:F) :=
 C a*u^(2^0)+C b*u^(2^1)+C c*u^(2^2)+C d*u^(2^3)+C e*u^(2^4)+
  C f*v^(2^0)+C g*v^(2^1)+C h*v^(2^2)+C i*v^(2^3)
private theorem terminus {u v:F[X]} (du:u.natDegree≤1024) (dv:v.natDegree=2048)
  (a b c d f g h i:F) (eq:chain u v a b c d 0 f g h i=0):i=0:=by
 have su (j:ℕ) (le:j≤3):(u^(2^j)).coeff 16384=0:=by
  apply coeff_eq_zero_of_natDegree_lt
  rw[natDegree_pow]
  interval_cases j<;>omega
 have sv (j:ℕ) (le:j≤2):(v^(2^j)).coeff 16384=0:=by
  apply coeff_eq_zero_of_natDegree_lt
  rw[natDegree_pow,dv]
  interval_cases j<;>decide
 have vn:v≠0:=by intro z;rw[z,natDegree_zero] at dv;omega
 have live:(v^(2^3)).coeff 16384≠0:=by
  rw[show 16384=(v^(2^3)).natDegree by rw[natDegree_pow,dv];decide]
  exact leadingCoeff_ne_zero.mpr (pow_ne_zero _ vn)
 have e:=congrArg (fun p:F[X]=>p.coeff 16384) eq
 simp only[chain,coeff_add,coeff_C_mul,coeff_zero,su 0 (by decide),su 1 (by decide),
  su 2 (by decide),su 3 (by decide),sv 0 (by decide),sv 1 (by decide),sv 2 (by decide),
  mul_zero,zero_mul,zero_add] at e
 exact (mul_eq_zero.mp e).resolve_right live
private theorem independent (q:F[X]) (dq:q.natDegree≤1)
  (du:(linear η low8+q^1024).natDegree≤1024)
  (dv:(linear η high8+q).natDegree=2048)
  (w:Fin 5 ⊕ Fin 4→ F) (ne:w≠0):
  (∑ i,C (w i)*orbit 4 3 (linear η low8+q^1024) (linear η high8+q) i)≠0:=by
 let u:=linear η low8+q^1024
 let v:=linear η high8+q
 have step (a b c d e f g h i:F) (eq:chain u v a b c d e f g h i=0):
   e=0∧i=0∧chain u v 0 (a^2) (b^2) (c^2) (d^2) 0 (f^2) (g^2) (h^2)=0:=by
  have z:=congrArg (fun p:F[X]=>probe η (q.coeff 1) p rows53) eq
  have ez:e=0:=by
   simp only[chain,addProbe,scaleProbe,zeroProbe,u,v,
    onLow η q 0 (by decide),onLow η q 1 (by decide),onLow η q 2 (by decide),
    onLow η q 3 (by decide),onLow η q 4 (by decide),onHigh η q dq 0 (by decide),
    onHigh η q dq 1 (by decide),onHigh η q dq 2 (by decide),onHigh η q dq 3 (by decide)] at z
   simpa using z
  subst e
  have iz:=terminus du dv a b c d f g h i eq
  subst i
  refine ⟨rfl,rfl,?_⟩
  have es:=congrArg (fun p:F[X]=>p^2) eq
  simp only[chain,map_zero,zero_mul,zero_add,add_zero,add_pow_char _ _ 2,mul_pow,
   ←map_pow,←pow_mul,zero_pow (by decide:(2:ℕ)≠0)] at es ⊢
  exact es
 intro eq
 have rel:chain u v (w (.inl 0)) (w (.inl 1)) (w (.inl 2)) (w (.inl 3)) (w (.inl 4))
   (w (.inr 0)) (w (.inr 1)) (w (.inr 2)) (w (.inr 3))=0:=by
  simpa [chain,u,v,Fintype.sum_sum_type,Fin.sum_univ_succ,orbit,add_assoc] using eq
 obtain ⟨a4,b3,r1⟩:=step _ _ _ _ _ _ _ _ _ rel
 obtain ⟨a3,b2,r2⟩:=step _ _ _ _ _ _ _ _ _ r1
 obtain ⟨a2,b1,r3⟩:=step _ _ _ _ _ _ _ _ _ r2
 obtain ⟨a1,b0,r4⟩:=step _ _ _ _ _ _ _ _ _ r3
 obtain ⟨a0,_,_⟩:=step _ _ _ _ _ _ _ _ _ r4
 simp only[sq_eq_zero_iff] at a0 a1 a2 a3 b0 b1 b2
 apply ne
 funext i
 rcases i with i|i
 ·fin_cases i<;>first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4
 fin_cases i<;>first | exact b0 | exact b1 | exact b2 | exact b3
theorem rank81sharp (f:Frame S 1024 2048 (linear η high8) (linear η low8) p)
  (e0:S.e.natDegree=0) (dp:p.natDegree≤1):Cut S 64:=by
 obtain ⟨q,dq,dv,du,zv,zu⟩:=normalize f e0
 let u:=linear η low8+q^1024
 let v:=linear η high8+q
 have up:u.natDegree≤1024:=by
  have h:S.U.natDegree=max (1024*S.e.natDegree+512) (1024*p.natDegree):=f.top
  unfold u;omega
 have vp:v.natDegree=2048:=by rw[show v.natDegree=S.J.natDegree from dv,f.jd,e0,zero_add]
 apply sparse_cut S (orbit 4 3 u v) 6 8
 ·rintro (i|i)
  ·exact ((sparse_linear η low8).add ((sparse_small (dq.trans (dp.trans (by decide)))).twist 10)).twist _
  ·exact ((sparse_linear η high8).add (sparse_small (dq.trans (dp.trans (by decide))))).twist _
 ·rintro (i|i)
  ·change (u^(2^i.val)).natDegree≤_
   rw[natDegree_pow]
   exact (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide:0<(2:ℕ)) (show i.val≤4 by omega)) up).trans (by decide)
  change (v^(2^i.val)).natDegree≤_
  rw[natDegree_pow,vp]
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide:0<(2:ℕ)) (show i.val≤3 by omega))).trans (by decide)
 ·rintro (i|i) R _ _ σ x y nil hJ hU he
  ·rw[orbit,map_pow,show eval₂RingHom σ (x+y) u=0 from zu R σ x y nil hJ hU he,
    zero_pow (by positivity)]
  ·rw[orbit,map_pow,show eval₂RingHom σ (x+y) v=0 from zv R σ x y nil hJ hU he,
    zero_pow (by positivity)]
 ·exact independent η q (dq.trans dp) up vp
 ·simp
end
end Affine53
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
end UnitJLinear53

section UnitJointLayer64
set_option maxHeartbeats 5400000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
variable {S:Source K} {P D:ℕ} {h l p:K[X]}

/- Only the roots of U missed by a previous witness are needed to
   separate the coefficients in the next layer. -/
private theorem remainder64 (f:Frame S P D h l p) (sep:S.U.Separable)
    {M k:ℕ} (w:Witness S M) (room:M+k<S.U.natDegree)
    {b:K[X]} (db:b.natDegree≤k) (div:S.U∣S.J*b):b=0:=by
 by_contra bn
 obtain ⟨r,rp,q,qn,dq,vq⟩:=w
 let R:=(S.U.map jK).roots.toFinset
 have card:R.card=S.U.natDegree:=by
  unfold R
  rw[Multiset.toFinset_card_of_nodup (nodup_roots sep.map),
    ←(IsAlgClosed.splits _).natDegree_eq_card_roots,natDegree_map]
 have nU:S.U.map jK≠0:=map_ne_zero f.un
 have mdiv:S.U.map jK∣S.J.map jK*b.map jK:=by
  obtain ⟨a,ha⟩:=div
  exact ⟨a.map jK,by rw[←Polynomial.map_mul,ha,Polynomial.map_mul]⟩
 have bq:q*(b.map jK)^r≠0:=mul_ne_zero qn (pow_ne_zero _ (map_ne_zero bn))
 have lb (x:L) (hx:x∈R):r≤rootMultiplicity x (q*(b.map jK)^r):=by
  have ux: (S.U.map jK).eval x=0:=(mem_roots nU).mp (Multiset.mem_toFinset.mp hx)
  have hprod:(S.J.map jK).eval x*(b.map jK).eval x=0:=by
   obtain ⟨c,ce⟩:=mdiv
   rw[←eval_mul,ce,eval_mul,ux,zero_mul]
  apply (le_rootMultiplicity_iff bq).mpr
  rcases mul_eq_zero.mp hprod with hJ|hb
  ·exact dvd_mul_of_dvd_left ((le_rootMultiplicity_iff qn).mp (vq x hJ ux)) _
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr hb) _) _
 have high:∑ _x∈R,r≤(q*(b.map jK)^r).natDegree:=
  (Finset.sum_le_sum lb).trans (sum_rootMultiplicity_le_natDegree _)
 rw[Finset.sum_const,smul_eq_mul,card] at high
 have bd:=(natDegree_mul_le (p:=q) (q:=(b.map jK)^r))
 rw[natDegree_pow,natDegree_map] at bd
 have sl: (M+1+k)*r≤S.U.natDegree*r:=Nat.mul_le_mul_right r (by omega)
 rw[add_mul (M+1),mul_comm k r] at sl
 have:=Nat.mul_le_mul_left r db
 omega

private theorem separate64 (f:Frame S P D h l p)
    {B k c:ℕ} (drop:∀ b:K[X], b.natDegree≤k → S.U∣S.J*b → b=0)
    (cc:max S.e.natDegree p.natDegree≤c) (cheap:c+k≤B)
    (no:¬Witness S B) {a b:K[X]} (da:a.natDegree≤k) (db:b.natDegree≤k)
    (div:S.U∣a+h*b):a=0∧b=0:=by
 have eq:S.e*a-p*b=S.e*(a+h*b)-S.J*b:=by rw[f.ej];ring
 have short:S.e*a-p*b=0:=by
  by_contra ne
  apply no
  apply f.witness
  refine ⟨1,by decide,_,ne,?_,?_⟩
  ·rw[Nat.mul_one]
   exact Nat.lt_succ_of_le (le_trans (natDegree_sub_le _ _) (max_le
     (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_left _ _).trans cc) da).trans cheap))
     (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_right _ _).trans cc) db).trans cheap))))
  intro R _ _ σ x y nil hJ hU _
  rw[pow_one] at nil
  rw[nil,add_zero,eq]
  obtain ⟨z,hz⟩:=div
  rw[hz]
  change (S.e*(S.U*z)-S.J*b).eval₂ σ x=_
  rw[eval₂_sub,eval₂_mul,eval₂_mul,eval₂_mul,hJ,hU,zero_mul,zero_mul,mul_zero,sub_zero]
 have zero:b=0:=by
  apply drop b db
  rw[←sub_eq_zero.mp (eq.symm.trans short)]
  exact dvd_mul_of_dvd_right div _
 rw[zero,mul_zero,sub_zero] at short
 exact ⟨(mul_eq_zero.mp short).resolve_left f.en,zero⟩

theorem Frame.layer66 (f:Frame S P D h l p)
    (hd:h.natDegree=D) (c k n r B:ℕ)
    (drop:∀ b:K[X], b.natDegree≤k → S.U∣S.J*b → b=0)
    (cc:max S.e.natDegree p.natDegree≤c)
    (cheap:c+k≤B) (pos:0<r) (low:r≤P)
    (high:D+k+n*S.U.natDegree<(B+1)*r)
    (count:(c+k+1)*r<(n+1)*(2*(k+1))):Witness S B:=by
 by_contra no
 have e0:Packed S 1 0 c (1:K[X]):=by
  refine ⟨here S.e,(here_deg S.e).trans ((le_max_left _ _).trans cc),?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw[map_one,see_here,pow_one,pow_zero,mul_one,one_mul]
 have e1:Packed S 1 0 c h:=by
  refine ⟨here S.e*C h-here p,?_,?_⟩
  ·apply (natDegree_sub_le _ _).trans
   apply le_trans _ cc
   apply max_le_max _ (here_deg p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (here_deg S.e) (natDegree_C h).le)
  intro R _ _ σ x y nil hJ hU he
  rw[f.ej,eval₂_add,eval₂_mul] at hJ
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,see_here,see_eval]
  change S.e.eval₂ σ x*(h.eval₂ σ (x+y))=_
  rw[f.high R σ x y]
  linear_combination hJ
 obtain ⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 have dv:(S.e^S.ℓ).natDegree≤S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega
 let v:=S.e^S.ℓ
 let I:=Bool × Fin (k+1)
 let H (i:I):K[X]:=pick 1 h i.1 * Polynomial.X^i.2.val
 let R (z:Fin (n+1) × I):=H z.2*v^z.1.val*S.U^(n-z.1.val)
 have pk (z:Fin (n+1) × I):Packed S 1 (n*S.ℓ) (c+k) (R z):=by
  have p0:Packed S 1 0 c (pick 1 h z.2.1):=by unfold pick;split;exact e0;exact e1
  have p1:Packed S 1 0 (c+k) (H z.2):=(p0.shift z.2.2.val).raise
    (Nat.add_le_add_left (Nat.le_of_lt_succ z.2.2.isLt) c)
  have u:= (p1.mul (pv.pow z.1.val)).mul (pu.pow (n-z.1.val))
  simp only[mul_zero,add_zero,zero_add] at u
  rw[←add_mul,Nat.add_sub_of_le (show z.1.val≤n by omega)] at u
  exact u
 have top (z:Fin (n+1) × I):(R z).natDegree≤D+k+n*S.U.natDegree:=by
  have d0:(pick (1:K[X]) h z.2.1).natDegree≤D:=by unfold pick;split;simp;exact hd.le
  have d1:(H z.2).natDegree≤D+k:=natDegree_mul_le.trans
    (Nat.add_le_add d0 (by rw[natDegree_X_pow];omega))
  apply natDegree_mul_le.trans
  apply (Nat.add_le_add natDegree_mul_le le_rfl).trans
  rw[add_assoc,natDegree_pow,show (S.U^(n-z.1.val)).natDegree=(n-z.1.val)*S.U.natDegree by rw[natDegree_pow]]
  refine Nat.add_le_add d1 ((Nat.add_le_add (Nat.mul_le_mul_left _ dv) le_rfl).trans ?_)
  rw[←add_mul,Nat.add_sub_of_le (show z.1.val≤n by omega)]
 have inj (u:Fin (n+1) × I→K) (ne:u≠0) :(∑ z,C (u z)*R z)≠0:=by
  let W (j:Fin (n+1)):=∑i:I,C (u (j,i))*H i
  have red (j:Fin (n+1)) (div:S.U∣W j):∀i,u (j,i)=0:=by
   let B0 (i:Bool):=row (fun z:Fin (k+1)=>u (j,i,z))
   have eq:W j=B0 true+h*B0 false:=by
    change (∑i:Bool × Fin (k+1),C (u (j,i))*H i)=_
    rw[Fintype.sum_prod_type,Fintype.sum_bool]
    simp only[H,pick,ite_true,Bool.false_eq_true,ite_false,one_mul,B0,row,Finset.mul_sum]
    apply congrArg (_ + ·)
    apply Finset.sum_congr rfl
    intro i _
    ring
   rw[eq] at div
   obtain ⟨a,b⟩:=separate64 f drop cc cheap no (row_deg _) (row_deg _) div
   rintro ⟨i,z⟩
   cases i
   ·exact row_zero _ b z
   exact row_zero _ a z
  have pass (j) (d:S.U∣W j):W j=0:=by
   unfold W
   simp only[red j d,map_zero,zero_mul,Finset.sum_const_zero]
  intro zero
  have u0:(∑j:Fin (n+1),W j*v^j.val*S.U^(n-j.val))=0:=by
   rw[←zero,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold W
   rw[Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro i _
   simp only[R,mul_assoc]
  have z:=Pole53.layers f.un f.redU n W pass u0
  apply ne
  funext ⟨j,i⟩
  exact red j (by rw[z];exact dvd_zero _) i
 have nc:(c+k+1)*r<Fintype.card (Fin (n+1) × I):=by
  simpa only[I,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using count
 obtain ⟨g,gn,dg,hg⟩:=interpolateWith S R 1 (n*S.ℓ) (c+k) r _ pk top inj (by rwa[f.len]) nc
 exact no (f.witness ⟨r,pos,g,gn,dg.trans_lt high,hg⟩)

theorem Frame.layer64 (f:Frame S P D h l p) (sep:S.U.Separable)
    (hd:h.natDegree=D) {M:ℕ} (w:Witness S M) (c k n r B:ℕ)
    (cc:max S.e.natDegree p.natDegree≤c) (room:M+k<S.U.natDegree)
    (cheap:c+k≤B) (pos:0<r) (low:r≤P)
    (high:D+k+n*S.U.natDegree<(B+1)*r)
    (count:(c+k+1)*r<(n+1)*(2*(k+1))):Witness S B:=by
 apply f.layer66 hd c k n r B ?_ cc cheap pos low high count
 intro b db div
 exact remainder64 f sep w room db div

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
end UnitJointLayer64

section UnitJointEight63
section
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6444Field
open Polynomial B6401Params
local notation (priority := high) "X" => Polynomial.X
local notation "emb" => (algebraMap BF64 Fld)
section
def low3:List BF64:=[elt 15106501456131604877,elt 16495366075478174036,elt 6968005807143142718,elt 6599959795977431681,elt 6318006798845402184]
def high3:List BF64:=[elt 3219054769039023589,elt 4905658328622405976,elt 9790303672268925674,elt 12512217216284816199,elt 15564115458513917550,elt 5643626200668935894,elt 6110534178118138347,elt 10515810289841643478,elt 10001370111586582592,elt 1593829422508294271,elt 2696852234598519808,elt 14228878798558894558,elt 4988504664836800160,elt 3972869077522383867,elt 17193511660694567723,elt 16744342703823544001,elt 1]
private theorem row_eq3:row21=plus low3 (shift 5 high3):=by decide +kernel
theorem split3:Ndom=linear emb low3+(linear emb high3)^(2^5):=by
 have t:=tower_eq (φ:=C) 21 le_rfl (X:Fld[X])
 rw[tower_row,row_eq3,lplus,lshift,subDomPoly_21] at t
 simpa only [linear,eval₂_C_X] using t.symm
end
end ProximityPrize.SubmissionBinaryLower.B6444Field
end
end

section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open B6444Field Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace B6430Wall1R
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
theorem joint8_63 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^3)) (ed:B.den=e^(2^3))
  (num:2^3*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  59920≤(U.natDegree:ℤ) ∨ 96*Mass (A.secondG B) U sites≤2097152+35*(U.natDegree:ℤ):=by
 intro U
 obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 3 J e jn en gd ed num sites low3 high3 65536
  (by decide) (linear_degree emb low3 4 (by decide) (by decide +kernel)) split3
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
 have t:S.U.natDegree=max (32*S.e.natDegree+16) (32*a.natDegree):=f.top
 by_cases hi:59920≤S.U.natDegree
 ·left;omega
 right
 have hd:(linear emb high3).natDegree=65536:=linear_degree emb high3 16 (by decide) (by decide +kernel)
 let c:=S.U.natDegree/32
 let M:=(65536+S.U.natDegree+3*c)/3
 have cut:=f.rectCut53 hd 1 c (3*c) 3 M
  (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
  (by decide) (by decide) (by unfold M;omega) (by omega)
 have v:=bound _ (f.witness cut)
 unfold M c at v
 omega
end ProximityPrize.SubmissionBinaryLower.B6444Jet
end

section
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6444Field
open Polynomial B6401Params
local notation (priority := high) "X" => Polynomial.X
local notation "emb" => (algebraMap BF64 Fld)
section
def lowIndex4:List BF64:=[elt 15106501456131604877,elt 16495366075478174036,elt 6968005807143142718,elt 6599959795977431681,elt 6318006798845402184,elt 9920348466408400594]
def highIndex4:List BF64:=[elt 18433010755362860723,elt 8556972696170984457,elt 11821946058436123297,elt 9987272087023918810,elt 17238781532404800204,elt 17990884516848347489,elt 8837484785089110965,elt 10809624825448730369,elt 1068195326101411974,elt 4451690038215092448,elt 9456366901015734698,elt 18254965420506210029,elt 14757212915094548533,elt 6239528568338144328,elt 11631134180490856360,elt 1]
private theorem row_eqIndex4:row21=plus lowIndex4 (shift 6 highIndex4):=by decide +kernel
theorem splitIndex4:Ndom=linear emb lowIndex4+(linear emb highIndex4)^(2^6):=by
 have t:=tower_eq (φ:=C) 21 le_rfl (X:Fld[X])
 rw[tower_row,row_eqIndex4,lplus,lshift,subDomPoly_21] at t
 simpa only [linear,eval₂_C_X] using t.symm
end
end ProximityPrize.SubmissionBinaryLower.B6444Field
end
end

section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open B6444Field Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace B6430Wall1R
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
theorem joint16_64 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^4)) (ed:B.den=e^(2^4))
  (num:2^4*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  31000≤(U.natDegree:ℤ) ∨ 192*Mass (A.secondG B) U sites≤2097152+67*(U.natDegree:ℤ):=by
 intro U
 obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 4 J e jn en gd ed num sites lowIndex4 highIndex4 32768
  (by decide) (linear_degree emb lowIndex4 5 (by decide) (by decide +kernel)) splitIndex4
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
 have t:S.U.natDegree=max (64*S.e.natDegree+32) (64*a.natDegree):=f.top
 by_cases hi:31000≤S.U.natDegree
 ·left;omega
 right
 have hd:(linear emb highIndex4).natDegree=32768:=linear_degree emb highIndex4 15 (by decide) (by decide +kernel)
 let c:=S.U.natDegree/64
 let M:=(32768+S.U.natDegree+3*c)/3
 have cut:=f.rectCut53 hd 1 c (3*c) 3 M
  (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
  (by decide) (by decide) (by unfold M;omega) (by omega)
 have v:=bound _ (f.witness cut)
 unfold M c at v
 omega
end ProximityPrize.SubmissionBinaryLower.B6444Jet
end
end UnitJointEight63

section UnitLevels67
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.A67
open Polynomial
noncomputable section
variable {F:Type} [Field F] [CharP F 2]

/-- Coefficients in one 64th power block have exponents divisible by 64. -/
def Block (p:F[X]):Prop:=∃a:F[X],p=a^64
namespace Block
variable {u v:F[X]}
theorem deg (h:Block u):u.natDegree%64=0:=by
 obtain ⟨a,rfl⟩:=h
 rw[natDegree_pow]
 omega
theorem add (h:Block u) (g:Block v):Block (u+v):=by
 obtain ⟨a,rfl⟩:=h
 obtain ⟨b,rfl⟩:=g
 exact ⟨a+b,(add_pow_char_pow a b 2 6).symm⟩
theorem mul (h:Block u) (g:Block v):Block (u*v):=by
 obtain ⟨a,rfl⟩:=h
 obtain ⟨b,rfl⟩:=g
 exact ⟨a*b,(mul_pow a b 64).symm⟩
theorem sc [PerfectRing F 2] (h:Block u) (t:F):Block (C t*u):=by
 apply Block.mul _ h
 let z:=((frobeniusEquiv F 2).symm^[6]) t
 have dz:z^64=t:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 t 6
 exact ⟨C z,by rw[←map_pow,dz]⟩
end Block

structure Shape (l y:F[X]) where
 t : F[X]
 z : F[X]
 β : F
 γ : F
 δ : F
 q : F[X]
 dl : l.natDegree=32
 dy : y.natDegree=32
 dt : t.natDegree=16
 dz : z.natDegree=8
 dq : Block q
 qd : q.natDegree≤64
 low : l^2=t+C β*l+q
 high : y=C γ*l+C δ*t+z

theorem dom67 {p q:F[X]} (ne:p.natDegree≠q.natDegree) :
 (p+q).natDegree=max p.natDegree q.natDegree:=by
 rcases lt_or_gt_of_ne ne with lt|gt
 ·rw[natDegree_add_eq_right_of_natDegree_lt lt,max_eq_right lt.le]
 rw[natDegree_add_eq_left_of_natDegree_lt gt,max_eq_left gt.le]

variable {l y:F[X]} (s:Shape l y)
theorem levels67 {a b c:F[X]} (ha:Block a) (hb:Block b) (hc:Block c) :
 let n:=a*s.t+b*l+c
 (a≠0→a.natDegree+16≤n.natDegree) ∧ (b≠0→b.natDegree+32≤n.natDegree) ∧
 c.natDegree≤n.natDegree ∧
 (n.natDegree%64=0 ∨ n.natDegree%64=16 ∨ n.natDegree%64=32):=by
 have dt:=s.dt
 have dl:=s.dl
 have da:=ha.deg
 have db:=hb.deg
 have dc:=hc.deg
 have nt:s.t≠0:=by intro eq;rw[eq,natDegree_zero] at dt;omega
 have nl:l≠0:=by intro eq;rw[eq,natDegree_zero] at dl;omega
 have step:(a*s.t+b*l).natDegree=max (a*s.t).natDegree (b*l).natDegree:=by
  by_cases za:a=0
  ·simp[za]
  by_cases zb:b=0
  ·simp[zb]
  apply dom67
  rw[natDegree_mul za nt,natDegree_mul zb nl]
  omega
 have at0:a=0 ∧ (a*s.t).natDegree=0 ∨ a≠0 ∧ (a*s.t).natDegree=a.natDegree+16:=by
  by_cases z:a=0
  ·exact Or.inl ⟨z,by simp[z]⟩
  exact Or.inr ⟨z,by rw[natDegree_mul z nt,dt]⟩
 have bt0:b=0 ∧ (b*l).natDegree=0 ∨ b≠0 ∧ (b*l).natDegree=b.natDegree+32:=by
  by_cases z:b=0
  ·exact Or.inl ⟨z,by simp[z]⟩
  exact Or.inr ⟨z,by rw[natDegree_mul z nl,dl]⟩
 dsimp only
 by_cases zero:a=0∧b=0
 ·simp [zero.1,zero.2,dc]
 have step2:(a*s.t+b*l+c).natDegree=max (a*s.t+b*l).natDegree c.natDegree:=by
  apply dom67
  rcases at0 with a0|a0 <;> rcases bt0 with b0|b0
  ·exact (zero ⟨a0.1,b0.1⟩).elim
  all_goals omega
 rw[step2,step]
 rcases at0 with a0|a0 <;> rcases bt0 with b0|b0
 all_goals
  refine ⟨?_,?_,by omega,?_⟩
  ·intro h;first| exact (h a0.1).elim | omega
  ·intro h;first| exact (h b0.1).elim | omega
  ·omega

def Blocks67 (s:Shape l y) (r:F[X]):Prop:=
 ∃a b c:F[X],Block a ∧ Block b ∧ Block c ∧ r=a*s.t+b*l+c

theorem Blocks67.plus {s:Shape l y} {r v:F[X]}
 (h:Blocks67 s r) (g:Blocks67 s v):Blocks67 s (r+v):=by
 obtain ⟨a,b,c,ha,hb,hc,rfl⟩:=h
 obtain ⟨d,e,f,hd,he,hf,rfl⟩:=g
 exact ⟨a+d,b+e,c+f,ha.add hd,hb.add he,hc.add hf,by ring⟩

theorem Blocks67.rest {s:Shape l y} {r:F[X]} (h:Blocks67 s r):
 r.natDegree%64=0 ∨ r.natDegree%64=16 ∨ r.natDegree%64=32:=by
 obtain ⟨a,b,c,ha,hb,hc,rfl⟩:=h
 exact (levels67 s ha hb hc).2.2.2

variable [PerfectRing F 2]
theorem blocksSquare67 {a:F[X]} (h:Block a):Blocks67 s (a*l^2):=by
 exact ⟨a,C s.β*a,a*s.q,h,h.sc _,h.mul s.dq,by rw[s.low];ring⟩

theorem slices67 (a b c:F[X]):
 let w:=a^64*l^2+b^64*l+c^64
 Blocks67 s w ∧ 64*a.natDegree≤w.natDegree ∧
 64*b.natDegree≤w.natDegree ∧ 64*c.natDegree≤w.natDegree+64 ∧
 (w=0→a=0∧b=0∧c=0):=by
 intro w
 let B:=C s.β*a^64+b^64
 let G:=a^64*s.q+c^64
 have ha:Block (a^64):=⟨a,rfl⟩
 have hb:Block B:=(ha.sc _).add ⟨b,rfl⟩
 have hg:Block G:=(ha.mul s.dq).add ⟨c,rfl⟩
 have eq:w=a^64*s.t+B*l+G:=by unfold w B G;rw[s.low];ring
 obtain ⟨ab,bb,gb,_⟩:=levels67 s ha hb hg
 rw[←eq] at ab bb gb
 have da:(a^64).natDegree≤w.natDegree:=by
  by_cases z:a^64=0
  ·simp[z]
  exact le_trans (Nat.le_add_right _ _) (ab z)
 have db:B.natDegree≤w.natDegree:=by
  by_cases z:B=0
  ·simp[z]
  exact le_trans (Nat.le_add_right _ _) (bb z)
 have be:b^64=B-C s.β*a^64:=by unfold B;ring
 have ce:c^64=G-a^64*s.q:=by unfold G;ring
 refine ⟨⟨_,_,_,ha,hb,hg,eq⟩,by rwa[natDegree_pow] at da,?_,?_,?_⟩
 ·rw[←natDegree_pow,be]
  exact (natDegree_sub_le _ _).trans (max_le db ((natDegree_C_mul_le _ _).trans da))
 ·rw[←natDegree_pow,ce]
  exact (natDegree_sub_le _ _).trans (max_le (gb.trans (Nat.le_add_right _ _))
   (natDegree_mul_le.trans (Nat.add_le_add da s.qd)))
 intro zw
 have za:a^64=0:=by by_contra h;have:=ab h;rw[zw,natDegree_zero] at this;omega
 have zb:B=0:=by by_contra h;have:=bb h;rw[zw,natDegree_zero] at this;omega
 rw[za,zb,zero_mul,zero_mul,zero_add,zero_add] at eq
 rw[zb,za,mul_zero,sub_zero] at be
 rw[←eq,zw,za,zero_mul,sub_zero] at ce
 exact ⟨eq_zero_of_pow_eq_zero za,eq_zero_of_pow_eq_zero be,eq_zero_of_pow_eq_zero ce⟩
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.A67
end UnitLevels67

section UnitRoot67
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.A67
open Polynomial
noncomputable section
variable {F:Type} [Field F] [CharP F 2]

private theorem twice67 (p q:F[X]):
 hasseDeriv 2 (p*q)=p*hasseDeriv 2 q+derivative p*derivative q+hasseDeriv 2 p*q:=by
 rw[hasseDeriv_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 simp [Finset.sum_range_succ]

private theorem dSquare67 (p:F[X]):derivative (p^2)=0:=by
 rw[pow_two,derivative_mul,mul_comm (derivative p) p,CharTwo.add_self_eq_zero]

private theorem d2Square67 (p:F[X]):hasseDeriv 2 (p^2)=(derivative p)^2:=by
 rw[pow_two,twice67,pow_two,mul_comm (hasseDeriv 2 p) p,add_right_comm,
   CharTwo.add_self_eq_zero,zero_add]

theorem dBlock67 (a:F[X]):derivative (a^64)=0:=by
 rw[show (64:ℕ)=32*2 by decide,pow_mul,dSquare67]
private theorem d2Block67 (a:F[X]):hasseDeriv 2 (a^64)=0:=by
 rw[show (64:ℕ)=(16*2)*2 by decide,pow_mul,d2Square67,pow_mul,dSquare67]
 simp

private theorem vanish3 {x:F} {u:F[X]} (dv:(Polynomial.X-C x)^3∣u):
 u.eval x=0 ∧ (derivative u).eval x=0 ∧ (hasseDeriv 2 u).eval x=0:=by
 obtain ⟨p,rfl⟩:=dv
 rw[pow_succ,twice67,twice67,derivative_mul,derivative_mul,dSquare67]
 simp [eval_add,eval_mul]

theorem flat67 {a b c l:F[X]} {x:F} (dl:(derivative l).eval x≠0)
 (dv:(Polynomial.X-C x)^3∣a^64*l^2+b^64*l+c^64):
 a.eval x=0 ∧ b.eval x=0 ∧ c.eval x=0:=by
 obtain ⟨u,v,w⟩:=vanish3 dv
 simp only[map_add,derivative_mul,dBlock67,dSquare67,zero_mul,mul_zero,zero_add,
   add_zero,eval_mul,eval_pow] at v
 have bz:b.eval x=0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp v).resolve_right dl)
 simp only[map_add,twice67,dBlock67,d2Block67,d2Square67,zero_mul,mul_zero,
   zero_add,add_zero,eval_add,eval_mul,eval_pow,bz,zero_pow (by decide:(64:ℕ)≠0)] at w
 have az:a.eval x=0:=eq_zero_of_pow_eq_zero
   ((mul_eq_zero.mp w).resolve_right (pow_ne_zero _ dl))
 simp only[eval_add,eval_mul,eval_pow,bz,az,zero_pow (by decide:(64:ℕ)≠0),
    zero_mul,zero_add] at u
 exact ⟨az,bz,eq_zero_of_pow_eq_zero u⟩
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.A67
end UnitRoot67
