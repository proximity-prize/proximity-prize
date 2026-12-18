import ProximityPrize.SubmissionBinaryLower.JRect53
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 5100
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open B6444Field
open Polynomial hiding leval
open scoped Classical BigOperators
noncomputable section
namespace Pole53
/- A pole of the rational function supplies a truncated polynomial ring.
  We use two small linearized identities to exhibit a basis of it.
  Reducing either power strictly decreases the weighted degree. -/
variable {F R:Type} [Field F] [CommRing R] [Algebra F R]
def Red (F:Type) [Field F] {R:Type} [CommRing R] [Algebra F R] (x y:R) (k m:ℕ) (z:R):Prop:=
 ∀ M:Submodule F R, (∀i:ℕ,i<k→x^i∈M) → (∀j:ℕ,j<m→y^j∈M) → z∈M
def xy (x y:R) (k m:ℕ) (i:Fin k × Fin m) := x^i.1.val*y^i.2.val
theorem rectangular {k m:ℕ} (x y:R) (kp:0<k) (mp:0<m)
  (rx:Red F x y k m (x^k)) (ry:Red F x y k m (y^m))
  (gen:∀M:Submodule F R,(∀i:ℕ,x^i∈M)→⊤≤M)
  (sz:k*m=Module.finrank F R) : LinearIndependent F (xy x y k m):=by
 let V:=Submodule.span F (Set.range (xy x y k m))
 have aux (n:ℕ) (i j:ℕ) (eq:i*m+j*k=n):x^i*y^j∈V:=by
  induction n using Nat.strong_induction_on generalizing i j with
  | ind n ih =>
   by_cases u:k≤ i
   ·obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le u
    have h:=rx (V.comap (LinearMap.mulRight F (x^i*y^j)))
    rw [pow_add,mul_assoc]
    apply h
    ·intro a ha
     change x^a*(x^i*y^j)∈V
     rw [←mul_assoc,←pow_add]
     apply ih _ _ _ _ rfl
     rw [add_mul] at eq ⊢
     have:=Nat.mul_lt_mul_of_pos_right ha mp
     omega
    ·intro b hb
     change y^b*(x^i*y^j)∈V
     rw [mul_left_comm,←pow_add]
     apply ih _ _ _ _ rfl
     rw [add_mul,mul_comm k m] at eq
     rw [add_mul]
     have:=Nat.mul_lt_mul_of_pos_right hb kp
     omega
   by_cases v:m≤j
   ·obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le v
    have h:=ry (V.comap (LinearMap.mulRight F (x^i*y^j)))
    rw [pow_add,mul_left_comm]
    apply h
    ·intro a ha
     change x^a*(x^i*y^j)∈V
     rw [←mul_assoc,←pow_add]
     apply ih _ _ _ _ rfl
     rw [add_mul,mul_comm m k] at eq
     rw [add_mul]
     have:=Nat.mul_lt_mul_of_pos_right ha mp
     omega
    ·intro b hb
     change y^b*(x^i*y^j)∈V
     rw [mul_left_comm,←pow_add]
     apply ih _ _ _ _ rfl
     rw [add_mul] at eq ⊢
     have:=Nat.mul_lt_mul_of_pos_right hb kp
     omega
   exact Submodule.subset_span ⟨(⟨i,by omega⟩,⟨j,by omega⟩),rfl⟩
 apply linearIndependent_of_top_le_span_of_card_eq_finrank
 ·apply gen
  intro i
  simpa using aux _ i 0 rfl
 ·simpa using sz
def mix : List BF64 → List BF64 → List BF64
 | [], _ => []
 | c::cs, hs => plus (scale c hs) (mix cs (sq hs))
def clean (a b:ℕ) : ℕ → List BF64 → Bool
 | _, [] => true
 | i, c::cs => (decide (i<a ∨ b≤ i ∨ c=0)) && clean a b (i+1) cs
section
variable [CharP R 2] (η:BF64 →+* F)
theorem mix_val (η:BF64 →+* R) (x:R) (cs hs:List BF64) :
  leval η (mix cs hs) x=leval η cs (leval η hs x):=by
 induction cs generalizing hs with
 | nil=>rfl
 | cons c cs ih=>rw [mix,lplus,lscale,ih,lsq,leval]
theorem small_val {a t:ℕ} (M:Submodule F R) (x:R) (hx:∀i:ℕ,i<2^a→x^i∈M)
  (high:∀i:ℕ,t≤ i→x^(2^i)∈M) (cs:List BF64) (i:ℕ) (h:clean a t i cs):
  leval ((algebraMap F R).comp η) cs (x^(2^i))∈M:=by
 induction cs generalizing i with
 | nil=>exact M.zero_mem
 | cons c cs ih=>
  simp only [clean,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [leval,←pow_mul,←pow_succ]
  refine M.add_mem ?_ (ih _ h.2)
  rcases h.1 with hl|hh|rfl
  ·simpa only [Algebra.smul_def,RingHom.comp_apply] using M.smul_mem (η c)
    (hx _ (Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) hl))
  ·simpa only [Algebra.smul_def,RingHom.comp_apply] using M.smul_mem (η c) (high _ hh)
  ·rw [map_zero,zero_mul];exact M.zero_mem
theorem small_list {b:ℕ} (M:Submodule F R) (y:R) (hy:∀i:ℕ,i<2^b→y^i∈M)
  (cs:List BF64) (i:ℕ) (h:i+cs.length≤b):
  leval ((algebraMap F R).comp η) cs (y^(2^i))∈M:=by
 induction cs generalizing i with
 | nil=>exact M.zero_mem
 | cons c cs ih=>
  rw [List.length_cons] at h
  rw [leval,←pow_mul,←pow_succ]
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
  Red F x y (2^a) (2^b) (x^(2^a)) ∧ Red F x y (2^a) (2^b) (y^(2^b)):=by
 intro y
 have step (M:Submodule F R) (hx:∀i:ℕ,i<2^a→x^i∈M) (hy:∀j:ℕ,j<2^b→y^j∈M)
   (q cs:List BF64) (cl:cs.length≤b) (cc:clean a (a+b) 0 (plus q (mix cs hs))) :
   leval ((algebraMap F R).comp η) q x∈M:=by
  have high (i:ℕ) (hi:a+b≤ i):x^(2^i)∈M:=by
   obtain ⟨v,rfl⟩:=Nat.exists_eq_add_of_le hi
   rw [pow_add,pow_mul,xp,←map_pow]
   simpa only [Algebra.smul_def,pow_zero,mul_one] using
    M.smul_mem (α^(2^v)) (hx 0 (by positivity))
  have v:=small_val η M x hx high _ 0 cc
  have u:=small_list η M y hy cs 0 (by simpa using cl)
  simp only [pow_zero,pow_one,lplus,mix_val] at v u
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
 have deg:q.natDegree=2^(a+b):=by unfold q;rw [natDegree_pow,natDegree_X_sub_C,mul_one]
 have hq:q.degree≠0:=fun z=>by
  have v:q.natDegree=0:=by rw [natDegree,z];rfl
  rw [deg] at v
  exact (by positivity : 0 < (2:ℕ)^(a+b)).ne' v
 haveI : CharP (AdjoinRoot q) 2:=charP_of_injective_ringHom (AdjoinRoot.coe_injective hq) 2
 have xp:(AdjoinRoot.root q)^(2^(a+b))=algebraMap F (AdjoinRoot q) (α^(2^(a+b))):=by
  have u:=AdjoinRoot.mk_self (f:=q)
  change AdjoinRoot.mk q ((Polynomial.X-C α)^(2^(a+b)))=0 at u
  rw [map_pow,map_sub,AdjoinRoot.mk_X,AdjoinRoot.mk_C,sub_pow_char_pow,sub_eq_zero] at u
  rw [map_pow];exact u
 have eq:AdjoinRoot.mk q (linear η hs)=leval ((algebraMap F (AdjoinRoot q)).comp η) hs (AdjoinRoot.root q):=by
  rw [←AdjoinRoot.aeval_eq,aeval_def,linear_eval]
 rw [eq]
 have s:=powers η cert _ _ xp
 apply rectangular _ _ (by positivity) (by positivity) s.1 s.2
 ·intro M gen u _
  obtain ⟨p,rfl⟩:=AdjoinRoot.mk_surjective u
  rw [as_sum_range_C_mul_X_pow p,map_sum]
  apply M.sum_mem
  intro i _
  rw [map_mul,AdjoinRoot.mk_C,map_pow,AdjoinRoot.mk_X]
  simpa only [Algebra.smul_def,AdjoinRoot.algebraMap_eq] using M.smul_mem (p.coeff i) (gen i)
 ·have qn:q≠0:=by intro z;rw [z,natDegree_zero] at deg;exact (by positivity:0<(2:ℕ)^(a+b)).ne deg
  rw [(AdjoinRoot.powerBasis qn).finrank,AdjoinRoot.powerBasis_dim,deg,pow_add]
theorem independent [CharP F 2] (η:BF64 →+* F) {a b:ℕ} {hs:List BF64}
  (cert:Certificate a b hs) {e:F[X]} (ep:0<e.natDegree)
  (c:Fin (2^a) × Fin (2^b) → F)
  (dv:e^(2^(a+b)) ∣ ∑ i, C (c i)*xy Polynomial.X (linear η hs) (2^a) (2^b) i) :
  ∀i,c i=0:=by
 let L:=AlgebraicClosure F
 let σ:=algebraMap F L
 have dp:(e.map σ).degree≠0:=by
  intro z
  have h:(e.map σ).natDegree=0:=by rw [natDegree,z];rfl
  rw [natDegree_map] at h
  omega
 obtain ⟨α,ar⟩:=IsAlgClosed.exists_root (e.map σ) dp
 let q: L[X]:=(Polynomial.X-C α)^(2^(a+b))
 let φ: F[X]→+*L[X]:=mapRingHom σ
 let ψ: L[X]→+*AdjoinRoot q:=AdjoinRoot.mk q
 have d':q ∣ φ (∑ i, C (c i)*xy Polynomial.X (linear η hs) (2^a) (2^b) i):=by
  refine dvd_trans ?_ (map_dvd φ dv)
  rw [map_pow]
  exact pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr ar) _
 have z:=AdjoinRoot.mk_eq_zero.mpr d'
 have hh:φ (linear η hs)=linear (σ.comp η) hs:=by
  unfold linear
  rw [leval_map]
  have cm:φ.comp (C.comp η)=C.comp (σ.comp η):=by
   ext t
   simp [φ]
  rw [cm]
  simp [φ]
 have eq:∑ i,σ (c i) • xy (AdjoinRoot.root q) (ψ (linear (σ.comp η) hs)) (2^a) (2^b) i=0:=by
  rw [map_sum,map_sum] at z
  refine Eq.trans (Finset.sum_congr rfl ?_) z
  intro i _
  unfold xy
  simp only [Algebra.smul_def,map_mul,map_pow,hh]
  simp [φ,ψ,AdjoinRoot.algebraMap_eq]
 intro i
 exact σ.injective ((Fintype.linearIndependent_iff.mp (basis (σ.comp η) cert α)
  (fun i=>σ (c i)) eq i).trans (map_zero σ).symm)
theorem layers {u v:F[X]} (vn:v≠0) (cop:IsCoprime v u)
  (n:ℕ) (w:Fin (n+1)→F[X]) (pass:∀i,v ∣ w i→w i=0)
  (z:(∑ i:Fin (n+1),w i*u^i.val*v^(n-i.val))=0): ∀i,w i=0:=by
 induction n with
 | zero=>
  intro i
  simpa [Fin.eq_zero i] using z
 | succ n ih=>
  let w' (i:Fin (n+1)):=w i.castSucc
  let W:=∑i:Fin (n+1),w' i*u^i.val*v^(n-i.val)
  have step:W*v+w (Fin.last (n+1))*u^(n+1)=0:=by
   rw [Fin.sum_univ_castSucc] at z
   simp only [Fin.val_last,Nat.sub_self,pow_zero,mul_one] at z
   refine Eq.trans (congrArg (·+w (Fin.last (n+1))*u^(n+1)) ?_) z
   unfold W
   rw [Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro i _
   rw [Fin.val_castSucc,show n+1-i.val=n-i.val+1 by omega,pow_succ,mul_assoc]
  have wl:w (Fin.last (n+1))=0:=by
   apply pass
   apply cop.pow_right.dvd_of_dvd_mul_right (z:=u^(n+1))
   rw [eq_neg_of_add_eq_zero_right step]
   exact dvd_neg.mpr (dvd_mul_left _ _)
  rw [wl,zero_mul,add_zero] at step
  have ht:=ih w' (fun i=>pass i.castSucc) ((mul_eq_zero.mp step).resolve_right vn)
  intro i
  exact Fin.lastCases (motive:=fun i=>w i=0) wl (fun j=>ht j) i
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
  rw [map_one,see_here,pow_one,pow_zero,mul_one,one_mul]
 have e1:Packed S 1 0 c h:=by
  refine ⟨here S.e*C h-here p,?_,?_⟩
  ·apply (natDegree_sub_le _ _).trans
   apply le_trans _ cc
   apply max_le_max _ (here_deg p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (here_deg S.e) (natDegree_C h).le)
  intro R _ _ σ x y nil hJ hU he
  rw [f.ej,eval₂_add,eval₂_mul] at hJ
  simp only [pow_one,pow_zero,one_mul,map_sub,map_mul,see_here,see_eval]
  change S.e.eval₂ σ x * (h.eval₂ σ (x+y)) = _
  unfold h;rw [f.high R σ x y]
  linear_combination hJ
 obtain ⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 have dv:(S.e^S.ℓ).natDegree≤S.U.natDegree:=by rw [natDegree_pow,f.len,f.top];omega
 let I:=Fin (2^a) × Fin (2^b)
 let v:=S.e^S.ℓ
 let R (z:Fin (n+1) × I):=xy Polynomial.X h (2^a) (2^b) z.2*S.U^z.1.val*v^(n-z.1.val)
 have pk (z:Fin (n+1) × I):Packed S m (n*S.ℓ) (m*c+k) (R z):=by
  have d1:z.2.1.val≤k:=by have:=z.2.1.isLt;omega
  have d2:z.2.2.val≤m:=by have:=z.2.2.isLt;omega
  have p1:Packed S m 0 (m*c) (h^z.2.2.val):=by
   have u:=(e0.pow (m-z.2.2.val)).mul (e1.pow z.2.2.val)
   rw [one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
    ←add_mul,Nat.sub_add_cancel d2] at u
   exact u
  have p2:Packed S m 0 (m*c+k) (xy Polynomial.X h (2^a) (2^b) z.2):=by
   rw [xy,mul_comm (Polynomial.X^z.2.1.val)]
   exact (p1.shift z.2.1.val).raise (Nat.add_le_add_left d1 _)
  have u:=(p2.mul (pu.pow z.1.val)).mul (pv.pow (n-z.1.val))
  simp only [mul_zero,add_zero,zero_add] at u
  rw [←add_mul,Nat.add_sub_of_le (show z.1.val≤n by omega)] at u
  exact u
 have top (z:Fin (n+1) × I):(R z).natDegree≤k+m*D+n*S.U.natDegree:=by
  have d1:z.2.1.val≤k:=by have:=z.2.1.isLt;omega
  have d2:z.2.2.val≤m:=by have:=z.2.2.isLt;omega
  apply natDegree_mul_le.trans
  apply (Nat.add_le_add natDegree_mul_le le_rfl).trans
  rw [add_assoc]
  refine Nat.add_le_add ?_ ?_
  ·apply natDegree_mul_le.trans
   rw [natDegree_X_pow,natDegree_pow,show h.natDegree=D from hd]
   exact Nat.add_le_add d1 (Nat.mul_le_mul_right D d2)
  ·rw [natDegree_pow,natDegree_pow]
   apply le_trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ dv))
   rw [←add_mul,Nat.add_sub_of_le (show z.1.val≤n by omega)]
 have inj (w:Fin (n+1) × I→F) (ne:w≠0) :(∑ z,C (w z)*R z)≠0:=by
  let W (j:Fin (n+1)):=∑i:I,C (w (j,i))*xy Polynomial.X h (2^a) (2^b) i
  have red (j:Fin (n+1)) (e:v ∣ W j):∀i,w (j,i)=0:=by
   unfold v at e
   rw [f.len] at e
   exact independent η cert ep (fun i=>w (j,i)) e
  have pass (j) (d:v∣W j):W j=0:=by
   unfold W
   simp only [red j d,map_zero,zero_mul,Finset.sum_const_zero]
  intro zero
  have u:(∑j:Fin (n+1),W j*S.U^j.val*v^(n-j.val))=0:=by
   rw [←zero,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold W
   rw [Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro i _
   simp only [R,mul_assoc]
  have z:=layers (pow_ne_zero S.ℓ f.en) f.redU.symm n W pass u
  apply ne
  funext ⟨j,i⟩
  exact red j (by rw [z];exact dvd_zero _) i
 have nc:(m*c+k+1)*r<Fintype.card (Fin (n+1) × I):=by
  simpa only [I,Fintype.card_prod,Fintype.card_fin,ek,em] using count
 obtain ⟨g,gn,dg,w⟩:=interpolateWith S R m (n*S.ℓ) (m*c+k) r _ pk top inj (by rwa [f.len]) nc
 exact ⟨r,pos,g,gn,dg.trans_lt high,w⟩
/- Interpolation tables for nonconstant denominators. -/
namespace Pole53
set_option maxHeartbeats 4600000
private def cert61 : Certificate 7 1 high6:=
 ⟨[elt 2562227299748795566],
  [elt 7162794615518869917], by decide,by decide,by decide +kernel,by decide +kernel⟩
theorem at6_9344 (η:BF64 →+* F)
  (f:Frame S 256 8192 (linear η high6) (linear η low6) p)
  (ep:0<S.e.natDegree) (lim:S.U.natDegree≤9344):
  Cut S ((8319+164*S.U.natDegree)/256):=by
 have t:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 have hd:(linear η high6).natDegree=8192:=linear_degree η high6 13 (by decide) (by decide +kernel)
 exact Frame.poleCut53 η cert61 f hd ep 1 127 36 164 256 _
  (by decide) (by decide) (by omega) (by decide) (by decide) (by omega) (by decide)
theorem at6_10880 (η:BF64 →+* F)
  (f:Frame S 256 8192 (linear η high6) (linear η low6) p)
  (ep:0<S.e.natDegree) (lim:S.U.natDegree≤10880):
  Cut S ((8319+1*S.U.natDegree)/3):=by
 have t:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 have hd:(linear η high6).natDegree=8192:=linear_degree η high6 13 (by decide) (by decide +kernel)
 exact Frame.poleCut53 η cert61 f hd ep 1 127 42 1 3 _
  (by decide) (by decide) (by omega) (by decide) (by decide) (by omega) (by decide)
private def cert73 : Certificate 6 3 high7:=
 ⟨[elt 16521101737638755413,elt 2422357957737611825,elt 2990545450162614354],
  [elt 522772852359635064,elt 14325103950853898170,elt 11365852732186767204], by decide,by decide,by decide +kernel,by decide +kernel⟩
theorem at7_6400 (η:BF64 →+* F)
  (f:Frame S 512 4096 (linear η high7) (linear η low7) p)
  (ep:0<S.e.natDegree) (lim:S.U.natDegree≤6400):
  Cut S ((28735+148*S.U.natDegree)/512):=by
 have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 have hd:(linear η high7).natDegree=4096:=linear_degree η high7 12 (by decide) (by decide +kernel)
 exact Frame.poleCut53 η cert73 f hd ep 7 63 12 148 512 _
  (by decide) (by decide) (by omega) (by decide) (by decide) (by omega) (by decide)
private def cert84 : Certificate 6 4 high8:=
 ⟨[elt 8542211722908621158,elt 10187867019154914841,elt 11861957741012952159,elt 14513158262217778723],
  [elt 13311555161612622764,elt 11907540216788691547,elt 4127530190234881313,elt 1947129985300564261], by decide,by decide,by decide +kernel,by decide +kernel⟩
theorem at8_2560 (η:BF64 →+* F)
  (f:Frame S 1024 2048 (linear η high8) (linear η low8) p)
  (ep:0<S.e.natDegree) (lim:S.U.natDegree≤2560):
  Cut S ((30783+94*S.U.natDegree)/1024):=by
 have t:S.U.natDegree=max (1024*S.e.natDegree+512) (1024*p.natDegree):=f.top
 have hd:(linear η high8).natDegree=2048:=linear_degree η high8 11 (by decide) (by decide +kernel)
 exact Frame.poleCut53 η cert84 f hd ep 15 63 2 94 1024 _
  (by decide) (by decide) (by omega) (by decide) (by decide) (by omega) (by decide)
theorem at8_5120 (η:BF64 →+* F)
  (f:Frame S 1024 2048 (linear η high8) (linear η low8) p)
  (ep:0<S.e.natDegree) (lim:S.U.natDegree≤5120):
  Cut S ((30783+139*S.U.natDegree)/1024):=by
 have t:S.U.natDegree=max (1024*S.e.natDegree+512) (1024*p.natDegree):=f.top
 have hd:(linear η high8).natDegree=2048:=linear_degree η high8 11 (by decide) (by decide +kernel)
 exact Frame.poleCut53 η cert84 f hd ep 15 63 5 139 1024 _
  (by decide) (by decide) (by omega) (by decide) (by decide) (by omega) (by decide)
private def cert95 : Certificate 6 5 high9:=
 ⟨[elt 3348391879536572598,elt 3678514060265569777,elt 15922918161983411569,elt 6456572746628595978,elt 6557172239744273133],
  [elt 9645992113161801127,elt 17795464645159555065,elt 11914166502144694313,elt 3464093762842752825,elt 11082509646057139594], by decide,by decide,by decide +kernel,by decide +kernel⟩
theorem at9_4096 (η:BF64 →+* F)
  (f:Frame S 2048 1024 (linear η high9) (linear η low9) p)
  (ep:0<S.e.natDegree) (lim:S.U.natDegree≤4096):
  Cut S ((31807+126*S.U.natDegree)/2048):=by
 have t:S.U.natDegree=max (2048*S.e.natDegree+1024) (2048*p.natDegree):=f.top
 have hd:(linear η high9).natDegree=1024:=linear_degree η high9 10 (by decide) (by decide +kernel)
 exact Frame.poleCut53 η cert95 f hd ep 31 63 2 126 2048 _
  (by decide) (by decide) (by omega) (by decide) (by decide) (by omega) (by decide)
end Pole53
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
