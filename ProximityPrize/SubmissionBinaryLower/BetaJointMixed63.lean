import ProximityPrize.SubmissionBinaryLower.GroupOfZ45Jet
set_option Elab.async false
set_option maxRecDepth 6100
set_option maxHeartbeats 2600000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial B6444Field
open scoped BigOperators Classical
noncomputable section
namespace JointMixed63
variable {F:Type} [Field F] [CharP F 2] {S:Source F}
variable {a b c P D:ℕ} {p q h l:F[X]}
private theorem plain (pk:Packed S a b c p) (e:S.e.natDegree=0) (en:S.e≠0):
  Packed S 0 0 c p:=by
 obtain ⟨z,hz⟩:=natDegree_eq_zero.mp e
 have zn:z≠0:=by intro hc;apply en;rw[←hz,hc,map_zero]
 obtain ⟨W,dw,hw⟩:=pk
 refine ⟨C (C ((z^a)⁻¹*z^b))*W,(natDegree_C_mul_le _ _).trans dw,?_⟩
 intro R _ _ σ x y nil hJ hU he
 have v:=hw R σ x y nil hJ hU he
 rw[←hz,eval₂_C] at v
 rw[pow_zero,one_mul,one_mul,map_mul,see_scalar,map_mul,map_pow,mul_assoc,←v,
  ←map_pow,←mul_assoc,←map_mul,inv_mul_cancel₀ (pow_ne_zero _ zn),map_one,one_mul]
private theorem axis (pk:Packed S 0 0 c p) {n:ℕ} (dn:p.natDegree=n) (pos:0<n):
  Axis S 0 0 c 0 n:=by
 have pn:p≠0:=by intro z;rw[z,natDegree_zero] at dn;omega
 exact ⟨⟨1,one_ne_zero,natDegree_one,by simpa using (Packed.const S 1).raise (Nat.zero_le c)⟩,
     ⟨p,pn,by omega,pk⟩⟩
private theorem trim {n:ℕ} (nz:q.coeff n≠0) (p:F[X]):
  ∃ z:F,(p+C z*q).coeff n=0:=by
 exact ⟨-p.coeff n/q.coeff n,by rw[coeff_add,coeff_C_mul,div_mul_cancel₀ _ nz,add_neg_cancel]⟩
private theorem topHit {n:ℕ} (dn:p.natDegree=n) (pos:0<n):p.coeff n≠0:=by
 subst n
 apply leadingCoeff_ne_zero.mpr
 intro z
 rw[z,natDegree_zero] at pos
 omega
private theorem powHit (p:F[X]) (r j:ℕ) (ne:p.coeff r≠0):
  (p^(2^j)).coeff (r*2^j)≠0:=by
 have eq:p=∑ n∈p.support,monomial n (p.coeff n):=p.sum_monomial_eq.symm
 rw[eq,sum_pow_char_pow,finsetSum_coeff,Finset.sum_eq_single r]
 ·rw[monomial_pow,coeff_monomial,Finsupp.single_eq_same]
  exact pow_ne_zero _ ne
 ·intro x _ nx
  have dif:x*2^j≠r*2^j:=fun h=>nx (Nat.eq_of_mul_eq_mul_right (by positivity) h)
  rw[monomial_pow,coeff_monomial,Finsupp.single_eq_of_ne dif.symm]
 exact fun h=>False.elim (h (mem_support_iff.mpr ne))
private theorem jbit (f:Frame S P D h l p) (e:S.e.natDegree=0)
  (sp:Sparse h) {j:ℕ} (lo:p.natDegree<j) (ne:S.J.coeff j≠0):∃ k,j=2^k:=by
 obtain ⟨z,hz⟩:=natDegree_eq_zero.mp e
 rw[f.ej,←hz,coeff_add,coeff_mul_C,coeff_eq_zero_of_natDegree_lt lo,add_zero] at ne
 exact sp j (by omega) (left_ne_zero_of_mul ne)
private theorem ubit (f:Frame S P D h l p) (e:S.e.natDegree=0)
  {i:ℕ} (pow:P=2^i) {j:ℕ} (lo:l.natDegree<j) (ne:S.U.coeff j≠0):P∣j:=by
 have lt:(l*S.e^S.ℓ).natDegree<j:=natDegree_mul_le.trans_lt (by rw[natDegree_pow,e];omega)
 rw[f.eu,coeff_add,coeff_eq_zero_of_natDegree_lt lt,zero_add,f.len,pow] at ne
 obtain ⟨k,hk,_⟩:=support_pow _ _ _ ne
 exact ⟨k,by rw[pow,hk,Nat.mul_comm]⟩
private theorem uhit (f:Frame S P D h l p) (e:S.e.natDegree=0)
  {i:ℕ} (pow:P=2^i) (lo:l.natDegree<3*P) (ne:p.coeff 3≠0):S.U.coeff (3*P)≠0:=by
 have lt:(l*S.e^S.ℓ).natDegree<3*P:=natDegree_mul_le.trans_lt (by rw[natDegree_pow,e];omega)
 rw[f.eu,coeff_add,coeff_eq_zero_of_natDegree_lt lt,zero_add,f.len,pow]
 exact powHit p 3 i ne

private def Aligned (q:F[X]):Prop := ∀ i : ℕ, 4096 < i → q.coeff i ≠ 0 → 256 ∣ i

private theorem Aligned.plus {u v:F[X]} (a:Aligned u) (b:Aligned v):Aligned (u+v):=by
 intro i hi nz
 rw[coeff_add] at nz
 by_cases hu:u.coeff i=0
 ·exact b i hi (by simpa only [hu,zero_add] using nz)
 exact a i hi hu

private theorem Aligned.scale {u:F[X]} (a:Aligned u) (y:F):Aligned (C y*u):=by
 intro i hi nz
 rw[coeff_C_mul] at nz
 exact a i hi (right_ne_zero_of_mul nz)

private theorem Aligned.small {u:F[X]} (a:u.natDegree≤4096):Aligned u:=by
 intro i hi nz
 exact False.elim (nz (coeff_eq_zero_of_natDegree_lt (a.trans_lt hi)))

private theorem Aligned.power (u:F[X]):Aligned (u^256):=by
 intro i _ nz
 obtain ⟨s,hs,_⟩:=support_pow u 8 i nz
 exact ⟨s,by omega⟩

private theorem Aligned.iterate (u:F[X]) (j:ℕ):Aligned ((u^256)^j):=by
 rw[←pow_mul,Nat.mul_comm,pow_mul]
 exact Aligned.power _

variable (η:BF64 →+* F)
local notation "Hi" => (linear η high6)
local notation "Lo" => (linear η low6)

/-- The two readings at 64 and 128 cancel Lo but detect Lo squared. -/
private def probe:List BF64:=[elt 2627256842609167987,elt 12386826283731707369]

private theorem residual {z b:F} (zn:z≠0) (bn:b≠0) (c:F) :
 ∃ v:F, let Q:=C b*(C z*Lo)^2+C c*(C z*Lo)+C v*Polynomial.X^256
        64≤Q.natDegree ∧ Q.natDegree<256:=by
 have dl:(Lo).natDegree≤128:=linear_degree_le η low6 7 (by decide)
 let zterm:=C z*Lo
 have dz:zterm.natDegree≤128:=(natDegree_C_mul_le _ _).trans dl
 have dx:(Polynomial.X^256:F[X]).natDegree=256:=by rw[natDegree_X_pow]
 obtain ⟨v,cut⟩:=trim (topHit dx (by decide)) (C b*zterm^2+C c*zterm)
 let Q:=C b*zterm^2+C c*zterm+C v*Polynomial.X^256
 have dl0:readVec η 6 probe Lo=0:=by
  rw[read_linear,show dot 6 probe low6=0 by decide +kernel,map_zero]
 have dl1:readVec η 6 probe (Lo^2)≠0:=by
  change readVec η 6 probe (Lo^(2^1))≠0
  rw[linear_shift,read_linear]
  exact (map_ne_zero η).mpr (by decide +kernel)
 have drop:readVec η 6 probe (Polynomial.X^256:F[X])=0:=by
  norm_num [probe,readVec,coeff_X_pow]
 have test:readVec η 6 probe Q≠0:=by
  have eq:zterm^2=C (z^2)*Lo^2:=by unfold zterm;rw[mul_pow,map_pow]
  have z0:readVec η 6 probe zterm=0:=by unfold zterm;rw[read_scale,dl0,mul_zero]
  unfold Q
  rw[eq]
  simp only [read_add,read_scale,z0,drop,mul_zero,add_zero]
  exact mul_ne_zero bn (mul_ne_zero (pow_ne_zero _ zn) dl1)
 refine ⟨v,?_,?_⟩
 ·change 64≤Q.natDegree
  by_contra! sm
  apply test
  rw[←read_zero η 6 probe]
  apply read_agree
  intro j lo _
  have hj:64≤(2:ℕ)^j:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) lo
  rw[coeff_zero]
  exact coeff_eq_zero_of_natDegree_lt (by omega)
 change Q.natDegree<256
 have hi:Q.natDegree≤256:=by
  refine (natDegree_add_le _ _).trans (max_le ?_ ((natDegree_C_mul_le _ _).trans dx.le))
  refine (natDegree_add_le _ _).trans (max_le ?_ ((natDegree_C_mul_le _ _).trans (by omega)))
  apply (natDegree_C_mul_le _ _).trans
  rw[natDegree_pow];omega
 by_contra! bad
 exact topHit (show Q.natDegree=256 by omega) (by decide) cut

/-- First remove the leading degree 8192. The cubic term forces degree 6144. -/
private theorem firstStep (f:Frame S 256 8192 Hi Lo p)
  (e:S.e.natDegree=0) (d:p.natDegree=4) (nz:p.coeff 3≠0)
  (du:S.U.natDegree=1024):
  ∃ a:F,(S.J+C a*S.U^8).natDegree=6144 ∧ Aligned (S.J+C a*S.U^8):=by
 have dj:S.J.natDegree=8192:=by rw[f.jd,e,zero_add]
 have dx:(S.U^8).natDegree=8192:=by rw[natDegree_pow,du]
 obtain ⟨a,cut⟩:=trim (topHit dx (by decide)) S.J
 have an:a≠0:=by
  intro z
  rw[z,map_zero,zero_mul,add_zero] at cut
  exact topHit dj (by decide) cut
 have sj:∀ j,4096<j→S.J.coeff j≠0→j=8192:=by
  intro j lo hit
  have lk:=le_natDegree_of_ne_zero hit
  by_contra ne
  exact power_gap 12 j lo (by omega) (jbit f e (sparse_linear η high6) (by omega) hit)
 have dl:(Lo).natDegree≤128:=linear_degree_le η low6 7 (by decide)
 have sx:∀ j,4096<j→(S.U^8).coeff j≠0→j=6144∨j=8192:=by
  intro j lo hit
  obtain ⟨k,hk,nk⟩:=support_pow S.U 3 j hit
  have lk:=le_natDegree_of_ne_zero nk
  have dk:=ubit f e (i:=8) (by decide) (by omega) nk
  omega
 have hu:S.U.coeff 768≠0:=uhit f e (i:=8) (by decide) (by omega) nz
 have hit:(S.U^8).coeff 6144≠0:=powHit S.U 768 3 hu
 have high:∀ j,4096<j→(S.J+C a*S.U^8).coeff j≠0→j=6144:=by
  intro j lo hn
  have ne:j≠8192:=by intro je;subst j;exact hn cut
  have hj:S.J.coeff j=0:=by by_contra h;exact ne (sj j lo h)
  rw[coeff_add,hj,zero_add,coeff_C_mul] at hn
  exact (sx j lo (right_ne_zero_of_mul hn)).resolve_right ne
 refine ⟨a,le_antisymm ?_ ?_,?_⟩
 ·apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_contra h
  have v:=high j (by omega) h
  omega
 ·apply le_natDegree_of_ne_zero
  have hj:S.J.coeff 6144=0:=by by_contra h;have v:=sj _ (by decide) h;omega
  rw[coeff_add,hj,zero_add,coeff_C_mul]
  exact mul_ne_zero an hit
 intro j lo hn
 rw[high j lo hn];decide

/-- Away from multiples of 256, the only large terms come from the two low pieces. -/
private theorem alignedSplit (u y t:F[X]) (b c v:F) (a:F[X])
  (eu:u=t+y^256) (dt:t.natDegree≤128) (du:u.natDegree=1024) (al:Aligned a) :
  ∃ D:F[X],Aligned D ∧ a+C b*u^6+C c*u^5 =
    D+(y^256)^4*(C b*t^2+C c*t+C v*Polynomial.X^256):=by
 let H:=t^4*(C b*u^2+C c*u)
 have lh:H.natDegree≤4096:=by
  have m:(C b*u^2+C c*u).natDegree≤2048:=by
   apply (natDegree_add_le _ _).trans
   apply max_le
   ·apply (natDegree_C_mul_le _ _).trans
    rw[natDegree_pow,du]
   exact (natDegree_C_mul_le _ _).trans (by omega)
  unfold H
  apply natDegree_mul_le.trans
  rw[natDegree_pow]
  omega
 have ax:Aligned ((y^256)^4*Polynomial.X^256):=by
  rw[←pow_mul,Nat.mul_comm 256,pow_mul,←mul_pow]
  exact Aligned.power _
 let D:=a+H+C b*(y^256)^6+C c*(y^256)^5+C (-v)*((y^256)^4*Polynomial.X^256)
 have ok:Aligned D:=(((al.plus (Aligned.small lh)).plus
   ((Aligned.iterate y 6).scale b)).plus ((Aligned.iterate y 5).scale c)).plus (ax.scale (-v))
 refine ⟨D,ok,?_⟩
 have u4:u^4=t^4+(y^256)^4:=by
  rw[eu]
  exact add_pow_char_pow _ _ 2 2
 have u2:u^2=t^2+(y^256)^2:=by rw[eu,add_pow_char _ _ 2]
 have e6:u^6=u^4*u^2:=by rw[←pow_add]
 have e5:u^5=u^4*u:=pow_succ _ _
 unfold D H
 rw[e6,e5,u4,u2,eu,map_neg]
 ring

private theorem band {W D Q:F[X]} (al:Aligned D) (eq:W=D+Q)
  (low:4160≤Q.natDegree) (hi:Q.natDegree<4352)
  (top:W.natDegree≤6144) (miss:W.coeff 6144=0) (skip:W.coeff 5120=0):
  4160≤W.natDegree ∧ W.natDegree≤4864 ∨
  5376≤W.natDegree ∧ W.natDegree≤5888:=by
 by_cases sm:D.natDegree<Q.natDegree
 ·rw[eq,natDegree_add_eq_right_of_natDegree_lt sm]
  omega
 have dv:=al D.natDegree (by omega) (topHit rfl (by omega))
 have big:Q.natDegree<D.natDegree:=by omega
 have wd:W.natDegree=D.natDegree:=by rw[eq,natDegree_add_eq_left_of_natDegree_lt big]
 have n6:W.natDegree≠6144:=fun e=>topHit e (by decide) miss
 have n5:W.natDegree≠5120:=fun e=>topHit e (by decide) skip
 omega

private theorem offset4 (f:Frame S 256 8192 Hi Lo p)
  (e:S.e.natDegree=0) (d:p.natDegree=4) (nz:p.coeff 3≠0)
  (du:S.U.natDegree=1024) :
  ∃ V:ℕ,(4160≤V∧V≤4864∨5376≤V∧V≤5888)∧Axis S 0 0 4 0 V:=by
 obtain ⟨a,da,al⟩:=firstStep η f e d nz du
 let A:=S.J+C a*S.U^8
 have d6:(S.U^6).natDegree=6144:=by rw[natDegree_pow,du]
 have d5:(S.U^5).natDegree=5120:=by rw[natDegree_pow,du]
 obtain ⟨b,cut⟩:=trim (topHit d6 (by decide)) A
 have bn:b≠0:=by
  intro z
  rw[z,map_zero,zero_mul,add_zero] at cut
  exact topHit da (by decide) cut
 obtain ⟨c,skip⟩:=trim (topHit d5 (by decide)) (A+C b*S.U^6)
 let W:=A+C b*S.U^6+C c*S.U^5
 have top:W.natDegree≤6144:=by
  apply (natDegree_add_le _ _).trans
  apply max_le
  ·exact (natDegree_add_le _ _).trans (max_le da.le ((natDegree_C_mul_le _ _).trans d6.le))
  exact (natDegree_C_mul_le _ _).trans (by omega)
 have miss:W.coeff 6144=0:=by
  unfold W
  rw[coeff_add,cut,coeff_C_mul,coeff_eq_zero_of_natDegree_lt (by omega : (S.U^5).natDegree<6144),mul_zero,zero_add]
 obtain ⟨z,hz⟩:=natDegree_eq_zero.mp e
 have zn:z≠0:=by intro h;apply f.en;rw[←hz,h,map_zero]
 let zterm:=C (z^256)*Lo
 have dz:zterm.natDegree≤128:=(natDegree_C_mul_le _ _).trans (linear_degree_le η low6 7 (by decide))
 have eu:S.U=zterm+p^256:=by
  unfold zterm
  rw[f.eu,f.len,←hz,map_pow,mul_comm Lo]
 obtain ⟨v,lq,hq⟩:=residual η (pow_ne_zero 256 zn) bn c
 let Q:=C b*zterm^2+C c*zterm+C v*Polynomial.X^256
 have qn:Q≠0:=by
  change 64≤Q.natDegree at lq
  intro h
  rw[h,natDegree_zero] at lq
  omega
 obtain ⟨D,ok,eq⟩:=alignedSplit S.U p zterm b c v A eu dz du al
 have dn:p≠0:=by intro h;rw[h,natDegree_zero] at d;omega
 have big:((p^256)^4*Q).natDegree=4096+Q.natDegree:=by
  rw[natDegree_mul (pow_ne_zero _ (pow_ne_zero _ dn)) qn,natDegree_pow,natDegree_pow,d]
 change 64≤Q.natDegree at lq
 change Q.natDegree<256 at hq
 change W=D+(p^256)^4*Q at eq
 have window:=band ok eq (by rw[big];omega) (by rw[big];omega) top miss skip
 obtain ⟨pack,_,pu,_⟩:=f.pack (c:=4) (by omega)
 have x:=plain pack e f.en
 have y:=plain pu e f.en
 have py (i:ℕ):Packed S 0 0 4 (S.U^i):=by
  have w:=y.pow i
  simp only[Nat.mul_zero] at w
  exact w.raise (by decide)
 have pw:Packed S 0 0 4 W:=((x.add ((py 8).scale a)).add ((py 6).scale b)).add ((py 5).scale c)
 exact ⟨W.natDegree,window,axis pw rfl (by omega)⟩

theorem mixed4_63 (f:Frame S 256 8192 Hi Lo p)
  (e:S.e.natDegree=0) (d:p.natDegree=4) (nz:p.coeff 3≠0):Cut S 768:=by
 have du:S.U.natDegree=1024:=by have t:=f.top;omega
 have u:=(f.axes e (T:=1024) (c:=4) (by omega) (by omega)).2
 obtain ⟨V,window,v⟩:=offset4 η f e d nz du
 apply grid u v (flat S) 80 1 0 31 143 _ (by decide) (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have hj:j.val=0∨j.val=1:=by omega
  have hj':j'.val=0∨j'.val=1:=by omega
  rcases hj with hj|hj<;>rcases hj' with hj'|hj' <;>
   simp only[hj,hj'] at eq<;>ext<;>dsimp only<;>omega
 ·omega
 ·decide
end JointMixed63
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
