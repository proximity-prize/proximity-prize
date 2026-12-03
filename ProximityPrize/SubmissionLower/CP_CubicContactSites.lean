import ProximityPrize.SubmissionLower.CP_CubicContactCharts
set_option Elab.async false


section Port_MixedCubicLayer

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
namespace Research6977.MixedCubicLayer
noncomputable section
open Finset Polynomial K1_14
open scoped Polynomial Classical

/-- P encodes the coefficients of Y^i V^(B-i) in a homogeneous block. -/
def homogeneous {R S:Type*} [CommRing R] [CommRing S] (f:R→+*S) (B:ℕ) (P:R[X]) (y v:S):S:=
  ∑ i∈range (B+1),f (P.coeff i)*y^i*v^(B-i)

private theorem quotient_value {R S:Type*} [CommRing R] [Field S] (f:R→+*S) (B:ℕ) (P:R[X])
    (size:P.natDegree≤B) (y v:S) (nv:v≠0):homogeneous f B P y v=v^B*P.eval₂ f (y/v):=by
  rw [homogeneous,eval₂_eq_sum_range' f (Nat.lt_succ_of_le size) (y/v),mul_sum]
  apply sum_congr rfl;intro i hi
  have cap:i≤B:=Nat.le_of_lt_succ (mem_range.mp hi)
  have eq:y=v*(y/v):=by field_simp
  conv_lhs => rw [eq,mul_pow]
  calc _=(v^i*v^(B-i))*(f (P.coeff i)*(y/v)^i):=by ring
       _=_:=by rw [←pow_add,Nat.add_sub_of_le cap]

/-- The change Y ↦ Y−uV is triangular with diagonal one on each complete
homogeneous block. The identity holds over the integral chart. -/
theorem change_basis {R S:Type*} [CommRing R] [CommRing S] [IsDomain S] (f:R→+*S) (B:ℕ) (P:R[X])
    (size:P.natDegree≤B) (u:R) (y v:S) (nv:v≠0):
    homogeneous f B P y v=homogeneous f B (taylor u P) (y-f u*v) v:=by
  let j:=algebraMap S (FractionRing S)
  have inj:Function.Injective j:=IsFractionRing.injective ..
  have live:j v≠0:=fun h=>nv (inj (h.trans (map_zero j).symm))
  have map_h (Q:R[X]) (x:S):j (homogeneous f B Q x v)=homogeneous (j.comp f) B Q (j x) (j v):=by
    simp only [homogeneous,map_sum,map_mul,map_pow,RingHom.comp_apply]
  apply inj
  rw [map_h,map_h,quotient_value _ _ _ size _ _ live,quotient_value _ _ _ ((natDegree_taylor ..).le.trans size) _ _ live]
  congr 1
  rw [←eval_map,←eval_map,Polynomial.map_taylor,taylor_eval,map_sub,map_mul]
  congr 1;change j y/j v=(j y-j (f u)*j v)/j v+j (f u);field_simp;ring

abbrev plane:=L[X][X]
abbrev chartRing:=MvPolynomial (Fin 2) L[X]
abbrev coeffMap:plane→+*chartRing[X]:=mapRingHom MvPolynomial.C
private abbrev invStep (k:ℕ):plane:=C (C ((k:L)⁻¹))*Polynomial.X
abbrev U:chartRing[X]:=C (MvPolynomial.X 0)
abbrev W:chartRing[X]:=C (MvPolynomial.X 1)
abbrev h:chartRing[X]:=Polynomial.X
def y (k:ℕ):chartRing[X]:=h^k*U
def slope (k:ℕ):chartRing[X]:=(k:chartRing[X])*h^(k-1)*U+h^k*W

private theorem residual (k:ℕ) (kp:0<k) (unit:(k:L)≠0):
    y k-coeffMap (invStep k)*slope k= -(C (MvPolynomial.C (C ((k:L)⁻¹))):chartRing[X])*h^(k+1)*W:=by
  let u:chartRing[X]:=C (MvPolynomial.C (C ((k:L)⁻¹)))
  have cancel:u*(k:chartRing[X])=1:=by
    let c:L→+*chartRing[X]:=Polynomial.C.comp (MvPolynomial.C.comp Polynomial.C)
    change c ((k:L)⁻¹)*(k:chartRing[X])=_
    rw [←map_natCast c k,←map_mul,inv_mul_cancel₀ unit,map_one]
  have shift:coeffMap (invStep k)=u*h:=by simp only [coe_mapRingHom,invStep,Polynomial.map_mul,Polynomial.map_C,map_X];rfl
  have ex:h*h^(k-1)=h^k:=by rw [←pow_succ',Nat.sub_add_cancel kp]
  unfold y slope;rw [shift,pow_succ]
  linear_combination -(h*h^(k-1)*U)*cancel - U*ex

def slots (k r q B i:ℕ):ℕ:=k*r+B-(k*q+2*i)

/-- Centred coefficients are polynomials in the tag and in physical
displacement. These are precisely the scalar coefficient tests at a layer. -/
abbrev Tests (k r q B U₀:ℕ):= (i:Fin (B+1))→Fin (slots k r q B i.val)→Fin (U₀+1)→L
def tests (k r q B U₀:ℕ):Polynomial plane →ₗ[L] Tests k r q B U₀ where
  toFun P i s t:=((((taylor (invStep k) P).coeff i).coeff s).coeff t)
  map_add' a b:=by funext i s t;simp
  map_smul' c a:=by funext i s t;simp [Algebra.smul_def]

theorem dimension (k r q l U₀:ℕ):
    Module.finrank L (Tests k r q (min q l) U₀)=(U₀+1)*TraceLineArithmetic.layer l k r q:=by
  simp only [Tests,Module.finrank_pi_fintype,Module.finrank_self,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,Nat.mul_one,
    TraceLineArithmetic.layer,←Fin.sum_univ_eq_sum_range]
  rw [Finset.mul_sum];apply sum_congr rfl;intro i _
  exact Nat.mul_comm ..

private theorem width_after (k:ℕ) (P:Polynomial plane) (U₀:ℕ)
    (cap:∀ j,(Bivariate.swap (P.coeff j)).natDegree≤U₀) (i a:ℕ):
    (((taylor (invStep k) P).coeff i).coeff a).natDegree≤U₀:=by
  have shift:(Bivariate.swap (invStep k)).natDegree=0:=by
    rw [invStep,map_mul,Bivariate.swap_C_C,Bivariate.swap_Y,←Polynomial.C_mul,natDegree_C]
  rw [taylor_coeff]
  apply (CurvatureSquares.coeff_height _ a).trans
  change (Bivariate.swap ((hasseDeriv i P).eval (invStep k))).natDegree≤U₀
  rw [eval_eq_sum_range,map_sum];apply natDegree_sum_le_of_forall_le;intro m _
  rw [Polynomial.hasseDeriv_coeff,map_mul,map_pow]
  apply natDegree_mul_le.trans;rw [natDegree_pow,shift,mul_zero,add_zero]
  rw [map_mul,map_natCast]
  exact natDegree_mul_le.trans (by rw [natDegree_natCast,zero_add];exact cap _)

theorem test_divisibility (k r q B U₀:ℕ) (P:Polynomial plane)
    (bounds:∀ i,(Bivariate.swap (P.coeff i)).natDegree≤U₀) (zero:tests k r q B U₀ P=0) (i:ℕ) (lim:i≤B):
    Polynomial.X^(slots k r q B i)∣(taylor (invStep k) P).coeff i:=by
  apply X_pow_dvd_iff.mpr;intro a ha
  apply AddMonoidAlgebra.ext;apply DFunLike.ext;intro t
  by_cases small:t≤U₀
  · exact congrFun (congrFun (congrFun zero ⟨i,by omega⟩) ⟨a,ha⟩) ⟨t,by omega⟩
  · rw [coeff_zero];exact coeff_eq_zero_of_natDegree_lt ((width_after k P U₀ bounds i a).trans_lt (by omega))

/-- Inverting the order-one Taylor test restores the original coefficient
with at most B powers of physical displacement lost in the entire layer. -/
theorem restore_coefficient (r q B U₀:ℕ) (P:Polynomial plane) (cap:P.natDegree≤B)
    (bounds:∀ i,(Bivariate.swap (P.coeff i)).natDegree≤U₀) (zero:tests 1 r q B U₀ P=0)
    (i:ℕ) (small:i≤B):
    Polynomial.X^(r-q-i)∣P.coeff i:=by
  let T:=taylor (invStep 1) P
  have back:taylor (-Polynomial.X:plane) T=P:=by simp [T,invStep,taylor_taylor]
  rw [←back,taylor_coeff,eval_eq_sum_range];apply dvd_sum;intro h _
  rw [hasseDeriv_coeff]
  by_cases ht:h+i≤B
  · have d:=test_divisibility 1 r q B U₀ P bounds zero (h+i) ht
    change Polynomial.X ^ (slots 1 r q B (h+i))∣T.coeff (h+i) at d
    have power:Polynomial.X^h∣(-Polynomial.X:plane)^h:=by
      rw [neg_pow (Polynomial.X:plane) h];exact dvd_mul_left ..
    have credit:=mul_dvd_mul (dvd_mul_of_dvd_right d ((Nat.choose (h+i) i):plane)) power
    rw [←pow_add] at credit
    apply (pow_dvd_pow Polynomial.X _).trans credit
    unfold slots;simp only [one_mul];omega
  · have top:T.natDegree≤B:=(natDegree_taylor ..).le.trans cap
    rw [coeff_eq_zero_of_natDegree_lt (top.trans_lt (by omega)),mul_zero,zero_mul];exact dvd_zero _

/-- Vanishing of the counted scalar coordinates gives contact in the
generic pole chart. The two free jet variables stay independent. -/
theorem contact (k r q l U₀:ℕ) (kp:0<k) (nonzero:(k:L)≠0) (P:Polynomial plane)
    (size:P.natDegree≤min q l) (bounds:∀ i,(Bivariate.swap (P.coeff i)).natDegree≤U₀)
    (zero:tests k r q (min q l) U₀ P=0):
    h^(k*r)∣(y k)^(q-min q l)*homogeneous coeffMap (min q l) P (y k) (slope k):=by
  let B:=min q l
  have nontriv:slope k≠0:=by
    let pick:=MvPolynomial.eval₂Hom (Polynomial.C:L[X]→+*plane) (![0,1]:Fin 2→plane)
    let f:chartRing[X]→+*plane:=eval₂RingHom pick Polynomial.X
    have test:f (slope k)=Polynomial.X^k:=by simp [f,pick,slope,U,W,h]
    intro bad;rw [bad,map_zero] at test;exact (pow_ne_zero k Polynomial.X_ne_zero) test.symm
  have id:=change_basis (R:=plane) (S:=Polynomial chartRing) coeffMap (min q l) P size (invStep k) (y k) (slope k) nontriv
  rw [id,residual k kp nonzero,homogeneous,mul_sum]
  apply Finset.dvd_sum;intro i hi
  have lim:i≤B:=Nat.le_of_lt_succ (mem_range.mp hi)
  let n:=slots k r q B i
  let c:=(taylor (invStep k) P).coeff i
  have cut:Polynomial.X^n∣c:=test_divisibility k r q B U₀ P bounds zero i lim
  have divc:h^n∣coeffMap c:=by simpa only [coe_mapRingHom,Polynomial.map_pow,map_X] using map_dvd coeffMap cut
  have divy:h^k∣y k:=dvd_mul_right ..
  have divv:h^(k-1)∣slope k:=by
    unfold slope;apply dvd_add
    · exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
    · exact dvd_mul_of_dvd_left (pow_dvd_pow h (Nat.sub_le ..)) _
  have du:h^(k+1)∣-(C (MvPolynomial.C (C ((k:L)⁻¹))):chartRing[X])*h^(k+1)*W:=dvd_mul_of_dvd_left (dvd_mul_left ..) _
  have credit:=mul_dvd_mul (pow_dvd_pow_of_dvd divy (q-B))
    (mul_dvd_mul (mul_dvd_mul divc (pow_dvd_pow_of_dvd du i)) (pow_dvd_pow_of_dvd divv (B-i)))
  rw [←pow_mul,←pow_mul,←pow_mul,←pow_add,←pow_add,←pow_add] at credit
  apply (pow_dvd_pow h _).trans credit
  have qb:B≤q:=min_le_left ..
  have a:=Nat.sub_add_cancel qb;have b:=Nat.sub_add_cancel lim;have c':=Nat.sub_add_cancel kp
  have defn:k*r+B≤n+(k*q+2*i):=by dsimp [n,slots];omega
  nlinarith only [defn,congrArg (k*·) a,congrArg (k*·) b,congrArg (·*(B-i)) c',b]

#print axioms contact
#print axioms change_basis
#print axioms dimension
end
end Research6977.MixedCubicLayer

end Port_MixedCubicLayer

section Port_MixedCubicFibre

set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Research6977.MixedCubicFibre
noncomputable section
open Finset Polynomial K1_14
open scoped Polynomial Classical Pointwise
abbrev Poly:=MvPolynomial (Fin 3) L
private abbrev Mon:=Fin 3→₀ℕ
def exponents (B l u:ℕ):Set Mon:={m | m 0+m 1≤B ∧ m 1≤l ∧ m 2≤u}
abbrev Box (B l u:ℕ):=MvPolynomial.restrictSupport L (exponents B l u)
abbrev Slots (B l u:ℕ):= (j:Fin (l+1)) × Fin (B+1-j.val) × Fin (u+1)

private def index (B l u:ℕ):exponents B l u ≃ Slots B l u where
  toFun m:=⟨⟨m.val 1,by have:=m.property.2.1;omega⟩,⟨m.val 0,by change m.val 0<B+1-m.val 1;have:=m.property.1;omega⟩,⟨m.val 2,by have:=m.property.2.2;omega⟩⟩
  invFun j:=⟨Finsupp.equivFunOnFinite.symm (![j.2.1.val,j.1.val,j.2.2.val]:Fin 3→ℕ),by
    obtain ⟨b,a,t⟩:=j
    change a.val+b.val≤B ∧ b.val≤l ∧ t.val≤u
    have:=a.isLt;have:=b.isLt;have:=t.isLt
    by_cases small:b.val≤B <;> omega⟩
  left_inv m:=by apply Subtype.ext;ext i;fin_cases i <;> rfl
  right_inv j:=by obtain ⟨b,a,t⟩:=j;rfl

instance finiteExponents (B l u:ℕ):Fintype (exponents B l u):=Fintype.ofEquiv _ (index B l u).symm
instance finiteBox (B l u:ℕ):FiniteDimensional L (Box B l u):=Module.Finite.of_basis (MvPolynomial.basisRestrictSupport L (exponents B l u))

theorem dimension (B l u:ℕ):Module.finrank L (Box B l u)=count B l u:=by
  rw [Module.finrank_eq_card_basis (MvPolynomial.basisRestrictSupport L (exponents B l u)),Fintype.card_congr (index B l u)]
  simp only [Slots,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,count,←Fin.sum_univ_eq_sum_range,Finset.sum_mul]

theorem mul_in_box {B b J l U v:ℕ} {P G:Poly} (regular:P∈Box B J U) (equation:G∈Box b l v):
    G*P∈Box (b+B) (l+J) (v+U):=by
  change ↑(G*P).support⊆exponents _ _ _;intro m mem
  obtain ⟨a,ha,z,hz,rfl⟩:=Finset.mem_add.mp (MvPolynomial.support_mul G P mem)
  change ↑G.support⊆exponents b l v at equation
  obtain ⟨a₁,a₂,a₃⟩:=equation ha
  change ↑P.support⊆exponents B J U at regular
  obtain ⟨b₁,b₂,b₃⟩:=regular hz
  change _+_≤_ ∧ _≤_ ∧ _≤_;simp only [Finsupp.add_apply];omega

def multiples (G:Poly) (B l U:ℕ):Submodule L (Box B l U) where
  carrier:={f | G∣f.val}
  zero_mem':=dvd_zero _
  add_mem' h k:=dvd_add h k
  smul_mem' c f hf:=by
    obtain ⟨a,eq⟩:=hf
    exact ⟨c • a,by change c • f.val=G*(c • a);rw [eq,mul_smul_comm]⟩

/-- This is the actual codimension of the extra miss condition bounded by
the fibre invoice. It also bounds the cost on any hit-constrained subspace. -/
theorem miss_rank {G:Poly} (gn:G≠0) {g l v B j U:ℕ} (cap:G∈Box g l v)
    (fitY:g≤B) (fitV:l≤j) (fitT:v≤U):
    Module.finrank L ((Box B j U) ⧸ multiples G B j U)≤count B j U-count (B-g) (j-l) (U-v):=by
  let f:Box (B-g) (j-l) (U-v) →ₗ[L] multiples G B j U:=
    { toFun:=fun q=>⟨⟨G*q.val,by
        have c:=mul_in_box q.property cap
        simpa only [Nat.add_sub_of_le fitY,Nat.add_sub_of_le fitV,Nat.add_sub_of_le fitT] using c⟩,dvd_mul_right ..⟩
      map_add':=fun q r=>by apply Subtype.ext;apply Subtype.ext;exact mul_add ..
      map_smul':=fun c q=>by apply Subtype.ext;apply Subtype.ext;exact mul_smul_comm .. }
  have inj:Function.Injective f:=by
    intro q r eq
    apply Subtype.ext;apply mul_left_cancel₀ gn
    exact congrArg (fun p:multiples G B j U=>p.val.val) eq
  have save:=LinearMap.finrank_le_finrank_of_injective inj
  have eq:=(multiples G B j U).finrank_quotient_add_finrank
  rw [dimension] at save eq
  omega

theorem on_image {V:Type} [AddCommGroup V] [Module L V] {G:Poly} (gn:G≠0) {g l v B j U:ℕ}
    (cap:G∈Box g l v) (y:g≤B) (s:l≤j) (t:v≤U) (F:V→ₗ[L] Box B j U):
    Module.finrank L (LinearMap.range ((multiples G B j U).mkQ.comp F))≤count B j U-count (B-g) (j-l) (U-v):=
  (Submodule.finrank_le _).trans (miss_rank gn cap y s t)

#print axioms miss_rank
#print axioms on_image
end
end Research6977.MixedCubicFibre

end Port_MixedCubicFibre

section Port_MixedCubicCodeSite

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Research6977.MixedCubicCodeSite
noncomputable section
open Polynomial Finset K1_14
open MixedCubicElimination (JetRow)
open MixedCubicLayer (plane Tests homogeneous tests)
open scoped Polynomial Classical BigOperators

theorem regroup {M:Type*} [AddCommMonoid M] (J l:ℕ) (le:l≤J) (f:ℕ→ℕ→M):
    (∑ b∈range (l+1),∑ i∈range (J-b+1),f b i)=
      ∑ q∈range (J+1),∑ b∈range (min q l+1),f b (q-b):=by
  have each (b:ℕ) (hb:b∈range (l+1)):(∑ i∈range (J-b+1),f b i)=
      ∑ q∈(range (J+1)).filter (b≤·),f b (q-b):=by
    have bound:b≤J:=(Nat.le_of_lt_succ (mem_range.mp hb)).trans le
    apply sum_bij (fun i _=>i+b)
    · intro i hi;apply mem_filter.mpr;have:=mem_range.mp hi;exact ⟨mem_range.mpr (by omega),by omega⟩
    · intro i _ j _ eq;omega
    · intro q h;obtain ⟨hq,bq⟩:=mem_filter.mp h;exact ⟨q-b,mem_range.mpr (by have:=mem_range.mp hq;omega),by omega⟩
    · intro i _;rw [Nat.add_sub_cancel]
  rw [sum_congr rfl each];simp_rw [sum_filter];rw [sum_comm]
  apply sum_congr rfl;intro q _
  rw [←sum_filter];congr 1;ext b;simp;omega

private def block (P:JetRow) (q l:ℕ):Polynomial plane:=
  let B:=min q l
  ∑ i∈range (B+1),monomial i ((P.coeff (B-i)).coeff (q-(B-i)))

private theorem block_coeff (P:JetRow) (q l i:ℕ) (le:i≤min q l):
    (block P q l).coeff i=(P.coeff (min q l-i)).coeff (q-(min q l-i)):=by
  unfold block;rw [finsetSum_coeff,sum_eq_single i]
  · simp
  · intro j _ ne;exact coeff_monomial_of_ne _ (Ne.symm ne)
  · exact fun h=>False.elim (h (mem_range.mpr (Nat.lt_succ_of_le le)))
private theorem block_degree (P:JetRow) (q l:ℕ):(block P q l).natDegree≤min q l:=
  natDegree_sum_le_of_forall_le _ _ (fun _j h=>(natDegree_monomial_le ..).trans (Nat.le_of_lt_succ (mem_range.mp h)))

theorem expand {S:Type} [CommRing S] (f:plane→+*S) (y v:S) (Q:JetRow) (J l:ℕ) (le:l≤J)
    (vdeg:Q.natDegree≤l) (total:(MixedCubicElimination.joint Q).natDegree≤J):
    Q.eval₂ (eval₂RingHom f y) v=∑ q∈range (J+1),y^(q-min q l)*homogeneous f (min q l) (block Q q l) y v:=by
  rw [eval₂_eq_sum_range' _ (Nat.lt_succ_of_le vdeg) _]
  have byB (b:ℕ) (hb:b∈range (l+1)):
      (eval₂RingHom f y) (Q.coeff b)*v^b=∑ i∈range (J-b+1),f ((Q.coeff b).coeff i)*y^i*v^b:=by
    have cap:(Q.coeff b).natDegree≤J-b:=by
      by_cases zero:Q.coeff b=0
      · simp [zero]
      · have:= (MixedCubicElimination.joint_coeff Q b zero).trans total;omega
    rw [coe_eval₂RingHom,eval₂_eq_sum_range' f (Nat.lt_succ_of_le cap) _,sum_mul]
  rw [sum_congr rfl byB,regroup J l le];apply sum_congr rfl;intro q _
  let B:=min q l
  have bq:B≤q:=min_le_left ..
  rw [homogeneous,mul_sum]
  apply sum_bij (fun b _=>B-b)
  · intro b _;exact mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le ..))
  · intro i hi j hj eq;have si:i≤B:=Nat.le_of_lt_succ (mem_range.mp hi);have sj:j≤B:=Nat.le_of_lt_succ (mem_range.mp hj);omega
  · intro i hi;have inside:i≤B:=Nat.le_of_lt_succ (mem_range.mp hi)
    exact ⟨B-i,mem_range.mpr (by dsimp [B] at *;omega),by omega⟩
  · intro b hb;have small:b≤B:=Nat.le_of_lt_succ (mem_range.mp hb)
    rw [block_coeff _ _ _ _ (Nat.sub_le ..)]
    change _=y^(q-B)*(f ((Q.coeff (B-(B-b))).coeff (q-(B-(B-b))))*y^(B-b)*v^(B-(B-b)))
    rw [show B-(B-b)=b by omega,show q-b=q-B+(B-b) by omega,pow_add];ring

abbrev Output (k r J l U:ℕ):=(q:Fin (J+1))→Tests k r q (min q.val l) U

def constraints (k r J l U:ℕ):JetRow →ₗ[L] Output k r J l U where
  toFun Q q:=tests k r q (min q.val l) U (block Q q l)
  map_add' P Q:=by
    funext q;have eq:block (P+Q) q l=block P q l+block Q q l:=by
      simp [block,←sum_add_distrib]
    simp only [eq,map_add];rfl
  map_smul' c Q:=by
    funext q;have eq:block (c • Q) q l=c • block Q q l:=by
      simp only [block,AddMonoidAlgebra.coeff_smul,Finsupp.smul_apply,Finset.smul_sum,Polynomial.smul_monomial]
    simp only [eq,map_smul];rfl

theorem dimension (k r J l U:ℕ):Module.finrank L (Output k r J l U)=
    ∑ q∈range (J+1),(U+1)*TraceLineArithmetic.layer l k r q:=by
  rw [Module.finrank_pi_fintype,←Fin.sum_univ_eq_sum_range];apply sum_congr rfl;intro q _;exact MixedCubicLayer.dimension ..

/-- All centred homogeneous layers of one real row use the sum of the
advertised coefficient ranks and force contact in the full jet chart. -/
theorem contact (Q:JetRow) (k r J l U:ℕ) (kp:0<k) (unit:(k:L)≠0) (le:l≤J)
    (vc:Q.natDegree≤l) (jc:(MixedCubicElimination.joint Q).natDegree≤J)
    (tc:(MixedCubicElimination.tags Q).natDegree≤U) (tests:constraints k r J l U Q=0):
    Polynomial.X^(k*r)∣Q.eval₂ (eval₂RingHom MixedCubicLayer.coeffMap (MixedCubicLayer.y k)) (MixedCubicLayer.slope k):=by
  have form:=expand (S:=Polynomial (MvPolynomial (Fin 2) (Polynomial L))) MixedCubicLayer.coeffMap (MixedCubicLayer.y k) (MixedCubicLayer.slope k) Q J l le vc jc
  rw [form];apply Finset.dvd_sum;intro q hq
  apply MixedCubicLayer.contact k r q l U kp unit _ (block_degree ..) _ (congrFun tests ⟨q,mem_range.mp hq⟩)
  intro i
  by_cases sm:i≤min q l
  · rw [block_coeff _ _ _ _ sm]
    exact (CurvatureSquares.coeff_caps (Q.coeff (min q l-i)) _).2.trans ((MixedCubicElimination.tag_coeff Q _).trans tc)
  · rw [coeff_eq_zero_of_natDegree_lt ((block_degree ..).trans_lt (lt_of_not_ge sm)),map_zero,natDegree_zero];omega

private noncomputable instance ordRing : CommRing CurvatureSquares.Ordinate:=inferInstanceAs (CommRing (Polynomial (CurvatureSquares.Bi L)))
private noncomputable instance rowRing : CommRing JetRow:=inferInstanceAs (CommRing (Polynomial CurvatureSquares.Ordinate))
private abbrev constants:L→+*JetRow:=Polynomial.C.comp (Polynomial.C.comp (Polynomial.C.comp Polynomial.C))

/-- Translation of an integral row at a received coordinate. Both shifts
are tag-independent, so this is linear on the physical coefficient space. -/
def centre (x w:L):JetRow→+*JetRow:=MixedCubicChart.read constants (C (C (C (Polynomial.X:L[X]))))
  (C (C (Polynomial.X:plane))+constants x) (C (Polynomial.X:CurvatureSquares.Ordinate)+constants w) Polynomial.X

private def centredMap (x w:L):JetRow →ₗ[L] JetRow where
  toFun:=centre x w
  map_add':=map_add _
  map_smul':=by
    intro c Q;rw [Algebra.smul_def,Algebra.smul_def,map_mul]
    have fix:centre x w (constants c)=constants c:=by simp [centre,MixedCubicChart.read,constants]
    change centre x w (constants c)*_=constants c*_;rw [fix]

def codeTests (x w:L) (r J l U:ℕ):JetRow →ₗ[L] Output 1 r J l U:=
  (constraints 1 r J l U).comp (centredMap x w)

theorem code_contact (Q:JetRow) (x w:L) (r J l U:ℕ) (le:l≤J)
    (vc:(centre x w Q).natDegree≤l) (jc:(MixedCubicElimination.joint (centre x w Q)).natDegree≤J)
    (tc:(MixedCubicElimination.tags (centre x w Q)).natDegree≤U) (zero:codeTests x w r J l U Q=0):
    Polynomial.X^r∣MixedCubicChart.chart Polynomial.C (Polynomial.X:L[X]) x (C (C w)) 1 Q:=by
  let f:JetRow→+*Polynomial (MvPolynomial (Fin 2) (Polynomial L)):=eval₂RingHom (eval₂RingHom MixedCubicLayer.coeffMap (MixedCubicLayer.y 1)) (MixedCubicLayer.slope 1)
  have cut:=contact (centre x w Q) 1 r J l U (by decide) (by simp) le vc jc tc zero
  rw [one_mul] at cut
  change _∣f (centre x w Q) at cut
  have cf:f.comp constants=(Polynomial.C.comp MvPolynomial.C).comp (Polynomial.C:L→+*L[X]):=by
    apply RingHom.ext;intro v;simp [f,constants,MixedCubicLayer.coeffMap]
  have eq:f.comp (centre x w)=MixedCubicChart.chart Polynomial.C (Polynomial.X:L[X]) x (C (C w)) 1:=by
    unfold centre
    apply (MixedCubicChart.natural (R:=JetRow) (S:=Polynomial (MvPolynomial (Fin 2) (Polynomial L))) constants (C (C (C (Polynomial.X:L[X]))))
      (C (C (Polynomial.X:plane))+constants x) (C (Polynomial.X:CurvatureSquares.Ordinate)+constants w) Polynomial.X f).trans
    rw [MixedCubicChart.chart,cf]
    simp [f,MixedCubicLayer.coeffMap,MixedCubicLayer.y,MixedCubicLayer.slope,MixedCubicLayer.h,MixedCubicLayer.U,MixedCubicLayer.W,
      constants]
    rw [add_comm (C (MvPolynomial.X (0:Fin 2):MixedCubicLayer.chartRing)*Polynomial.X) (C (MvPolynomial.C (C w)))]
  exact (RingHom.congr_fun eq Q) ▸ cut

#print axioms code_contact
#print axioms contact
#print axioms dimension
end
end Research6977.MixedCubicCodeSite

end Port_MixedCubicCodeSite

section Port_MixedCubicSourceSpace

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Research6977.MixedCubicSourceSpace
noncomputable section
open Finset Polynomial K1_14
open CurvatureSquares (Ordinate zView)
open MixedCubicElimination (JetRow joint tags)
open MixedCubicLayer (plane)
open scoped Polynomial Classical BigOperators

abbrev Col (d J l U W:ℕ):=(q:Fin (J+1)) × (b:Fin (min q.val l+1)) × Fin (U+1) × Fin (W+b.val-d*q.val)
abbrev Input (d J l U W:ℕ):=Col d J l U W→L
abbrev tag {d J l U W:ℕ} (i:Col d J l U W):ℕ:=i.2.2.1
abbrev phys {d J l U W:ℕ} (i:Col d J l U W):ℕ:=i.2.2.2
abbrev vel {d J l U W:ℕ} (i:Col d J l U W):ℕ:=i.2.1
abbrev ord {d J l U W:ℕ} (i:Col d J l U W):ℕ:=i.1.val-vel i

def atom (t x y v:ℕ) (a:L):JetRow:=monomial v (monomial y (monomial x (monomial t a)))
def row {d J l U W:ℕ}:Input d J l U W →ₗ[L] JetRow where
  toFun a:=∑ i,atom (tag i) (phys i) (ord i) (vel i) (a i)
  map_add' a b:=by simp [atom,Finset.sum_add_distrib]
  map_smul' c a:=by simp [atom,Finset.smul_sum,Polynomial.smul_monomial]

theorem dimension (d J l U W:ℕ):Module.finrank L (Input d J l U W)=
    ∑ q∈range (J+1),∑ b∈range (min q l+1),(U+1)*(W+b-d*q):=by
  simp only [Input,Module.finrank_pi,Col,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,←Fin.sum_univ_eq_sum_range]

private theorem distinct {d J l U W:ℕ} (i j:Col d J l U W) (a:tag i=tag j) (b:phys i=phys j)
    (c:ord i=ord j) (e:vel i=vel j):i=j:=by
  obtain ⟨⟨q,hq⟩,⟨v,hv⟩,⟨t,ht⟩,⟨x,hx⟩⟩:=i
  obtain ⟨⟨q',hq'⟩,⟨v',hv'⟩,⟨t',ht'⟩,⟨x',hx'⟩⟩:=j
  change t=t' at a;change x=x' at b;change q-v=q'-v' at c;change v=v' at e
  change v<min q l+1 at hv;change v'<min q' l+1 at hv'
  have eq:q=q':=by omega
  subst q';subst v';subst t';subst x';rfl

theorem coefficient {d J l U W:ℕ} (a:Input d J l U W) (i:Col d J l U W):
    ((((row a).coeff (vel i)).coeff (ord i)).coeff (phys i)).coeff (tag i)=a i:=by
  change ((((∑ j,atom (tag j) (phys j) (ord j) (vel j) (a j)).coeff _).coeff _).coeff _).coeff _=_
  simp only [finsetSum_coeff];rw [sum_eq_single i]
  · simp [atom,coeff_monomial]
  · intro j _ different
    by_cases t:tag i=tag j <;> by_cases x:phys i=phys j <;> by_cases y:ord i=ord j <;> by_cases v:vel i=vel j
    all_goals first | exact False.elim (different (distinct i j t x y v).symm) | simp [atom,coeff_monomial,t,x,y,v]
  · simp

theorem injective (d J l U W:ℕ):Function.Injective (row (d:=d) (J:=J) (l:=l) (U:=U) (W:=W)):=by
  intro a b eq;funext i;rw [←coefficient a i,←coefficient b i,eq]

private theorem three_bounds {t x y v:ℕ} (a:L):
    (atom t x y v a).natDegree≤v ∧ (joint (atom t x y v a)).natDegree≤y+v ∧ (tags (atom t x y v a)).natDegree≤t:=by
  let c:=monomial x (monomial t a)
  let P:=atom t x y v a
  refine ⟨natDegree_monomial_le ..,?_,?_⟩
  · change (Bivariate.swap (P.comp (C (Polynomial.X:Ordinate)*Polynomial.X))).natDegree≤_
    have eq:P.comp (C (Polynomial.X:Ordinate)*Polynomial.X)=monomial v (monomial (y+v) c):=by
      rw [show P=monomial v (monomial y c) from rfl,comp,eval₂_monomial]
      rw [mul_pow,←C_pow,←mul_assoc,←C_mul]
      rw [←C_mul_X_pow_eq_monomial,mul_assoc,←pow_add,C_mul_X_pow_eq_monomial,C_mul_X_pow_eq_monomial]
    rw [eq,Bivariate.swap_monomial]
    apply natDegree_mul_le.trans
    rw [natDegree_C,add_zero,natDegree_map_eq_of_injective C_injective]
    exact natDegree_monomial_le ..
  · change (Bivariate.swap ((monomial v (monomial y c)).map zView)).natDegree≤_
    rw [Polynomial.map_monomial,Bivariate.swap_monomial]
    apply natDegree_mul_le.trans;rw [natDegree_C,add_zero,natDegree_map_eq_of_injective C_injective]
    change (Bivariate.swap ((monomial y c).map Bivariate.swap.toRingHom)).natDegree≤_
    rw [Polynomial.map_monomial,Bivariate.swap_monomial]
    apply natDegree_mul_le.trans;rw [natDegree_C,add_zero,natDegree_map_eq_of_injective C_injective]
    change (Bivariate.swap (monomial x (monomial t a))).natDegree ≤ t
    rw [Bivariate.swap_monomial]
    apply natDegree_mul_le.trans;rw [natDegree_C,add_zero,natDegree_map_eq_of_injective C_injective]
    exact natDegree_monomial_le ..

theorem caps {d J l U W:ℕ} (a:Input d J l U W):
    (row a).natDegree≤l ∧ (joint (row a)).natDegree≤J ∧ (tags (row a)).natDegree≤U:=by
  let term (i:Col d J l U W):=atom (tag i) (phys i) (ord i) (vel i) (a i)
  change (∑ i,term i).natDegree≤l ∧ (joint (∑ i,term i)).natDegree≤J ∧ (tags (∑ i,term i)).natDegree≤U
  rw [map_sum,map_sum];refine ⟨natDegree_sum_le_of_forall_le _ _ ?_,natDegree_sum_le_of_forall_le _ _ ?_,natDegree_sum_le_of_forall_le _ _ ?_⟩
  · intro i _;exact (three_bounds (a i)).1.trans (by have:=i.2.1.isLt;dsimp [vel];omega)
  · intro i _;apply (three_bounds (a i)).2.1.trans
    dsimp only [ord,vel];have:=i.2.1.isLt;have:=i.1.isLt;omega
  · intro i _;exact (three_bounds (a i)).2.2.trans (Nat.le_of_lt_succ i.2.2.1.isLt)

private theorem atom_height (d t x y v:ℕ) (a:L):MixedCubicWeight.height d (atom t x y v a)≤x+d*y+(d-1)*v:=by
  unfold MixedCubicWeight.height MixedCubicWeight.rep MixedCubicChart.read atom
  simp only [coe_eval₂RingHom,eval₂_monomial]
  simp only [MvPolynomial.X_pow_eq_monomial,MvPolynomial.C_apply,MvPolynomial.monomial_mul_monomial,mul_one,zero_add]
  by_cases zero:a=0
  · simp [zero,MvPolynomial.weightedTotalDegree]
  · simp [MvPolynomial.weightedTotalDegree,zero,MixedCubicWeight.coords,map_add,Finsupp.weight_single,add_assoc,Nat.mul_comm]

theorem physical {d J l U W:ℕ} (a:Input d J l U W) (dp:0<d) (wp:0<W):MixedCubicWeight.height d (row a)<W:=by
  let term (i:Col d J l U W):=atom (tag i) (phys i) (ord i) (vel i) (a i)
  have h (i:Col d J l U W):MixedCubicWeight.height d (term i)<W:=by
    apply (atom_height ..).trans_lt
    have a:=i.2.1.isLt;have b:=i.2.2.2.isLt
    change phys i<W+vel i-d*i.1.val at b
    have vs:vel i ≤ i.1.val:=by change i.2.1.val ≤ i.1.val;omega
    have ea:i.1.val=ord i + vel i:=by dsimp [ord];omega
    have ed:d=d-1+1:=by omega
    nlinarith only [ea,ed,b,Nat.sub_add_cancel (show d*i.1.val≤W+vel i by omega),
      congrArg (d*·) ea,congrArg (·*vel i) ed]
  change (MixedCubicWeight.rep (∑ i,term i)).weightedTotalDegree (MixedCubicWeight.coords d)<W
  rw [map_sum];unfold MvPolynomial.weightedTotalDegree
  apply (Finset.sup_lt_iff wp).mpr
  intro m hm
  obtain ⟨i,_,mem⟩:=exists_ne_zero_of_sum_ne_zero (show (∑ i,(MixedCubicWeight.rep (term i)).coeff m)≠0 by
    simpa only [←MvPolynomial.coeff_sum] using MvPolynomial.mem_support_iff.mp hm)
  exact (Finset.le_sup (f:=fun z=>Finsupp.weight (MixedCubicWeight.coords d) z)
    (MvPolynomial.mem_support_iff.mpr mem)).trans_lt (h i)

#print axioms injective
#print axioms caps
#print axioms physical
end
end Research6977.MixedCubicSourceSpace

end Port_MixedCubicSourceSpace

section Port_MixedCubicRationalSite

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Research6977.MixedCubicRationalSite
noncomputable section
open Polynomial Finset K1_14
open MixedCubicLayer (plane homogeneous)
open MixedCubicSourceSpace (Col Input ord vel tag phys row atom)
open scoped Polynomial Classical BigOperators

abbrev width (c:plane):ℕ:=(Bivariate.swap c).natDegree

/-- A numerator and a denominator in the displaced physical coordinate. -/
structure Centre (u:ℕ) where
  atX:L
  numer:plane
  denom:plane
  numerBound:width numer≤u
  denomBound:width denom≤u

def Centre.slopeNumer {u:ℕ} (c:Centre u):plane:=
  c.numer.derivative*c.denom-c.numer*c.denom.derivative

private theorem derWidth (P:plane):width P.derivative≤width P:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn;ext j
  rw [CurvatureSquares.coeff_swap,Polynomial.coeff_derivative,←Nat.cast_succ,Polynomial.coeff_mul_natCast]
  rw [←CurvatureSquares.coeff_swap,coeff_eq_zero_of_natDegree_lt hn,coeff_zero,zero_mul];rfl

theorem Centre.slopeBound {u:ℕ} (c:Centre u):width c.slopeNumer≤2*u:=by
  unfold Centre.slopeNumer width
  rw [map_sub,map_mul,map_mul]
  apply (natDegree_sub_le ..).trans;apply max_le
  · exact natDegree_mul_le.trans (by have a:=(derWidth c.numer).trans c.numerBound;have b:=c.denomBound;change width _+width _≤_;omega)
  · exact natDegree_mul_le.trans (by have a:=(derWidth c.denom).trans c.denomBound;have b:=c.numerBound;change width _+width _≤_;omega)

def raw (x:L) (t h:ℕ) (a:L):plane:=C (monomial t a)*(Polynomial.X+C (C x))^h

private theorem rawBound (x:L) (t h:ℕ) (a:L):width (raw x t h a)≤t:=by
  unfold raw width
  rw [map_mul,map_pow,map_add,Bivariate.swap_C,Bivariate.swap_Y,Bivariate.swap_C_C]
  apply natDegree_mul_le.trans
  have low:(C (Polynomial.X:L[X])+C (C x):plane).natDegree=0:=by rw [←C_add,natDegree_C]
  rw [natDegree_pow,low,mul_zero,add_zero,natDegree_map_eq_of_injective C_injective]
  exact natDegree_monomial_le ..

/-- Coefficient of the residual ordinate/slope monomial with exponents s,j.
The choice of clearing is shared by every source column of the same layer. -/
def piece {d J l U W u:ℕ} (c:Centre u) (i:Col d J l U W) (a:L) (s j:ℕ):plane:=
  if s≤ord i ∧ j≤vel i then
    raw c.atX (tag i) (phys i) a*c.denom^(J+l-ord i-2*vel i+j)*
      c.numer^(ord i-s)*c.slopeNumer^(vel i-j)*(Nat.choose (ord i) s:plane)*(Nat.choose (vel i) j:plane)
  else 0

private theorem colBounds {d J l U W:ℕ} (i:Col d J l U W):
    ord i+vel i≤J ∧ vel i≤l ∧ tag i≤U:=by
  have h:=i.2.1.isLt;have a:=i.1.isLt;have t:=i.2.2.1.isLt
  dsimp [ord,vel,tag];omega

theorem piece_width {d J l U W u:ℕ} (c:Centre u) (i:Col d J l U W) (a:L) (s j:ℕ):
    width (piece c i a s j)≤U+u*(J+l-(s+j)):=by
  unfold piece;split_ifs with guard
  · obtain ⟨hs,hj⟩:=guard
    obtain ⟨degree,slope,tg⟩:=colBounds i
    have mulW (A B:plane):width (A*B)≤width A+width B:=by change (Bivariate.swap (A*B)).natDegree≤_;rw [map_mul];exact natDegree_mul_le
    have powW (A:plane) (n:ℕ):width (A^n)=n*width A:=by unfold width;rw [map_pow,natDegree_pow]
    have numW (n:ℕ):width (n:plane)=0:=by unfold width;rw [map_natCast,natDegree_natCast]
    refine (mulW ..).trans ?_
    apply (Nat.add_le_add_right (mulW ..) _).trans
    simp only [numW,add_zero]
    apply (mulW ..).trans
    apply (Nat.add_le_add_right (mulW ..) _).trans
    apply (Nat.add_le_add_right (Nat.add_le_add_right (mulW ..) _) _).trans
    simp only [powW]
    have a₀:=(rawBound c.atX (tag i) (phys i) a).trans tg
    have a₁:=Nat.mul_le_mul_left (J+l-ord i-2*vel i+j) c.denomBound
    have a₂:=Nat.mul_le_mul_left (ord i-s) c.numerBound
    have a₃:=Nat.mul_le_mul_left (vel i-j) c.slopeBound
    have count:J+l-ord i-2*vel i+j+(ord i-s)+2*(vel i-j)=J+l-(s+j):=by omega
    nlinarith only [a₀,a₁,a₂,a₃,congrArg (·*u) count]
  · simp [width]

def coeff {d J l U W u:ℕ} (c:Centre u) (a:Input d J l U W) (s j:ℕ):plane:=∑ i,piece c i (a i) s j

def coefficientMap {d J l U W u:ℕ} (c:Centre u) (s j:ℕ):Input d J l U W→ₗ[L] plane where
  toFun a:=coeff c a s j
  map_add' a b:=by simp only [coeff,piece,raw,Pi.add_apply,map_add,add_mul,ite_add_zero,Finset.sum_add_distrib]
  map_smul' z a:=by
    unfold coeff;rw [Finset.smul_sum];apply sum_congr rfl;intro i _
    unfold piece;split_ifs
    · have lin:(C (monomial (tag i) (z • a i)):plane)=z • C (monomial (tag i) (a i)):=by
        rw [←Polynomial.smul_monomial,←Polynomial.smul_C]
      simp only [Pi.smul_apply,raw,lin,smul_mul_assoc,RingHom.id_apply]
    · simp only [smul_zero,RingHom.id_apply]

def layerPoly {d J l U W u:ℕ} (c:Centre u) (a:Input d J l U W) (q:ℕ):Polynomial plane:=
  ∑ i∈range (min q l+1),monomial i (coeff c a (q-(min q l-i)) (min q l-i))

private theorem layer_coeff {d J l U W u:ℕ} (c:Centre u) (a:Input d J l U W) (q i:ℕ) (small:i≤min q l):
    (layerPoly c a q).coeff i=coeff c a (q-(min q l-i)) (min q l-i):=by
  unfold layerPoly;rw [finsetSum_coeff,sum_eq_single i]
  · simp
  · intro j _ ne;exact coeff_monomial_of_ne _ ne.symm
  · exact fun bad=>False.elim (bad (mem_range.mpr (by omega)))

private theorem layer_degree {d J l U W u:ℕ} (c:Centre u) (a:Input d J l U W) (q:ℕ):
    (layerPoly c a q).natDegree≤min q l:=
  natDegree_sum_le_of_forall_le _ _ (fun j hj=>(natDegree_monomial_le ..).trans (Nat.le_of_lt_succ (mem_range.mp hj)))

abbrev Output (u k r J l U:ℕ):=(q:Fin (J+1))→MixedCubicLayer.Tests k r q (min q.val l) (U+u*(J+l-q.val))

def constraints {d J l U W u:ℕ} (c:Centre u) (k r:ℕ):Input d J l U W→ₗ[L] Output u k r J l U where
  toFun a q:=MixedCubicLayer.tests k r q (min q.val l) _ (layerPoly c a q)
  map_add' a b:=by
    funext q
    have eq:layerPoly c (a+b) q=layerPoly c a q+layerPoly c b q:=by
      simp only [layerPoly,coeff,piece,raw,Pi.add_apply,map_add,add_mul,ite_add_zero,Finset.sum_add_distrib]
    simp only [eq,map_add];rfl
  map_smul' z a:=by
    funext q
    have eq:layerPoly c (z • a) q=z • layerPoly c a q:=by
      have sc (s j:ℕ):coeff c (z • a) s j=z • coeff c a s j:=(coefficientMap c s j).map_smul z a
      simp only [layerPoly,Finset.smul_sum,Polynomial.smul_monomial,sc]
    simp only [eq,map_smul];rfl

theorem dimension (u k r J l U:ℕ):Module.finrank L (Output u k r J l U)=
    ∑ q∈range (J+1),(U+u*(J+l-q)+1)*TraceLineArithmetic.layer l k r q:=by
  rw [Module.finrank_pi_fintype,←Fin.sum_univ_eq_sum_range];apply sum_congr rfl
  intro q _;exact MixedCubicLayer.dimension ..

private theorem layer_width {d J l U W u:ℕ} (c:Centre u) (a:Input d J l U W) (q:Fin (J+1)):
    ∀ i,width ((layerPoly c a q).coeff i)≤U+u*(J+l-q.val):=by
  intro i;unfold width;by_cases small:i≤min q.val l
  · rw [layer_coeff c a q i small,coeff,map_sum]
    apply natDegree_sum_le_of_forall_le;intro v _
    have eq:q.val-(min q.val l-i)+(min q.val l-i)=q.val:=by omega
    simpa only [eq] using piece_width c v (a v) (q.val-(min q.val l-i)) (min q.val l-i)
  · rw [coeff_eq_zero_of_natDegree_lt ((layer_degree ..).trans_lt (by omega)),map_zero,natDegree_zero];omega

theorem layer_contact {d J l U W u:ℕ} (c:Centre u) (a:Input d J l U W) (k r:ℕ)
    (kp:0<k) (kn:(k:L)≠0) (zero:constraints c k r a=0) (q:Fin (J+1)):
    MixedCubicLayer.h^(k*r)∣(MixedCubicLayer.y k)^(q.val-min q.val l)*
      homogeneous MixedCubicLayer.coeffMap (min q.val l) (layerPoly c a q) (MixedCubicLayer.y k) (MixedCubicLayer.slope k):=by
  apply MixedCubicLayer.contact k r q l _ kp kn _ (layer_degree ..) (layer_width c a q) (congrFun zero q)

private def bin {R:Type*} [CommSemiring R] (b y:R) (n i:ℕ):R:=
  y^i*b^(n-i)*(n.choose i:R)

private theorem binSum {R:Type*} [CommSemiring R] (b y:R) (n m:ℕ) (le:n≤m):
    (∑ i∈range (m+1),bin b y n i)=(b+y)^n:=by
  rw [add_comm b y,add_pow]
  apply (sum_subset (s₁:=range (n+1)) (s₂:=range (m+1)) (f:=bin b y n)
    (range_mono (by omega)) ?_).symm
  intro i _ no;rw [bin,Nat.choose_eq_zero_of_lt (by simpa only [mem_range_succ_iff,not_le] using no),Nat.cast_zero,mul_zero]

private theorem piece_value {R:Type*} [CommRing R] {d J l U W u:ℕ} (c:Centre u)
    (f:plane→+*R) (b v y z:R) (nb:f c.denom*b=f c.numer) (vb:(f c.denom)^2*v=f c.slopeNumer)
    (i:Col d J l U W) (a:L) (s j:ℕ):
    f c.denom^(s+j)*f (piece c i a s j)*y^s*z^j =
      f c.denom^(J+l)*f (raw c.atX (tag i) (phys i) a)*bin b y (ord i) s*bin v z (vel i) j:=by
  obtain ⟨degree,slope,_⟩:=colBounds i
  unfold piece;split_ifs with guard
  · obtain ⟨hs,hj⟩:=guard
    simp only [map_mul,map_pow,map_natCast,←nb,←vb,mul_pow,←pow_mul,bin]
    have powers:s+j+(J+l-ord i-2*vel i+j)+(ord i-s)+2*(vel i-j)=J+l:=by omega
    conv_rhs => lhs;lhs;lhs;rw [←powers]
    simp only [pow_add];ring
  · rw [map_zero,mul_zero,zero_mul,zero_mul]
    rcases not_and_or.mp guard with bad|bad
    · simp only [bin,Nat.choose_eq_zero_of_lt (lt_of_not_ge bad),Nat.cast_zero,mul_zero,zero_mul]
    · simp only [bin,Nat.choose_eq_zero_of_lt (lt_of_not_ge bad),Nat.cast_zero,mul_zero]

private def value {R:Type*} [CommRing R] {d J l U W u:ℕ} (c:Centre u)
    (a:Input d J l U W) (f:plane→+*R) (y z:R) (q:ℕ):R:=
  y^(q-min q l)*homogeneous f (min q l) (layerPoly c a q) y z

private theorem value_eq {R:Type*} [CommRing R] {d J l U W u:ℕ} (c:Centre u)
    (a:Input d J l U W) (f:plane→+*R) (y z:R) (q:ℕ):
    value c a f y z q=∑ j∈range (min q l+1),f (coeff c a (q-j) j)*y^(q-j)*z^j:=by
  let B:=min q l
  have bq:B≤q:=min_le_left ..
  unfold value homogeneous;rw [mul_sum]
  symm;apply sum_bij (fun j _=>B-j)
  · intro j _;exact mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le ..))
  · intro j hj i hi eq;have r:j≤B:=Nat.le_of_lt_succ (mem_range.mp hj);have s:i≤B:=Nat.le_of_lt_succ (mem_range.mp hi);omega
  · intro j hj;have r:j≤B:=Nat.le_of_lt_succ (mem_range.mp hj);exact ⟨B-j,mem_range.mpr (by omega),by omega⟩
  · intro j hj;have r:j≤B:=Nat.le_of_lt_succ (mem_range.mp hj)
    rw [layer_coeff c a q _ (Nat.sub_le ..)]
    change _=y^(q-B)*(f (coeff c a (q-(B-(B-j))) (B-(B-j)))*y^(B-j)*z^(B-(B-j)))
    rw [show B-(B-j)=j by omega,show q-j=q-B+(B-j) by omega,pow_add];ring

/-- Identity over any target ring, including the quotient by the required
physical power. Both jet coordinates are cleared using one denominator. -/
theorem evaluate {R:Type*} [CommRing R] {d J l U W u:ℕ} (c:Centre u) (a:Input d J l U W)
    (le:l≤J) (f:plane→+*R) (b v y z:R) (nb:f c.denom*b=f c.numer) (vb:(f c.denom)^2*v=f c.slopeNumer):
    (∑ q∈range (J+1),f c.denom^q*value c a f y z q) =
      f c.denom^(J+l)*∑ i,f (raw c.atX (tag i) (phys i) (a i))*(b+y)^(ord i)*(v+z)^(vel i):=by
  let term (i:Col d J l U W) (s j:ℕ):=f c.denom^(s+j)*f (piece c i (a i) s j)*y^s*z^j
  calc
    _=∑ q∈range (J+1),∑ j∈range (min q l+1),∑ i,term i (q-j) j:=by
      apply sum_congr rfl;intro q _
      rw [value_eq,mul_sum];apply sum_congr rfl;intro j hj
      have jq:j≤q:=by have:=mem_range.mp hj;omega
      dsimp only [term];rw [Nat.sub_add_cancel jq,coeff,map_sum,sum_mul,sum_mul,mul_sum];simp only [mul_assoc]
    _=∑ j∈range (l+1),∑ s∈range (J-j+1),∑ i,term i s j:=(MixedCubicCodeSite.regroup J l le (fun j s=>∑ i,term i s j)).symm
    _=∑ i,∑ j∈range (l+1),∑ s∈range (J-j+1),term i s j:=by
      simp_rw [sum_comm (s:=range (_- _ +1)) (t:=univ)];rw [sum_comm]
    _=_:=by
      rw [mul_sum];apply sum_congr rfl;intro i _
      obtain ⟨len,slope,_⟩:=colBounds i
      let c₀:=f c.denom^(J+l)*f (raw c.atX (tag i) (phys i) (a i))
      change _=f c.denom^(J+l)*(f _*_*_)
      rw [←mul_assoc,←mul_assoc]
      change _=c₀*(b+y)^(ord i)*(v+z)^(vel i)
      rw [←binSum v z (vel i) l slope,mul_sum]
      apply sum_congr rfl;intro j hj
      simp only [term,piece_value c f b v y z nb vb]
      by_cases ok:j≤vel i
      · rw [←sum_mul,←mul_sum,binSum _ _ _ _ (by omega)]
      · simp [bin,Nat.choose_eq_zero_of_lt (lt_of_not_ge ok)]

private theorem derivative_residue {R:Type*} [CommRing R] (D N B:R[X]) (n:ℕ)
    (res:Polynomial.X^(n+1)∣D*B-N):
    Polynomial.X^n∣D^2*B.derivative-(N.derivative*D-N*D.derivative):=by
  obtain ⟨A,h⟩:=res
  have d:Polynomial.X^n∣(D*B-N).derivative:=by
    rw [h,derivative_mul,derivative_X_pow,Nat.add_sub_cancel,pow_succ]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left ..) _) (dvd_mul_of_dvd_left (dvd_mul_right ..) _)
  have e:Polynomial.X^n∣D*B-N:=by rw [h,pow_succ];exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
  have eq:D^2*B.derivative-(N.derivative*D-N*D.derivative)=D*(D*B-N).derivative-D.derivative*(D*B-N):=by
    rw [derivative_sub,derivative_mul];ring
  rw [eq];exact dvd_sub (dvd_mul_of_dvd_right d _) (dvd_mul_of_dvd_right e _)

open MixedCubicPole (Local incl base parameter atTag)
private abbrev chartTarget (t:L):=Polynomial (MixedCubicChart.Aux (Local t))
private abbrev scalar (t:L):(Local t)[X]→+*chartTarget t:=mapRingHom MvPolynomial.C
private abbrev direct (t:L):plane→+*chartTarget t:=(scalar t).comp (mapRingHom (incl t))
private abbrev extend (t:L):MixedCubicLayer.chartRing[X]→+*chartTarget t:=mapRingHom (MvPolynomial.map (incl t))

private theorem compatible (t:L):(extend t).comp MixedCubicLayer.coeffMap=direct t:=by
  apply RingHom.ext;intro P
  change (P.map MvPolynomial.C).map (MvPolynomial.map (incl t))=(P.map (incl t)).map MvPolynomial.C
  rw [Polynomial.map_map,Polynomial.map_map]
  have h:(MvPolynomial.map (σ:=Fin 2) (incl t)).comp MvPolynomial.C=MvPolynomial.C.comp (incl t):=by
    apply RingHom.ext;intro b;exact MvPolynomial.map_C ..
  rw [h]

private theorem mapped_value {R S:Type*} [CommRing R] [CommRing S] {d J l U W u:ℕ}
    (c:Centre u) (a:Input d J l U W) (f:plane→+*R) (g:R→+*S) (y z:R) (q:ℕ):
    g (value c a f y z q)=value c a (g.comp f) (g y) (g z) q:=by
  rw [value_eq,value_eq,map_sum];apply sum_congr rfl;intro j _;simp

private theorem chart_sum {d J l U W u:ℕ} (c:Centre u) (a:Input d J l U W)
    (t:L) (B:(Local t)[X]) (k:ℕ):
    MixedCubicChart.chart (base t) (parameter t) c.atX B k (row a)=
      ∑ i,direct t (raw c.atX (tag i) (phys i) (a i))*(scalar t B+extend t (MixedCubicLayer.y k))^(ord i)*
        (scalar t B.derivative+extend t (MixedCubicLayer.slope k))^(vel i):=by
  change MixedCubicChart.chart _ _ _ _ _ (∑ i,atom (tag i) (phys i) (ord i) (vel i) (a i))=_
  rw [map_sum];apply sum_congr rfl;intro i _
  simp [atom,MixedCubicChart.chart,MixedCubicChart.read,raw,direct,extend,scalar,base,parameter,
    MixedCubicLayer.y,MixedCubicLayer.slope,MixedCubicLayer.h,MixedCubicLayer.U,MixedCubicLayer.W,eval₂_monomial,add_assoc]
  left;left;left;rw [←C_mul_X_pow_eq_monomial];simp only [map_mul,map_pow]

/-- Vanishing of the paid tests yields chart contact at the actual rational
centre, for every tag at which its denominator survives. -/
theorem pole_contact {d J l U W u:ℕ} (c:Centre u) (a:Input d J l U W) (k r:ℕ)
    (kp:0<k) (kn:(k:L)≠0) (rp:0<r) (le:l≤J) (zero:constraints c k r a=0)
    (t:L) (good:(c.denom.coeff 0).eval t≠0):
    ∃ B:(Local t)[X],(∀ s:L[X],Polynomial.X^k∣c.denom.map (evalRingHom t)*s-c.numer.map (evalRingHom t) →
      Polynomial.X^k∣s-B.map (atTag t)) ∧ Polynomial.X^(k*r)∣
        MixedCubicChart.chart (base t) (parameter t) c.atX B k (row a):=by
  let n:=k*r
  have knn:k≤n:=Nat.le_mul_of_pos_right _ rp
  obtain ⟨B,rep,transfer⟩:=MixedCubicPole.representative t c.numer c.denom (n+1) good
  refine ⟨B,fun s=>transfer s k (by omega),?_⟩
  let I:=Ideal.span {(Polynomial.X:chartTarget t)^n}
  let R:=chartTarget t ⧸ I
  letI : CommRing R:=inferInstanceAs (CommRing (chartTarget t ⧸ I))
  let π:chartTarget t→+*R:=Ideal.Quotient.mk I
  let f:=π.comp (direct t)
  let g:=π.comp (extend t)
  have kill {q:(Local t)[X]} (z:Polynomial.X^n∣q):π (scalar t q)=0:=by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.mem_span_singleton.mpr
    simpa only [scalar,coe_mapRingHom,Polynomial.map_pow,map_X] using map_dvd (scalar t) z
  have den:f c.denom*(π (scalar t B))=f c.numer:=by
    have e:=kill ((pow_dvd_pow Polynomial.X (Nat.le_succ n)).trans rep)
    simpa only [f,direct,coe_mapRingHom,RingHom.comp_apply,map_sub,map_mul,sub_eq_zero] using e
  have deriv:=derivative_residue _ _ B n rep
  have slope:f c.denom^2*(π (scalar t B.derivative))=f c.slopeNumer:=by
    have e:=kill deriv
    rw [map_sub, map_sub, map_sub, map_sub] at e
    change _-_=0 at e
    apply sub_eq_zero.mp
    simpa only [Centre.slopeNumer,f,direct,RingHom.comp_apply,coe_mapRingHom,Polynomial.map_pow,Polynomial.map_mul,Polynomial.map_sub,derivative_map,map_pow,map_mul,map_sub] using e
  have comm:g.comp MixedCubicLayer.coeffMap=f:=by change π.comp ((extend t).comp MixedCubicLayer.coeffMap)=f;rw [compatible]
  have sites (q:ℕ) (small:q∈range (J+1)):
      value c a f (g (MixedCubicLayer.y k)) (g (MixedCubicLayer.slope k)) q=0:=by
    rw [←comm,←mapped_value (R:=Polynomial MixedCubicLayer.chartRing) (S:=R) c a MixedCubicLayer.coeffMap g (MixedCubicLayer.y k) (MixedCubicLayer.slope k) q]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr;apply Ideal.mem_span_singleton.mpr
    have z:=layer_contact c a k r kp kn zero ⟨q,mem_range.mp small⟩
    simpa only [n,value,extend,coe_mapRingHom,Polynomial.map_pow,map_X,MixedCubicLayer.h] using map_dvd (extend t) z
  have eq:=evaluate c a le f (π (scalar t B)) (π (scalar t B.derivative)) (g (MixedCubicLayer.y k)) (g (MixedCubicLayer.slope k)) den slope
  rw [sum_eq_zero (fun q h=>by rw [sites q h,mul_zero])] at eq
  have unit:IsUnit (f c.denom):=by
    have co:=MixedCubicPole.coprime_coordinate (c.denom.map (incl t))
      (by rw [coeff_map];exact MixedCubicPole.unit_of_live t _ good)
    obtain ⟨r₁,r₂,proof⟩:=co.pow_right (n:=n)
    have out:=congrArg (fun P=>(π.comp (scalar t)) P) proof
    simp only [map_add,map_mul,map_one,RingHom.comp_apply,kill (dvd_refl _),mul_zero,add_zero] at out
    apply isUnit_of_dvd_one
    refine ⟨π (scalar t r₁),?_⟩
    rw [mul_comm];exact out.symm
  have z: (∑ i,f (raw c.atX (tag i) (phys i) (a i))*(π (scalar t B)+g (MixedCubicLayer.y k))^(ord i)*
      (π (scalar t B.derivative)+g (MixedCubicLayer.slope k))^(vel i))=0 :=
    (unit.pow (J+l)).mul_right_inj.mp (eq.symm.trans (mul_zero _).symm)
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change π (MixedCubicChart.chart _ _ _ _ _ (row a))=0
  rw [chart_sum c a t B k,map_sum]
  simpa only [map_mul,map_pow,map_add,f,g,RingHom.comp_apply] using z

def received (x w:L):Centre 0 where
  atX:=x
  numer:=C (C w)
  denom:=1
  numerBound:=by simp [width,Bivariate.swap_C_C]
  denomBound:=by simp [width]

theorem received_contact {d J l U W:ℕ} (a:Input d J l U W) (x w:L) (r:ℕ) (le:l≤J)
    (zero:constraints (received x w) 1 r a=0):
    MixedCubicLayer.h^r∣MixedCubicChart.chart C (Polynomial.X:L[X]) x (C (C w)) 1 (row a):=by
  let f:=MixedCubicLayer.coeffMap
  let b:=f (C (C w))
  have source:=evaluate (received x w) a le f b 0 (MixedCubicLayer.y 1) (MixedCubicLayer.slope 1)
    (by simp [received,b]) (by simp [received,Centre.slopeNumer])
  have div:MixedCubicLayer.h^r∣∑ q∈range (J+1),value (received x w) a f (MixedCubicLayer.y 1) (MixedCubicLayer.slope 1) q:=by
    apply dvd_sum;intro q h
    simpa only [one_mul,value] using layer_contact (received x w) a 1 r (by decide) (by simp) zero ⟨q,mem_range.mp h⟩
  simp only [received,map_one,one_pow,one_mul,zero_add] at source
  rw [←show (∑ q∈range (J+1),value (received x w) a f (MixedCubicLayer.y 1) (MixedCubicLayer.slope 1) q)=
      MixedCubicChart.chart C (Polynomial.X:L[X]) x (C (C w)) 1 (row a) from ?_]
  · exact div
  apply source.trans
  change _=MixedCubicChart.chart _ _ _ _ _ (∑ i,atom (tag i) (phys i) (ord i) (vel i) (a i))
  rw [map_sum];apply sum_congr rfl;intro i _
  simp [received,b,f,atom,MixedCubicChart.chart,MixedCubicChart.read,raw,MixedCubicLayer.coeffMap,
    MixedCubicLayer.y,MixedCubicLayer.slope,MixedCubicLayer.h,MixedCubicLayer.U,MixedCubicLayer.W,eval₂_monomial,
    add_assoc]
  left;left;left;rw [←C_mul_X_pow_eq_monomial];simp only [map_mul,map_pow]

/-- Low physical Taylor coefficients of the same source row have the
received ordinate power available for division on both kinds of miss. -/
theorem received_coefficient {d J l U W:ℕ} (a:Input d J l U W) (x w:L) (r:ℕ)
    (zero:constraints (received x w) 1 r a=0) (s j:ℕ) (joint:s+j≤J) (cap:j≤l):
    Polynomial.X^(r-l-s)∣coeff (received x w) a s j:=by
  let q:Fin (J+1):=⟨s+j,by omega⟩
  let B:=min q.val l
  have jq:j≤B:=by dsimp [B,q];omega
  have bq:B≤q.val:=min_le_left ..
  have bl:B≤l:=min_le_right ..
  let c:=received x w
  have cut:=MixedCubicLayer.restore_coefficient r q B _ (layerPoly c a q) (layer_degree ..)
    (layer_width c a q) (congrFun zero q) (B-j) (Nat.sub_le ..)
  rw [layer_coeff _ _ _ _ (Nat.sub_le ..)] at cut
  change _∣coeff c a (q.val-(B-(B-j))) (B-(B-j)) at cut
  rw [show B-(B-j)=j by omega,show q.val-j=s by dsimp [q];omega] at cut
  apply (pow_dvd_pow Polynomial.X _).trans cut
  change r-l-s≤r-(s+j)-(B-j);omega

theorem code_expansion {R:Type*} [CommRing R] {d J l U W:ℕ} (a:Input d J l U W)
    (x w:L) (ι:L→+*R) (t h y v:R) (le:l≤J):
    MixedCubicChart.read ι t (h+ι x) (ι w+y) v (row a)=
      ∑ j∈range (l+1),∑ s∈range (J-j+1),(eval₂RingHom (eval₂RingHom ι t) h) (coeff (received x w) a s j) *y^s*v^j:=by
  let c:=received x w
  let f:plane→+*R:=eval₂RingHom (eval₂RingHom ι t) h
  have source:=evaluate c a le f (ι w) 0 y v (by simp [f,c,received]) (by simp [f,c,received,Centre.slopeNumer])
  simp only [c,received,map_one,one_pow,one_mul,zero_add] at source
  calc
    _=∑ i,f (raw x (tag i) (phys i) (a i))*(ι w+y)^(ord i)*v^(vel i):=by
      change MixedCubicChart.read _ _ _ _ _ (∑ i,atom (tag i) (phys i) (ord i) (vel i) (a i))=_
      rw [map_sum];apply sum_congr rfl;intro i _
      simp [MixedCubicChart.read,atom,raw,f,eval₂_monomial,eval₂_pow,eval₂_add]
    _=∑ q∈range (J+1),value c a f y v q:=source.symm
    _=∑ q∈range (J+1),∑ j∈range (min q l+1),f (coeff c a (q-j) j)*y^(q-j)*v^j:=by simp_rw [value_eq]
    _=_:=(MixedCubicCodeSite.regroup J l le (fun j s=>f (coeff c a s j)*y^s*v^j)).symm

theorem code_fibre {d J l U W:ℕ} (a:Input d J l U W) (x w t y v:L) (le:l≤J):
    MixedCubicChart.read (RingHom.id L) t x (w+y) v (row a)=
      ∑ j∈range (l+1),∑ s∈range (J-j+1),((coeff (received x w) a s j).coeff 0).eval t*y^s*v^j:=by
  simpa only [RingHom.id_apply,zero_add,coe_eval₂RingHom,eval₂_at_zero,eval₂_id] using
    code_expansion a x w (RingHom.id L) t 0 y v le

theorem code_tag {d J l U W:ℕ} (a:Input d J l U W) (x w:L) (s j h:ℕ):
    ((coeff (received x w) a s j).coeff h).natDegree≤U:=by
  apply (CurvatureSquares.coeff_height _ h).trans
  unfold CurvatureSquares.height coeff;rw [map_sum]
  apply natDegree_sum_le_of_forall_le;intro i _
  simpa only [zero_mul,add_zero] using piece_width (received x w) i (a i) s j

structure Pole where
  tagWidth:ℕ
  centre:Centre tagWidth
  mult:ℕ
  order:ℕ
  positive:0<mult
  live:(mult:L)≠0
  orderPos:0<order



theorem common_kernel {ι κ E:Type} [Fintype ι] [Fintype κ] [AddCommGroup E] [Module L E] [FiniteDimensional L E]
    (poles:ι→Pole) (x w:κ→L) (m:κ→ℕ) (d J l U W:ℕ) (extra:Input d J l U W→ₗ[L] E)
    (room:(∑ i,invoice (poles i).tagWidth (poles i).mult (poles i).order J l U)+
      (∑ i,invoice 0 1 (m i) J l U)+Module.finrank L E<∑ q∈range (J+1),∑ b∈range (min q l+1),(U+1)*(W+b-d*q)):
    ∃ a:Input d J l U W,a≠0 ∧ (∀ i,constraints (poles i).centre (poles i).mult (poles i).order a=0) ∧
      (∀ i,constraints (received (x i) (w i)) 1 (m i) a=0) ∧ extra a=0:=by
  let A:=Input d J l U W
  let P:=(i:ι)→Output (poles i).tagWidth (poles i).mult (poles i).order J l U
  let C₀:=(i:κ)→Output 0 1 (m i) J l U
  let f:A→ₗ[L] P:=LinearMap.pi (fun i=>constraints (poles i).centre (poles i).mult (poles i).order)
  let g:A→ₗ[L] C₀:=LinearMap.pi (fun i=>constraints (received (x i) (w i)) 1 (m i))
  let F: A→ₗ[L] (P×C₀)×E:=(f.prod g).prod extra
  have cost:Module.finrank L ((P×C₀)×E)<Module.finrank L A:=by
    rw [Module.finrank_prod,Module.finrank_prod,show Module.finrank L P=_ from Module.finrank_pi_fintype _,
      show Module.finrank L C₀=_ from Module.finrank_pi_fintype _,MixedCubicSourceSpace.dimension]
    simpa only [dimension,invoice] using room
  obtain ⟨a,ha,nz⟩:=Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f:=F) cost)
  have v:=LinearMap.mem_ker.mp ha
  have fc:f a=0:=congrArg (fun v:(P×C₀)×E=>v.1.1) v
  have gc:g a=0:=congrArg (fun v:(P×C₀)×E=>v.1.2) v
  exact ⟨a,nz,congrFun fc,congrFun gc,congrArg Prod.snd v⟩

theorem common_family_kernel {ι κ:Type} [Fintype ι] [Fintype κ] (poles:ι→Pole) (x w:κ→L) (m:κ→ℕ)
    (d J l U W:ℕ) (E:κ→Type) [∀ i,AddCommGroup (E i)] [∀ i,Module L (E i)]
    [∀ i,Module.Free L (E i)] [∀ i,Module.Finite L (E i)]
    (test:∀ i,Input d J l U W→ₗ[L] E i) (fee:κ→ℕ) (cost:∀ i,Module.finrank L (E i)≤fee i)
    (room:(∑ i,invoice (poles i).tagWidth (poles i).mult (poles i).order J l U)+
      (∑ i,invoice 0 1 (m i) J l U)+(∑ i,fee i)<∑ q∈range (J+1),∑ b∈range (min q l+1),(U+1)*(W+b-d*q)):
    ∃ a:Input d J l U W,a≠0 ∧ (∀ i,constraints (poles i).centre (poles i).mult (poles i).order a=0) ∧
      (∀ i,constraints (received (x i) (w i)) 1 (m i) a=0) ∧ (∀ i,test i a=0):=by
  have size:Module.finrank L ((i:κ)→E i)≤∑ i,fee i:=by
    rw [Module.finrank_pi_fintype];exact sum_le_sum (fun i _=>cost i)
  obtain ⟨a,nz,pole,hit,more⟩:=common_kernel poles x w m d J l U W (LinearMap.pi test)
    ((Nat.add_le_add_left size _).trans_lt room)
  exact ⟨a,nz,pole,hit,congrFun more⟩

#print axioms received_contact
#print axioms common_family_kernel
#print axioms pole_contact
#print axioms evaluate
#print axioms piece_width
#print axioms constraints
#print axioms layer_contact
end
end Research6977.MixedCubicRationalSite

end Port_MixedCubicRationalSite

section Port_MixedCubicMiss

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
namespace Research6977.MixedCubicMiss
noncomputable section
open Finset Polynomial K1_14
open MixedCubicLayer (plane)
open MixedCubicSourceSpace (Input row)
open MixedCubicRationalSite (received constraints)
open MixedCubicFibre (Poly Box multiples)
open scoped Polynomial Classical BigOperators

private def exponent (s j t:ℕ):Fin 3→₀ℕ:=Finsupp.equivFunOnFinite.symm (![s,j,t]:Fin 3→ℕ)

private def valCoeff {d J l U W:ℕ} (x w:L) (h s j t:ℕ):Input d J l U W→ₗ[L] L where
  toFun a:=(((MixedCubicRationalSite.coefficientMap (received x w) s j) a).coeff h).coeff t
  map_add' a b:=by simp
  map_smul' c a:=by simp

/-- Physical Taylor slice h after dropping the first K received-ordinate
powers. It is a linear map on every input, before any hit is imposed. -/
def slice {d J l U W:ℕ} (x w:L) (K h:ℕ):Input d J l U W→ₗ[L] Box (J-K) l U where
  toFun a:=⟨∑ j∈range (l+1),∑ s∈range (J-K+1-j),∑ t∈range (U+1),
    MvPolynomial.monomial (exponent s j t) (valCoeff x w h (s+K) j t a),by
      apply Submodule.sum_mem;intro j hj;apply Submodule.sum_mem;intro s hs;apply Submodule.sum_mem;intro t ht
      apply (MvPolynomial.monomial_mem_restrictSupport L).mpr;left
      change s+j≤J-K ∧ j≤l ∧ t≤U
      have:=mem_range.mp hj;have:=mem_range.mp hs;have:=mem_range.mp ht;omega⟩
  map_add' a b:=by apply Subtype.ext;simp only [map_add,Finset.sum_add_distrib];rfl
  map_smul' c a:=by
    apply Subtype.ext
    have sc (s j t:ℕ):valCoeff x w h s j t (c • a)=c • valCoeff x w h s j t a:=(valCoeff x w h s j t).map_smul c a
    simp only [Submodule.coe_smul,RingHom.id_apply,sc,Finset.smul_sum,MvPolynomial.smul_monomial]

def tests {d J l U W:ℕ} (x w:L) (K:ℕ) (G:Poly):Input d J l U W→ₗ[L] ((Box (J-K) l U) ⧸ multiples G (J-K) l U):=
  (multiples G (J-K) l U).mkQ.comp (slice x w K 0)

theorem price {d J l U W:ℕ} (x w:L) (K:ℕ) (G:Poly) (gn:G≠0) (b j v:ℕ) (cap:G∈Box b j v)
    (h₁:b≤J-K) (h₂:j≤l) (h₃:v≤U):
    Module.finrank L (LinearMap.range (tests (d:=d) (J:=J) (l:=l) (U:=U) (W:=W) x w K G)) ≤
      MixedCubicFibre.count (J-K) l U-MixedCubicFibre.count (J-K-b) (l-j) (U-v):=
  MixedCubicFibre.on_image gn cap h₁ h₂ h₃ (slice x w K 0)

private theorem at_slice {d J l U W:ℕ} (a:Input d J l U W) (x w y v t:L) (K h:ℕ):
    MvPolynomial.eval (![y,v,t]:Fin 3→L) ((slice x w K h a).val)=
      ∑ j∈range (l+1),∑ s∈range (J-K+1-j),((MixedCubicRationalSite.coeff (received x w) a (s+K) j).coeff h).eval t*y^s*v^j:=by
  change MvPolynomial.eval _ (∑ j∈_,∑ s∈_,∑ z∈_,MvPolynomial.monomial (exponent s j z) (valCoeff x w h (s+K) j z a))=_
  simp only [map_sum]
  apply sum_congr rfl;intro j _;apply sum_congr rfl;intro s _
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (MixedCubicRationalSite.code_tag a x w (s+K) j h)) t,sum_mul,sum_mul]
  apply sum_congr rfl;intro z _
  rw [MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),Fin.prod_univ_three]
  change _*(y^s*v^j*t^z)=_*t^z*y^s*v^j
  change ((((MixedCubicRationalSite.coeff _ a _ _).coeff h).coeff z)*(y^s*v^j*t^z))=_
  ring

theorem drop_prefix {R:Type*} [CommSemiring R] (m K:ℕ) (b:R) (F:ℕ→R)
    (dead:∀ i<m,i<K→F i=0):
    (∑ i∈range m,F i*b^i)=b^K*∑ i∈range (m-K),F (i+K)*b^i:=by
  by_cases le:K≤m
  · nth_rw 1 [show m=K+(m-K) by omega];rw [sum_range_add]
    rw [sum_eq_zero (fun i hi=>by rw [dead i (by have:=mem_range.mp hi;omega) (mem_range.mp hi),zero_mul]),zero_add,mul_sum]
    apply sum_congr rfl;intro i _;rw [Nat.add_comm K i,pow_add];ring
  · rw [Nat.sub_eq_zero_of_le (by omega),sum_range_zero,mul_zero]
    apply sum_eq_zero;intro i hi;rw [dead i (mem_range.mp hi) (by have:=mem_range.mp hi;omega),zero_mul]

/-- The lower ordinate powers really vanish on the common hit kernel.
Thus a quotient-space miss test forces the undivided row to vanish on
every zero of the native fibre, including points where degree drops. -/
theorem miss {d J l U W:ℕ} (a:Input d J l U W) (x w t y v:L) (r K:ℕ) (le:l≤J)
    (kcap:K≤J) (gain:K≤r-l) (G:Poly) (hit:constraints (received x w) 1 r a=0)
    (missed:tests x w K G a=0) (on:MvPolynomial.eval (![y,v,t]:Fin 3→L) G=0):
    MixedCubicChart.read (RingHom.id L) t x (w+y) v (row a)=0:=by
  have dvdG:G∣(slice x w K 0 a).val:=(Submodule.Quotient.mk_eq_zero _).mp missed
  obtain ⟨P,eq⟩:=dvdG
  have vanished:=congrArg (MvPolynomial.eval (![y,v,t]:Fin 3→L)) eq
  rw [map_mul,on,zero_mul] at vanished
  rw [MixedCubicRationalSite.code_fibre a x w t y v le]
  trans y^K*MvPolynomial.eval (![y,v,t]:Fin 3→L) (slice x w K 0 a).val
  · rw [at_slice,mul_sum]
    apply sum_congr rfl;intro j hj
    rw [←sum_mul,←sum_mul,←mul_assoc]
    apply congrArg (·*v^j)
    have dead (s:ℕ) (hs:s<J-j+1) (sk:s<K):((MixedCubicRationalSite.coeff (received x w) a s j).coeff 0).eval t=0:=by
      have jl:j≤l:=Nat.le_of_lt_succ (mem_range.mp hj)
      have cut:=MixedCubicRationalSite.received_coefficient a x w r hit s j (by omega) jl
      rw [X_pow_dvd_iff.mp cut 0 (by omega),eval_zero]
    have nEq:J-j+1-K=J-K+1-j:=by have:=mem_range.mp hj;omega
    rw [←nEq]
    exact drop_prefix _ _ _ _ dead
  · rw [vanished,mul_zero]

structure CodeNode (J l U:ℕ) where
  x:L
  w:L
  hitOrder:ℕ
  removed:ℕ
  withinCap:removed≤J
  withinGain:removed≤hitOrder-l
  G:Poly
  live:G≠0
  jointDegree:ℕ
  slopeDegree:ℕ
  tagDegree:ℕ
  fibreBox:G∈Box jointDegree slopeDegree tagDegree
  jointFit:jointDegree≤J-removed
  slopeFit:slopeDegree≤l
  tagFit:tagDegree≤U

def CodeNode.missCost {J l U:ℕ} (c:CodeNode J l U):ℕ:=
  MixedCubicFibre.count (J-c.removed) l U-
    MixedCubicFibre.count (J-c.removed-c.jointDegree) (l-c.slopeDegree) (U-c.tagDegree)

abbrev CodeNode.Target {J l U:ℕ} (c:CodeNode J l U):=Box (J-c.removed) l U ⧸ multiples c.G (J-c.removed) l U
instance {J l U:ℕ} (c:CodeNode J l U):Module.Free L c.Target:=Module.Free.of_divisionRing L c.Target
instance {J l U:ℕ} (c:CodeNode J l U):Module.Finite L c.Target:=Module.Finite.quotient L (multiples c.G (J-c.removed) l U)
def CodeNode.check {J l U:ℕ} (c:CodeNode J l U) (d W:ℕ):Input d J l U W→ₗ[L] c.Target:=
  tests c.x c.w c.removed c.G
theorem CodeNode.cost {J l U:ℕ} (c:CodeNode J l U):Module.finrank L c.Target≤c.missCost:=
  MixedCubicFibre.miss_rank c.live c.fibreBox c.jointFit c.slopeFit c.tagFit

#print axioms miss
#print axioms price
end
end Research6977.MixedCubicMiss

end Port_MixedCubicMiss

section Port_MixedCubicDeepWindow

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Research6977.MixedCubicDeepWindow
noncomputable section
open Finset Polynomial K1_14
open MixedCubicSourceSpace (Input Col ord vel phys tag row atom)
open MixedCubicLayer (plane)
open MixedCubicRationalSite (received constraints coefficientMap)
open scoped Polynomial Classical BigOperators

/-- Truncated coefficients after dropping K received-ordinate powers. The
target uses physical degree weight zero. Its physical slots include every
order below g, independently of the slope power. -/
def reduce {d J l U W:ℕ} (x w:L) (K g:ℕ):Input d J l U W→ₗ[L] Input 0 (J-K) l U g where
  toFun a i:=(((coefficientMap (received x w) (ord i+K) (vel i) a).coeff (phys i)).coeff (tag i))
  map_add' a b:=by funext i;simp
  map_smul' c a:=by funext i;simp

private theorem truncated {A R:Type*} [CommRing A] [CommRing R] (f:A→+*R) (p:A[X]) (h:R) (m:ℕ) (zero:h^m=0):
    p.eval₂ f h=∑ n∈range m,f (p.coeff n)*h^n:=by
  rw [eval₂_eq_sum_range' f (n:=max m (p.natDegree+1)) (by omega)]
  symm;apply sum_subset (range_mono (le_max_left ..));intro i _ notin
  have le : m ≤ i :=by simpa only [mem_range,not_lt] using notin
  rw [show i=m+(i-m) by omega,pow_add,zero,zero_mul,mul_zero]

private theorem unpack {R:Type*} [CommRing R] {d J l U W:ℕ} (a:Input d J l U W)
    (x w:L) (K g:ℕ) (ι:L→+*R) (t h y v:R) (zero:h^g=0) (le:l≤J-K):
    MixedCubicChart.read ι t h y v (row (reduce x w K g a))=
      ∑ j∈range (l+1),∑ s∈range (J-K-j+1),
        (eval₂RingHom (eval₂RingHom ι t) h) (MixedCubicRationalSite.coeff (received x w) a (s+K) j)*y^s*v^j:=by
  let c:=received x w
  let coeff:=MixedCubicRationalSite.coeff c a
  let f:=eval₂RingHom (eval₂RingHom ι t) h
  let term (s j n z:ℕ):R:=ι (((coeff (s+K) j).coeff n).coeff z)*t^z*h^n*y^s*v^j
  have block (s j:ℕ):(∑ z∈range (U+1),∑ n∈range (g+j),term s j n z)=f (coeff (s+K) j)*y^s*v^j:=by
    rw [sum_comm]
    have cut:h^(g+j)=0:=by rw [pow_add,zero,zero_mul]
    change _=((coeff (s+K) j).eval₂ (eval₂RingHom ι t) h)*_*_
    rw [truncated _ _ _ _ cut,sum_mul,sum_mul];apply sum_congr rfl;intro n _
    change _=(((coeff (s+K) j).coeff n).eval₂ ι t)*h^n*y^s*v^j
    rw [eval₂_eq_sum_range' ι (Nat.lt_succ_of_le (MixedCubicRationalSite.code_tag a x w (s+K) j n)) t,sum_mul,sum_mul,sum_mul]
  change MixedCubicChart.read ι t h y v (∑ i,atom (tag i) (phys i) (ord i) (vel i) (reduce x w K g a i))=_
  rw [map_sum]
  calc
    _=∑ i:Col 0 (J-K) l U g,term (ord i) (vel i) (phys i) (tag i):=by
      apply sum_congr rfl;intro i _
      simp only [atom,MixedCubicChart.read,coe_eval₂RingHom,eval₂_monomial];rfl
    _=∑ q∈range (J-K+1),∑ j∈range (min q l+1),∑ z∈range (U+1),∑ n∈range (g+j),term (q-j) j n z:=by
      simp only [Col,Fintype.sum_sigma,Fintype.sum_prod_type,ord,vel,phys,tag,←Fin.sum_univ_eq_sum_range]
      apply sum_congr rfl;intro q _
      apply sum_congr rfl;intro j _
      apply sum_congr rfl;intro z _
      rw [Fin.sum_univ_eq_sum_range (fun n=>term (q.val-j.val) j.val n z.val),
          Fin.sum_univ_eq_sum_range (fun n=>term (q.val-j.val) j.val n z.val)]
      simp only [zero_mul,Nat.sub_zero]
    _=∑ q∈range (J-K+1),∑ j∈range (min q l+1),f (coeff (q-j+K) j)*y^(q-j)*v^j:=by simp_rw [block]
    _=_:=(MixedCubicCodeSite.regroup (J-K) l le (fun j s=>f (coeff (s+K) j)*y^s*v^j)).symm

/-- In every ring with h^g=0, the original row equals its reduced row
multiplied by the discarded ordinate power. This includes the full
formal alternate chart modulo its required physical order. -/
theorem transport {R:Type*} [CommRing R] {d J l U W:ℕ} (a:Input d J l U W)
    (x w:L) (K g m:ℕ) (live:0<g) (le:l≤J-K) (kc:K≤J) (gain:K+g≤m-l+1)
    (hit:constraints (received x w) 1 m a=0) (ι:L→+*R) (t h y v:R) (zero:h^g=0):
    MixedCubicChart.read ι t (h+ι x) (ι w+y) v (row a)=
      y^K*MixedCubicChart.read ι t h y v (row (reduce x w K g a)):=by
  have jl:l≤J:=le.trans (Nat.sub_le ..)
  rw [MixedCubicRationalSite.code_expansion a x w ι t h y v jl,unpack a x w K g ι t h y v zero le,mul_sum]
  apply sum_congr rfl;intro j hj
  rw [←sum_mul,←sum_mul,←mul_assoc]
  apply congrArg (·*v^j)
  let f:=eval₂RingHom (eval₂RingHom ι t) h
  let c:=received x w
  have dead (s:ℕ) (hs:s<J-j+1) (small:s<K):f (MixedCubicRationalSite.coeff c a s j)=0:=by
    have jle:j≤l:=Nat.le_of_lt_succ (mem_range.mp hj)
    obtain ⟨V,eq⟩:=(pow_dvd_pow (Polynomial.X:plane) (show g≤m-l-s by omega)).trans
      (MixedCubicRationalSite.received_coefficient a x w m hit s j (by omega) jle)
    rw [eq,map_mul,map_pow,show f Polynomial.X=h from eval₂_X ..,zero,zero_mul]
  have nEq:J-j+1-K=J-K-j+1:=by have:=mem_range.mp hj;omega
  rw [←nEq];exact MixedCubicMiss.drop_prefix _ _ _ _ dead

open MixedCubicPole (Local base parameter atTag)
open MixedCubicRationalSite (Centre)

private abbrev A (t:L):=MixedCubicChart.Aux (Local t)
private abbrev fieldConst (t:L):L→+*(A t)[X]:=(Polynomial.C.comp MvPolynomial.C).comp (base t)

/-- Taylor truncation and division at the received ordinate transport a
paid rational contact to the actual row at a distinct alternate. -/
theorem alternate {d J l U W u:ℕ} (a:Input d J l U W) (x w:L) (K g m:ℕ)
    (live:0<g) (le:l≤J-K) (kc:K≤J) (gain:K+g≤m-l+1)
    (hit:constraints (received x w) 1 m a=0) (c:Centre u) (centre0:c.atX=0)
    (alt:constraints c 1 g (reduce x w K g a)=0) (t:L) (good:(c.denom.coeff 0).eval t≠0):
    ∃ B:(Local t)[X],(∀ s:L[X],Polynomial.X∣c.denom.map (evalRingHom t)*s-c.numer.map (evalRingHom t) →
      Polynomial.X∣s-B.map (atTag t)) ∧
      Polynomial.X^g∣MixedCubicChart.chart (base t) (parameter t) x (C (base t w)+B) 1 (row a):=by
  obtain ⟨B,rep,small⟩:=MixedCubicRationalSite.pole_contact c (reduce x w K g a) 1 g (by decide) (by simp) live le alt t good
  simp only [one_mul,pow_one,centre0] at rep small
  refine ⟨B,rep,?_⟩
  let hd:=(Polynomial.X:(A t)[X])
  let I:=Ideal.span {hd^g}
  let R:=(A t)[X] ⧸ I
  letI : CommRing R:=inferInstanceAs (CommRing ((A t)[X] ⧸ I))
  let π:(A t)[X]→+*R:=Ideal.Quotient.mk I
  let ι:=π.comp (fieldConst t)
  let tg:=π (C (MvPolynomial.C (parameter t)): (A t)[X])
  let h:=π hd
  let y:=π (B.map MvPolynomial.C+hd*C (MvPolynomial.X (0:Fin 2)))
  let v:=π (B.derivative.map MvPolynomial.C+C (MvPolynomial.X (0:Fin 2))+hd*C (MvPolynomial.X (1:Fin 2)))
  have z:h^g=0:=by
    change π hd^g=0;rw [←map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_refl _))
  have transform:=transport a x w K g m live le kc gain hit ι tg h y v z
  have orig:π.comp (MixedCubicChart.chart (base t) (parameter t) x (C (base t w)+B) 1)=
      MixedCubicChart.read ι tg (h+ι x) (ι w+y) v:=by
    rw [MixedCubicChart.chart,MixedCubicChart.natural]
    simp [ι,tg,h,y,v,fieldConst,hd,add_assoc]
  have reduced:π.comp (MixedCubicChart.chart (base t) (parameter t) 0 B 1)=MixedCubicChart.read ι tg h y v:=by
    rw [MixedCubicChart.chart,MixedCubicChart.natural]
    simp [ι,tg,h,y,v,fieldConst,hd,add_assoc]
  have zero:π (MixedCubicChart.chart (base t) (parameter t) 0 B 1 (row (reduce x w K g a)))=0:=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr small)
  rw [←orig,←reduced] at transform
  simp only [RingHom.comp_apply,zero,mul_zero] at transform
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp transform)

#print axioms alternate
#print axioms transport
end
end Research6977.MixedCubicDeepWindow

end Port_MixedCubicDeepWindow

section Port_MixedCubicSharedRow

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Research6977.MixedCubicSharedRow
noncomputable section
open Polynomial Finset K1_14
open MixedCubicSourceSpace (Input row)
open MixedCubicRationalSite (Centre Pole Output invoice constraints received)
open MixedCubicPole (Local atTag base parameter)
open MixedCubicElimination (JetRow)
open scoped Polynomial Classical BigOperators

structure Deep (J l:ℕ) where
  x:L
  w:L
  hit:ℕ
  order:ℕ
  positive:0<order
  drop:ℕ
  within:drop≤J
  slopes:l≤J-drop
  gain:drop+order≤hit-l+1
  width:ℕ
  alt:Centre width
  atOrigin:alt.atX=0

inductive Node (J l U:ℕ)
  | fibre (data:MixedCubicMiss.CodeNode J l U)
  | deep (data:Deep J l)

def Node.x {J l U} : Node J l U→L | .fibre c=>c.x | .deep c=>c.x
def Node.w {J l U} : Node J l U→L | .fibre c=>c.w | .deep c=>c.w
def Node.hit {J l U} : Node J l U→ℕ | .fibre c=>c.hitOrder | .deep c=>c.hit
def Node.fee {J l U} : Node J l U→ℕ
  | .fibre c=>c.missCost
  | .deep c=>invoice c.width 1 c.order (J-c.drop) l U
abbrev Node.Target {J l U} : Node J l U→Type
  | .fibre c=>c.Target
  | .deep c=>Output c.width 1 c.order (J-c.drop) l U

instance {J l U} (n:Node J l U):AddCommGroup n.Target:=by cases n <;> dsimp [Node.Target] <;> infer_instance
instance {J l U} (n:Node J l U):Module L n.Target:=
  match n with | .fibre _=>inferInstance | .deep _=>inferInstance
instance {J l U} (n:Node J l U):Module.Free L n.Target:=Module.Free.of_divisionRing L n.Target
instance {J l U} (n:Node J l U):Module.Finite L n.Target:=
  match n with | .fibre _=>inferInstance | .deep _=>inferInstance

def Node.check {J l U} (n:Node J l U) (d W:ℕ):Input d J l U W→ₗ[L] n.Target:=
  match n with
  | .fibre c=>c.check d W
  | .deep c=>(constraints c.alt 1 c.order).comp (MixedCubicDeepWindow.reduce c.x c.w c.drop c.order)

theorem Node.cost {J l U} (n:Node J l U):Module.finrank L n.Target≤n.fee:=by
  cases n with
  | fibre c=>exact c.cost
  | deep c=>exact (MixedCubicRationalSite.dimension c.width 1 c.order (J-c.drop) l U).le

def Node.Miss {J l U} (n:Node J l U) (Q:JetRow):Prop:=
  match n with
  | .fibre c=>∀ t y v,MvPolynomial.eval (![y,v,t]:Fin 3→L) c.G=0 →
      MixedCubicChart.read (RingHom.id L) t c.x (c.w+y) v Q=0
  | .deep c=>∀ t,(c.alt.denom.coeff 0).eval t≠0 →
      ∃ B:(Local t)[X],(∀ s:L[X],Polynomial.X∣c.alt.denom.map (evalRingHom t)*s-c.alt.numer.map (evalRingHom t) →
        Polynomial.X∣s-B.map (atTag t)) ∧
        Polynomial.X^c.order∣MixedCubicChart.chart (base t) (parameter t) c.x (C (base t c.w)+B) 1 Q

theorem Node.realize {d J l U W} (n:Node J l U) (a:Input d J l U W) (le:l≤J)
    (hit:constraints (received n.x n.w) 1 n.hit a=0) (miss:n.check d W a=0):n.Miss (row a):=by
  cases n with
  | fibre c=>exact fun t y v=>MixedCubicMiss.miss a c.x c.w t y v c.hitOrder c.removed le c.withinCap c.withinGain c.G hit miss
  | deep c=>exact MixedCubicDeepWindow.alternate a c.x c.w c.drop c.order c.hit c.positive c.slopes c.within c.gain hit c.alt c.atOrigin miss

/-- The complete local system uses a single integral source row. The
source counts physical coefficients with their actual, clipped widths. -/
theorem exists_row {ι κ:Type} [Fintype ι] [Fintype κ] (d J l U W:ℕ) (le:l≤J) (dp:0<d) (wp:0<W)
    (poles:ι→Pole) (nodes:κ→Node J l U)
    (room:(∑ i,invoice (poles i).tagWidth (poles i).mult (poles i).order J l U)+
      (∑ i,invoice 0 1 (nodes i).hit J l U)+(∑ i,(nodes i).fee)<
      ∑ q∈range (J+1),∑ b∈range (min q l+1),(U+1)*(W+b-d*q)):
    ∃ Q:JetRow,Q≠0 ∧ Q.natDegree≤l ∧ (MixedCubicElimination.joint Q).natDegree≤J ∧
      (MixedCubicElimination.tags Q).natDegree≤U ∧ MixedCubicWeight.height d Q<W ∧
      (∀ i,MixedCubicLayer.h^(nodes i).hit∣MixedCubicChart.chart C (Polynomial.X:L[X]) (nodes i).x (C (C (nodes i).w)) 1 Q) ∧
      (∀ i,(nodes i).Miss Q) ∧
      ∀ i t,((poles i).centre.denom.coeff 0).eval t≠0 →
        ∃ B:(Local t)[X],(∀ s:L[X],Polynomial.X^(poles i).mult∣(poles i).centre.denom.map (evalRingHom t)*s-
          (poles i).centre.numer.map (evalRingHom t) → Polynomial.X^(poles i).mult∣s-B.map (atTag t)) ∧
          Polynomial.X^((poles i).mult*(poles i).order)∣MixedCubicChart.chart (base t) (parameter t) (poles i).centre.atX B (poles i).mult Q:=by
  obtain ⟨a,nz,pole,hit,miss⟩:=MixedCubicRationalSite.common_family_kernel poles (fun i=>(nodes i).x)
    (fun i=>(nodes i).w) (fun i=>(nodes i).hit) d J l U W (fun i=>(nodes i).Target)
    (fun i=>(nodes i).check d W) (fun i=>(nodes i).fee) (fun i=>(nodes i).cost) room
  have cap:=MixedCubicSourceSpace.caps a
  refine ⟨row a,(map_ne_zero_iff _ (MixedCubicSourceSpace.injective ..)).mpr nz,cap.1,cap.2.1,cap.2.2,
    MixedCubicSourceSpace.physical a dp wp,fun i=>MixedCubicRationalSite.received_contact a (nodes i).x (nodes i).w (nodes i).hit le (hit i),
    fun i=>(nodes i).realize a le (hit i) (miss i),?_⟩
  exact fun i t=>MixedCubicRationalSite.pole_contact (poles i).centre a _ _ (poles i).positive (poles i).live
    (poles i).orderPos le (pole i) t

#print axioms exists_row
end
end Research6977.MixedCubicSharedRow

end Port_MixedCubicSharedRow

section Port_MixedCubicDeepSites

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Research6977.MixedCubicDeepSites
noncomputable section
open Finset Polynomial K1_14
open CurvatureSquares (Ordinate ordEval zView)
open MixedCubicElimination (law JetRow)
open MixedCubicPrepare (fibre)
open MixedCubicPole (Local base atTag parameter)
open scoped Polynomial Classical BigOperators

/-- The two surviving Taylor coefficients are polynomials in the tag. -/
structure DeepFibre (A B : Ordinate) (x w : L) (v : ℕ) where
  constantTerm : L[X]
  linearTerm : L[X]
  live : constantTerm ≠ 0 ∨ linearTerm ≠ 0
  constantWidth : constantTerm.natDegree ≤ v
  linearWidth : linearTerm.natDegree ≤ v
  slopeZero : fibre x A = 0
  equation : fibre x B = (Polynomial.X - C (C w))^2 *
    (C constantTerm + C linearTerm * (Polynomial.X - C (C w)))

theorem classify (A B : Ordinate) (an : A ≠ 0) (ir : Irreducible (law A B))
    (ac : A.natDegree ≤ 2) (bc : B.natDegree ≤ 3) (v : ℕ) (width : (zView B).natDegree ≤ v)
    (x w : L) (deep : Polynomial.X^3 ∣ MixedCubicChart.chart C (Polynomial.X : L[X]) x (C (C w)) 1 (law A B)) :
    Nonempty (DeepFibre A B x w v) := by
  obtain ⟨az, dbl⟩ := MixedCubicPoleCredit.code_shape A B ac x w 3 le_rfl deep
  let f := fibre x B
  let q := taylor (C w) f
  have fd : f.natDegree ≤ 3 := natDegree_map_le.trans bc
  have qd : q.natDegree ≤ 3 := (natDegree_taylor ..).le.trans fd
  have low (i : ℕ) (hi : i < 2) : q.coeff i = 0 := X_pow_dvd_iff.mp dbl i hi
  have cap (i : ℕ) : (q.coeff i).natDegree ≤ v := by
    change ((taylor (C w) f).coeff i).natDegree ≤ v
    rw [taylor_coeff, eval_eq_sum_range]
    apply natDegree_sum_le_of_forall_le
    intro j _
    rw [hasseDeriv_coeff, ← map_pow, ← nsmul_eq_mul]
    apply (natDegree_mul_C_le ..).trans
    apply (natDegree_smul_le ..).trans
    dsimp only [f, fibre, coe_mapRingHom, coeff_map, coe_evalRingHom]
    rw [coeff_map]
    exact (CurvatureSquares.node_height ..).trans ((CurvatureSquares.coeff_caps ..).2.trans width)
  have form : q = Polynomial.X^2 * (C (q.coeff 2) + C (q.coeff 3) * Polynomial.X) := by
    have e := q.as_sum_range_C_mul_X_pow' (n := 4) (by omega)
    simp only [sum_range_succ, sum_range_zero, zero_add, low 0 (by decide), low 1 (by decide),
      map_zero, zero_mul] at e
    calc
      q = _ := e
      _ = _ := by ring
  have original : f = (Polynomial.X - C (C w))^2 *
      (C (q.coeff 2) + C (q.coeff 3) * (Polynomial.X - C (C w))) := by
    apply taylor_injective (C w)
    rw [taylor_mul, taylor_pow, taylor_X_sub_C, map_add, taylor_mul, taylor_C, taylor_C, taylor_X_sub_C]
    exact form
  have live : q.coeff 2 ≠ 0 ∨ q.coeff 3 ≠ 0 := by
    by_contra! dead
    exact (MixedCubicPrepare.fibre_live A B an ir x).resolve_left (not_not.mpr az)
      (by change f = 0; rw [original, dead.1, dead.2]; simp)
  exact ⟨⟨q.coeff 2, q.coeff 3, live, cap 2, cap 3, az, original⟩⟩

variable {A B : Ordinate} {x w : L} {v : ℕ}

/-- A true miss satisfies the undivided linear equation even at a base tag. -/
theorem DeepFibre.miss (s : DeepFibre A B x w v) (t : L) (S : L[X])
    (onLaw : ordEval t S A * S.derivative = ordEval t S B) (missed : S.eval x ≠ w) :
    s.constantTerm.eval t + s.linearTerm.eval t * (S.eval x - w) = 0 := by
  have node := MixedCubicPrepare.at_node x t S
  have hit := congrArg (Polynomial.eval x) onLaw
  rw [eval_mul, node, s.slopeZero, eval₂_zero, zero_mul, node, s.equation] at hit
  simp only [eval₂_mul, eval₂_pow, eval₂_sub, eval₂_X, eval₂_C, eval₂_add, coe_evalRingHom, eval_C] at hit
  exact (mul_eq_zero.mp hit.symm).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr missed))

/-- If the rational alternate is undefined at a true miss, both tag coefficients vanish. -/
theorem DeepFibre.guard (s : DeepFibre A B x w v) :
    ∃ g : L[X], g ≠ 0 ∧ g.natDegree ≤ v ∧
      ∀ t S, ordEval t S A * S.derivative = ordEval t S B → S.eval x ≠ w →
        g.eval t ≠ 0 → s.linearTerm.eval t ≠ 0 ∧ s.constantTerm.eval t ≠ 0 := by
  by_cases linear : s.linearTerm = 0
  · refine ⟨s.constantTerm, s.live.resolve_right (not_not.mpr linear), s.constantWidth, ?_⟩
    intro t S onLaw missed good
    exact False.elim (good (by simpa [linear] using s.miss t S onLaw missed))
  · refine ⟨s.linearTerm, linear, s.linearWidth, ?_⟩
    intro t S onLaw missed good
    refine ⟨good, ?_⟩
    intro zero
    have eq := s.miss t S onLaw missed
    rw [zero, zero_add] at eq
    exact (mul_ne_zero good (sub_ne_zero.mpr missed)) eq

/-- Count failed guards across the same marked words. A word discarded here
has at least 21 failed sites. Distinct failed sites can share all their tags. -/
theorem guard_count {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (D : Finset ι) (T : Finset α) (tag : α → L) (inj : Set.InjOn tag (T : Set α))
    (g : ι → L[X]) (v : ℕ) (valid : ∀ i ∈ D, g i ≠ 0 ∧ (g i).natDegree ≤ v) :
    let lost := T.filter fun z => 20 < (D.filter fun i => (g i).eval (tag z) = 0).card
    21 * lost.card ≤ D.card * v := by
  intro lost
  let bad (z : α) := D.filter fun i => (g i).eval (tag z) = 0
  have each (i : ι) (hi : i ∈ D) :
      (T.filter fun z => (g i).eval (tag z) = 0).card ≤ v := by
    exact (CurvatureSquares.root_count (inj.mono (show (↑(T.filter _) : Set α) ⊆ ↑T from
      fun _ h => (mem_filter.mp h).1)) _ (valid i hi).1 (fun z hz => (mem_filter.mp hz).2)).trans (valid i hi).2
  calc
    21 * lost.card = ∑ _z ∈ lost, 21 := by simp [Nat.mul_comm]
    _ ≤ ∑ z ∈ lost, (bad z).card := sum_le_sum fun z hz => (mem_filter.mp hz).2
    _ ≤ ∑ z ∈ T, (bad z).card := sum_le_sum_of_subset (filter_subset ..)
    _ = ∑ i ∈ D, (T.filter fun z => (g i).eval (tag z) = 0).card := by
      simp only [bad, card_filter]; rw [sum_comm]
    _ ≤ ∑ _i ∈ D, v := sum_le_sum each
    _ = D.card * v := by simp

private theorem read_ext {R : Type*} [CommRing R] {ι κ : L →+* R}
    {t t' x x' y y' v v' : R} (maps : ι = κ) (tags : t = t') (coords : x = x')
    (values : y = y') (slopes : v = v') :
    MixedCubicChart.read ι t x y v = MixedCubicChart.read κ t' x' y' v' := by
  subst_vars; rfl

/-- A tag specialization and a translation of the two free jet coordinates
move a chart to any constant centre with the same physical residue. -/
private theorem recenter (t x y : L) (b : (Local t)[X]) (n : ℕ) (P : JetRow)
    (res : Polynomial.X ∣ C y - b.map (atTag t))
    (cut : Polynomial.X ^ n ∣ MixedCubicChart.chart (base t) (parameter t) x b 1 P) :
    Polynomial.X ^ n ∣ MixedCubicChart.chart (RingHom.id L) t x (C y) 1 P := by
  obtain ⟨r, eq⟩ := res
  have value : b.map (atTag t) + Polynomial.X * r = C y := by rw [← eq]; abel
  have speed : b.derivative.map (atTag t) + r + Polynomial.X * r.derivative = 0 := by
    have d := congrArg Polynomial.derivative value
    rw [derivative_add, derivative_mul, derivative_map, derivative_X, one_mul, derivative_C] at d
    simpa only [add_assoc] using d
  let R := (MixedCubicChart.Aux L)[X]
  let liftP : L[X] →+* R := mapRingHom MvPolynomial.C
  let c : L →+* R := C.comp MvPolynomial.C
  let u : R := C (MvPolynomial.X (0 : Fin 2))
  let v : R := C (MvPolynomial.X (1 : Fin 2))
  let σ := MvPolynomial.eval₂Hom (c.comp (atTag t)) (![liftP r + u, liftP r.derivative + v] : Fin 2 → R)
  let φ := eval₂RingHom σ (Polynomial.X : R)
  have ph : φ Polynomial.X = Polynomial.X := eval₂_X ..
  have sc (a : Local t) : φ (C (MvPolynomial.C a)) = c (atTag t a) := by simp [φ, σ]
  have cu : φ (C (MvPolynomial.X (0 : Fin 2))) = liftP r + u := by simp [φ, σ]
  have cv : φ (C (MvPolynomial.X (1 : Fin 2))) = liftP r.derivative + v := by simp [φ, σ]
  have trans (a : (Local t)[X]) : φ (a.map MvPolynomial.C) = liftP (a.map (atTag t)) := by
    change (a.map MvPolynomial.C).eval₂ σ Polynomial.X = _
    rw [eval₂_map]
    have same : σ.comp MvPolynomial.C = c.comp (atTag t) := by ext1 z; simp [σ]
    rw [same, ← eval₂_map]
    change (a.map (atTag t)).eval₂ (C.comp MvPolynomial.C) Polynomial.X = _
    rw [← eval₂_map, eval₂_C_X]
    rfl
  have naturalBase : φ.comp ((C.comp MvPolynomial.C).comp (base t)) = c := by
    ext1 z
    change φ (C (MvPolynomial.C (base t z))) = _
    rw [sc, show atTag t (base t z) = z from RingHom.congr_fun (MixedCubicPole.at_base t) z]
  have val' := congrArg liftP value
  have sp' := congrArg liftP speed
  simp only [map_add, map_mul, map_zero] at val' sp'
  have lx : liftP Polynomial.X = Polynomial.X := Polynomial.map_X _
  have lc : liftP (C y) = c y := Polynomial.map_C ..
  rw [lx, lc] at val'
  rw [lx] at sp'
  have same : φ.comp (MixedCubicChart.chart (base t) (parameter t) x b 1) =
      MixedCubicChart.chart (RingHom.id L) t x (C y) 1 := by
    let c₀ : Local t →+* (MixedCubicChart.Aux (Local t))[X] := C.comp MvPolynomial.C
    dsimp only [MixedCubicChart.chart]
    refine (MixedCubicChart.natural (c₀.comp (base t)) _ _ _ _ φ).trans (read_ext ?_ ?_ ?_ ?_ ?_)
    · exact naturalBase
    · exact (sc _).trans (congrArg c (MixedCubicPole.at_parameter t))
    · rw [map_add, ph]
      exact congrArg (Polynomial.X + ·) ((sc _).trans (congrArg c (RingHom.congr_fun (MixedCubicPole.at_base t) x)))
    · simp only [pow_one, map_add, map_mul, ph, cu, trans, Polynomial.map_C]
      exact (show liftP (b.map (atTag t)) + Polynomial.X * (liftP r + u) = c y + Polynomial.X*u by
        rw [mul_add, ← add_assoc, val'])
    · simp only [pow_one, Nat.sub_self, pow_zero, Nat.cast_one, one_mul, map_add, map_mul, ph, cu, cv, trans,
        derivative_C, Polynomial.map_zero, zero_add]
      exact (show liftP (b.derivative.map (atTag t)) + (liftP r + u) +
          Polynomial.X * (liftP r.derivative + v) = u + Polynomial.X * v by linear_combination sp')
  have dv := map_dvd φ cut
  rw [map_pow, ph, show φ (MixedCubicChart.chart (base t) (parameter t) x b 1 P) = _ from
    RingHom.congr_fun same P] at dv
  exact dv

def DeepFibre.centre (s : DeepFibre A B x w v) : MixedCubicRationalSite.Centre v where
  atX := 0
  numer := C (-s.constantTerm)
  denom := C s.linearTerm
  numerBound := by
    unfold MixedCubicRationalSite.width
    rw [Bivariate.swap_C, natDegree_map_eq_of_injective C_injective, natDegree_neg]
    exact s.constantWidth
  denomBound := by
    unfold MixedCubicRationalSite.width
    rw [Bivariate.swap_C, natDegree_map_eq_of_injective C_injective]
    exact s.linearWidth

private theorem DeepFibre.simple (s : DeepFibre A B x w v) (t y : L) (missing : y ≠ w)
    (unit : s.linearTerm.eval t ≠ 0) (eq : s.constantTerm.eval t + s.linearTerm.eval t*(y-w)=0) :
    ¬ Polynomial.X^2 ∣ taylor y ((fibre x B).map (evalRingHom t)) := by
  intro high
  have zero := X_pow_dvd_iff.mp high 1 (by decide)
  rw [taylor_coeff_one, s.equation] at zero
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C, coe_evalRingHom, eval_C, derivative_mul, derivative_add,
    derivative_C, derivative_pow, derivative_sub, derivative_X, sub_zero, zero_mul, mul_one,
    zero_add, eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C, eq] at zero
  exact (mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr missing)) unit) (by simpa [eq] using zero)

def DeepFibre.window (s : DeepFibre A B x w v) (J l hit order drop : ℕ) (pos : 0 < order)
    (within : drop ≤ J) (slopes : l ≤ J-drop) (gain : drop+order ≤ hit-l+1) :
    MixedCubicSharedRow.Deep J l where
  x := x
  w := w
  hit := hit
  order := order
  positive := pos
  drop := drop
  within := within
  slopes := slopes
  gain := gain
  width := v
  alt := s.centre
  atOrigin := rfl

/-- Every regular true miss gives the exact site consumed after removing
any number of powers of the same native cubic. -/
theorem DeepFibre.site (s : DeepFibre A B x w v) (ac : A.natDegree ≤ 2)
    (t : L) (S : L[X]) (Q : JetRow) (onLaw : ordEval t S A * S.derivative = ordEval t S B)
    (missed : S.eval x ≠ w) (regular : s.linearTerm.eval t ≠ 0)
    {J l U hit order drop : ℕ} (pos : 0 < order) (within : drop ≤ J)
    (slopes : l ≤ J-drop) (gain : drop+order ≤ hit-l+1)
    (paid : (MixedCubicSharedRow.Node.deep (U := U) (s.window J l hit order drop pos within slopes gain)).Miss Q)
    (j : ℕ) : MixedCubicLedger.Site t S Q (law A B) x order 2 j := by
  have alt := s.miss t S onLaw missed
  have good : (s.centre.denom.coeff 0).eval t ≠ 0 := by simpa [centre] using regular
  obtain ⟨b, represents, contact⟩ := paid t good
  have cancel : s.linearTerm.eval t * (S.eval x-w) = -s.constantTerm.eval t := by linear_combination alt
  have congruent : Polynomial.X ∣ s.centre.denom.map (evalRingHom t)*C (S.eval x-w) -
      s.centre.numer.map (evalRingHom t) := by
    rw [show s.centre.denom=C s.linearTerm from rfl, show s.centre.numer=C (-s.constantTerm) from rfl,
      Polynomial.map_C, Polynomial.map_C, coe_evalRingHom, eval_neg, ← C_mul, cancel, sub_self]
    exact dvd_zero _
  have displacement := represents (C (S.eval x-w)) congruent
  have residue : Polynomial.X ∣ C (S.eval x) - (C (base t w)+b).map (atTag t) := by
    convert displacement using 1
    rw [Polynomial.map_add, Polynomial.map_C, show atTag t (base t w)=w from RingHom.congr_fun (MixedCubicPole.at_base t) w, map_sub]
    abel
  refine Or.inl ⟨1,C (base t w)+b, ?_, ?_, contact⟩
  · rw [pow_one, X_dvd_iff, coeff_sub, taylor_coeff_zero]
    have h := X_dvd_iff.mp residue
    rwa [coeff_sub, coeff_C_zero] at h
  · intro native
    have dbl := MixedCubicPoleCredit.specialized_double_root A B ac t x (S.eval x)
      (recenter t x (S.eval x) (C (base t w)+b) 3 (law A B) residue native)
    exact s.simple t (S.eval x) missed regular alt dbl

/-- Use the compulsory fibres of the original law as the shortening set.
A compulsory fibre of the normalized law away from the locator pulls back
to one on the original cubic, including its tag-degree bound. -/
theorem compulsory_before_shortening {a b g : Ordinate} (loc off : L[X]) (x w : L)
    (unit : loc.eval x ≠ 0) (an : A ≠ 0) (ir : Irreducible (law A B))
    (width : (zView B).natDegree ≤ v) (gy : g.natDegree = 0)
    (sa : MixedCubicShorten.slope A loc off = g*a) (sb : MixedCubicShorten.rhs A B loc off = g*b)
    (now : MixedCubicPrepare.compulsory a b x ((w-off.eval x)/loc.eval x) v) :
    MixedCubicPrepare.compulsory A B x w v := by
  let l := loc.eval x
  let o := off.eval x
  let h : L[X][X] := C (C o) + C (C l)*Polynomial.X
  let inv : L[X][X] := C (C l⁻¹)*(Polynomial.X-C (C o))
  have lu : l ≠ 0 := unit
  have phys (p : L[X]) : fibre x (MixedCubicRestore.phys p) = C (C (p.eval x)) := by
    simp only [fibre, MixedCubicRestore.phys, coe_mapRingHom, Polynomial.map_C, coe_evalRingHom]
    congr 1
    rw [eval_map]
    exact Polynomial.eval₂_hom (p:=p) Polynomial.C x
  have aff (P : Ordinate) : fibre x (MixedCubicShorten.aff loc off P) = (fibre x P).comp h := by
    change (fibre x) (P.eval₂ C _) = _
    rw [Polynomial.hom_eval₂, map_add, map_mul, phys, phys,
      show (fibre x) Polynomial.X = Polynomial.X from Polynomial.map_X _]
    change P.eval₂ ((fibre x).comp C) h = (P.map (evalRingHom (C x))).comp h
    have maps : (fibre x).comp C = C.comp (evalRingHom (C x)) := by
      apply RingHom.ext; intro z
      exact Polynomial.map_C ..
    rw [maps, comp, eval₂_map]
  have back : h.comp inv = Polynomial.X := by
    simp only [h, inv, add_comp, mul_comp, C_comp, X_comp]
    rw [← mul_assoc, ← C_mul, ← C_mul, mul_inv_cancel₀ lu, map_one, map_one, one_mul]
    abel
  obtain ⟨az,c,cn,_,r,positive,form⟩ := now
  have sa' := congrArg (fibre x) sa
  change fibre x (MixedCubicRestore.phys loc*MixedCubicShorten.aff loc off A) = _ at sa'
  rw [map_mul, phys, aff, map_mul, az, mul_zero] at sa'
  have zero := (mul_eq_zero.mp sa').resolve_left (C_ne_zero.mpr (C_ne_zero.mpr unit))
  have origA : fibre x A = 0 := by
    have rev := congrArg (fun z : L[X][X] => z.comp inv) zero
    simpa only [comp_assoc, back, comp_X, zero_comp] using rev
  have sb' := congrArg (fibre x) sb
  change fibre x (MixedCubicShorten.aff loc off B - _ * MixedCubicShorten.aff loc off A) = _ at sb'
  rw [map_sub, map_mul, aff A, zero, mul_zero, sub_zero, aff B, map_mul, form] at sb'
  let gc := (g.coeff 0).eval (C x)
  have gd : fibre x g = C gc := by
    conv_lhs => rw [eq_C_of_natDegree_eq_zero gy]
    exact Polynomial.map_C ..
  rw [gd] at sb'
  let coeff := gc*c*C (l⁻¹^r)
  have shift : inv-C (C ((w-o)/l)) = C (C l⁻¹)*(Polynomial.X-C (C w)) := by
    simp only [inv, div_eq_mul_inv, map_mul, map_sub]
    ring
  have old : fibre x B = C coeff*(Polynomial.X-C (C w))^r := by
    have rev := congrArg (fun z : L[X][X] => z.comp inv) sb'
    simp only [comp_assoc, back, comp_X, mul_comp, C_comp, pow_comp, sub_comp, X_comp] at rev
    rw [shift, mul_pow] at rev
    simpa only [coeff, map_mul, map_pow] using rev.trans (by ring)
  have coefflive : coeff ≠ 0 := fun z => ((MixedCubicPrepare.fibre_live A B an ir x).resolve_left
    (not_not.mpr origA)) (by rw [old,z,map_zero,zero_mul])
  have top : (fibre x B).coeff r = coeff := by
    let P := (Polynomial.X - C (C w) : L[X][X])^r
    have pd : P.natDegree=r := by simp [P,natDegree_pow]
    have mon : P.Monic := (monic_X_sub_C _).pow _
    rw [old, coeff_C_mul]
    change coeff * P.coeff r = coeff
    rw [← pd, coeff_natDegree, mon, mul_one]
  refine ⟨origA,coeff,coefflive,?_,r,positive,old⟩
  rw [← top]
  simp only [fibre, coe_mapRingHom, coeff_map, coe_evalRingHom]
  exact (CurvatureSquares.node_height ..).trans ((CurvatureSquares.coeff_caps ..).2.trans width)

theorem fourth_compulsory (A B : Ordinate) (an : A ≠ 0) (ir : Irreducible (law A B))
    (ac : A.natDegree ≤ 2) (bc : B.natDegree ≤ 3) (v : ℕ) (width : (zView B).natDegree ≤ v)
    (x w : L) (four : Polynomial.X^4 ∣ MixedCubicChart.chart C (Polynomial.X : L[X]) x (C (C w)) 1 (law A B)) :
    MixedCubicPrepare.compulsory A B x w v := by
  obtain ⟨s⟩ := classify A B an ir ac bc v width x w ((pow_dvd_pow _ (by decide : 3≤4)).trans four)
  have tri := (MixedCubicPoleCredit.code_shape A B ac x w 4 (by decide) four).2
  have c := X_pow_dvd_iff.mp tri 2 (by decide)
  rw [s.equation, taylor_mul, taylor_pow, taylor_X_sub_C, map_add, taylor_C, taylor_mul, taylor_C, taylor_X_sub_C,
    coeff_X_pow_mul'] at c
  simp only [le_refl, ite_true, Nat.sub_self, coeff_add, coeff_C_zero, coeff_mul_X_zero, add_zero] at c
  refine ⟨s.slopeZero,s.linearTerm,s.live.resolve_left (not_not.mpr c),s.linearWidth,3,by decide,?_⟩
  rw [s.equation, c, map_zero, zero_add]; ring

/-- The node and its alternate are chosen once from the normalized cubic;
the exceptional sites can subsequently vary with the retained word. -/
def Guarded {ι α : Type} [DecidableEq ι] [DecidableEq α] (D : Finset ι) (T : Finset α)
    (x w : ι → L) (tag : α → L) (S : α → L[X]) (A B : Ordinate) (v : ℕ) : Prop :=
  ∃ (shape : ∀ i : D, DeepFibre A B (x i) (w i) v) (kept : Finset α),
    kept ⊆ T ∧ 21*(T \ kept).card ≤ D.card*v ∧
    ∀ z∈kept, ∃ failures : Finset D, failures.card ≤ 20 ∧
      ∀ i ∉ failures, (S z).eval (x i) ≠ w i → ((shape i).linearTerm.eval (tag z) ≠ 0)

theorem guarded {ι α : Type} [DecidableEq ι] [DecidableEq α] (D : Finset ι) (T : Finset α)
    (x w : ι → L) (tag : α → L) (inj : Set.InjOn tag (T : Set α)) (S : α → L[X])
    (A B : Ordinate) (an : A ≠ 0) (ir : Irreducible (law A B)) (ac : A.natDegree ≤ 2)
    (bc : B.natDegree ≤ 3) (v : ℕ) (width : (zView B).natDegree ≤ v)
    (deep : ∀ i∈D, Polynomial.X^3 ∣ MixedCubicChart.chart C (Polynomial.X : L[X]) (x i) (C (C (w i))) 1 (law A B))
    (onLaw : ∀ z∈T,ordEval (tag z) (S z) A*(S z).derivative=ordEval (tag z) (S z) B) :
    Guarded D T x w tag S A B v := by
  let shape (i : D) := Classical.choice (classify A B an ir ac bc v width (x i) (w i) (deep i i.2))
  choose guard nonzero bound safe using fun i : D => (shape i).guard
  let fails (z : α) := (univ : Finset D).filter fun i => (guard i).eval (tag z)=0
  let lost := T.filter fun z => 20 < (fails z).card
  have size : 21*lost.card ≤ D.card*v := by
    simpa only [card_univ,Fintype.card_coe] using guard_count univ T tag inj guard v (fun i _ => ⟨nonzero i,bound i⟩)
  refine ⟨shape,T \ lost,sdiff_subset,?_,?_⟩
  · exact (Nat.mul_le_mul_left 21 (card_le_card (show T \ (T \ lost) ⊆ lost from
      fun z hz => by by_contra absent; exact (mem_sdiff.mp hz).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,absent⟩)))).trans size
  · intro z hz
    obtain ⟨mem,retained⟩ := mem_sdiff.mp hz
    refine ⟨fails z, Nat.le_of_not_gt (fun tooMany => retained (mem_filter.mpr ⟨mem,tooMany⟩)),?_⟩
    intro i good missed
    exact (safe i (tag z) (S z) (onLaw z mem) missed
      (fun zero => good (mem_filter.mpr ⟨mem_univ _,zero⟩))).1

open K1 K1_14_1 Lower6960
private abbrev φ := algebraMap K L

/-- At 54,000 compulsory fibres the existing common-agreement count pays
the entire cubic, including the initial normalization tags. Otherwise every
compulsory fibre is shortened, and all remaining charts have order at most three. -/
theorem selected {top u del Γ} (M : P1.ModelAt top u del) (F : P1.FamilyAt 179720 M Γ)
    (lo : 2295 ≤ M.overhead) (hi : M.overhead ≤ 2328)
    (G : Jet) (gi : Irreducible G) (gs : G.natDegree = 1)
    (src : MixedCubicNative.NativeLaw G) (two : src.A.natDegree=2) :
    let v := MixedCubicNative.tagWidth G
    ∃ (removed : Finset I) (T : Finset K) (loc off : L[X]) (S : K → L[X]) (a b : Ordinate),
      removed.card ≤ 54000 ∧ T ⊆ MixedCubicNative.OnCubic M F G ∧
      (MixedCubicNative.OnCubic M F G).card ≤ T.card+(removed.card+2)*v ∧
      loc = FrobeniusLocator.locator nodeL removed ∧ loc.natDegree = removed.card ∧
      (∀ z∈T,liftPoly (F.scalar z)=off+loc*S z ∧ (S z).natDegree≤131071+M.overhead.toNat-removed.card) ∧
      a ≠ 0 ∧ a.natDegree = 2 ∧ b.natDegree ≤ 3 ∧ (zView a).natDegree ≤ v ∧ (zView b).natDegree ≤ v ∧
      Irreducible (law a b) ∧
      (∀ z∈T,ordEval (φ (M.label z)) (S z) a*(S z).derivative=ordEval (φ (M.label z)) (S z) b) ∧
      ((MixedCubicNative.OnCubic M F G).card ≤ 17397674102538474+54001*v ∨ removed.card < 54000 ∧
        let recv := fun i => (φ (M.word i)-off.eval (nodeL i))/loc.eval (nodeL i)
        let chartAt := fun i => MixedCubicChart.chart C (Polynomial.X : L[X]) (nodeL i) (C (C (recv i))) 1 (law a b)
        (∀ i ∉ removed, ¬ Polynomial.X^4 ∣ chartAt i) ∧
        Guarded ((univ \ removed).filter fun i => Polynomial.X^3 ∣ chartAt i)
          T nodeL recv (fun z => φ (M.label z)) S a b v) := by
  intro v
  let T₀ := MixedCubicNative.OnCubic M F G
  have inj : Function.Injective M.label := fun _ _ eq => sub_left_inj.mp eq
  obtain ⟨A,B,bad,data⟩ := MixedCubicNative.folded src gi gs two T₀ F.scalar M.label inj
    (fun z hz => (mem_filter.mp hz).2)
  change MixedCubicNative.GraphData F G A B bad at data
  let allSites := univ.filter fun i => MixedCubicPrepare.compulsory A B (nodeL i) (φ (M.word i)) v
  obtain ⟨removed,sub,card⟩ := exists_subset_card_eq (s:=allSites) (min_le_left allSites.card 54000)
  have cap : removed.card ≤ 54000 := card.trans_le (min_le_right ..)
  have sites (i : I) (hi : i∈removed) := (mem_filter.mp (sub hi)).2
  obtain ⟨T,off,loc,S,a,b,subT,fee,_,degree,words,na,dy,db,za,zb,ir,locator,⟨g,gy,sa,sb⟩,onLaw⟩ :=
    MixedCubicPrepare.prepare_with_factors M F G A B bad data removed (by omega) sites
  refine ⟨removed,T,loc,off,S,a,b,cap,subT,fee,locator,degree,words,na,dy,db,za,zb,ir,onLaw,?_⟩
  by_cases full : removed.card=54000
  · left
    let regular := MixedCubicNative.OnCubic M F G \ bad
    have rare (i : I) (mem : i∈removed) :
        (regular.filter fun z => (F.scalar z).eval (node i)≠M.word i).card ≤ v := by
      apply le_trans (card_le_card (t := regular.filter (fun z => (liftPoly (F.scalar z)).eval (nodeL i)≠φ (M.word i))) ?_)
        (MixedCubicPrepare.compulsory_misses M F G A B bad data i (sites i mem))
      intro z hz
      obtain ⟨kept,miss⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨kept,fun eq => miss (φ.injective ((Polynomial.eval_map_apply φ _).symm.trans eq))⟩
    have paid := CompulsoryWords.count M F regular (sdiff_subset.trans (filter_subset ..)) lo hi removed full rare
    have size := card_sdiff_add_card_eq_card data.2.2.2.2.2.2.1
    change regular.card+bad.card=(MixedCubicNative.OnCubic M F G).card at size
    have fee := data.2.2.2.2.2.2.2.1
    change bad.card≤v at fee
    change regular.card≤17397674102538474+54000*v at paid
    omega
  refine Or.inr ⟨by omega,?_⟩
  have all : removed=allSites := eq_of_subset_of_card_le sub (by omega)
  let recv (i : I) := (φ (M.word i)-off.eval (nodeL i))/loc.eval (nodeL i)
  let chartAt (i : I) := MixedCubicChart.chart C (Polynomial.X : L[X]) (nodeL i) (C (C (recv i))) 1 (law a b)
  constructor
  · intro i kept fourth
    have unit : loc.eval (nodeL i) ≠ 0 := by
      rw [locator]; exact fun zero => kept ((FrobeniusLocator.Principal.locator_eval_zero_iff nodeL
        (φ.injective.comp node.injective) removed i).mp zero)
    have now := fourth_compulsory a b na ir dy.le db v zb (nodeL i) (recv i) fourth
    have old := compulsory_before_shortening loc off (nodeL i) (φ (M.word i)) unit data.1
      data.2.2.2.2.2.1 data.2.2.2.2.1 gy sa sb now
    exact kept (all ▸ (mem_filter.mpr ⟨mem_univ _,old⟩ : i∈allSites))
  · apply guarded _ T nodeL recv _ (fun _ _ _ _ h => sub_left_inj.mp (φ.injective h)) S a b na ir dy.le db v zb
    · intro i hi; exact (mem_filter.mp hi).2
    · exact onLaw

#print axioms selected

end
end Research6977.MixedCubicDeepSites

end Port_MixedCubicDeepSites
