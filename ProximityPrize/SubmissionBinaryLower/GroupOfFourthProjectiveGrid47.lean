import ProximityPrize.SubmissionBinaryLower.GroupOfFourthMoveLoss47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthMoveTFit47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthMoveGlobal47
import ProximityPrize.SubmissionBinaryLower.GroupOfSquarePayment6430
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthMoveRes47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthBundle47
set_option Elab.async false

section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}



attribute [local irreducible] Ndom
set_option maxHeartbeats 900000
open B6407Prefix.Sphere47 (Tloss47 Tloss47_t)

section
structure ProjectiveFit47 (D:KerD45Data) (t:K[X]) (db du ix loss:ℕ) : Prop where
  size : db+t.natDegree+du+ix+loss≤9000
  span : 3*(db+t.natDegree+ix)+2*(loss+Tloss47 D t)≤20000
  ha : (D.gj 2).natDegree+4*ix+5242874≤ D.W_F
  hb : (D.gj 1).natDegree+2*ix+2+5242874≤2097152+D.W_F
  ok : 325223020740072-1085524375*((D.W_F:ℤ)-5242874)-3104700318*(D.n0:ℤ)-1065256734*(D.n1:ℤ)+
    1302626789*(D.n3:ℤ)+
    7000000*((B6407H16Total.nativeExceptional D:ℤ)+(D.n0:ℤ)+(D.n1:ℤ)+(D.n3:ℤ))+
    8223387500*(db:ℤ)+9665000000*(t.natDegree:ℤ)+8580000000*(ix:ℤ)+1086000000*((HeightSlack47 D ix:ℤ)+(du:ℤ))+
    8451200000*(loss:ℤ)+5600000000*(Tloss47 D t:ℤ) ≤ 5160000000000



namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

noncomputable section
namespace LinearJet
variable {f} (j : f.LinearJet)

namespace Pencil
variable {j} (p : j.Pencil)

open AlphaTerminalLog6430 AlphaTerminalLog6430.Motion47

local notation "L₀" => AlgebraicClosure K
open B6430Wall1R
variable {p} {z y:K} {m n:K[X]}

private theorem step1 (a b w i:ℕ)
    (ha:a+4*i+5242874≤ w) (hb:b+2*i+2+5242874≤2097152+w) :
    let sl:=min i (min (w-(a+4*i+5242874)) (2097152+w-(b+2*i+2+5242874)))
    a+4*i+sl+5242874≤ w ∧ b+2*i+sl+2+5242874≤2097152+w := by
  dsimp only
  omega

private theorem step2 {a b c i l n:ℕ} (h:2*(a+b+i)+c≤1266) (u:l≤ n) (v:n≤7152) : a+b+c+i+l≤9000 := by omega

private theorem span2 {a b c i l n:ℕ} (h:2*(a+b+i)+c≤1266) (u:l≤ n) (v:n≤7152) : 3*(a+b+i)+2*l≤20000 := by omega

theorem Spec47.move_fit_budget47 {s:KerD45Syzygy D} {wR:f.Rich}
    (b:Reduced.Equiv.Agree wR y s) (h:GInput47 s) (g:p.Good y)
    (a:p.Spec47 z m) (flat:p.d z y=0) (c:IsCoprime (p.r y) (p.wj47 z m))
    {T₀ U V:K[X]} (tp:TInput47 D T₀) (cp:IsCoprime (p.r y) T₀)
    (hu:j.h y=U*V) (cv:IsCoprime (p.r y) V) (du:U∣p.r y^84333)
    (ix:ℕ)
    (ha:(D.gj 2).natDegree+4*ix+5242874≤ D.W_F)
    (hb:(D.gj 1).natDegree+2*ix+2+5242874≤2097152+D.W_F)
    (tail : 1000000*((D.W_F:ℤ)-5242874)+2417031*(D.n0:ℤ)+1208394*(D.n1:ℤ)-
     1109437*(D.n3:ℤ)-74473*((denominator (D.gj 2)).natDegree:ℤ)+
     23848*(B6407H16Total.nativeExceptional D:ℤ) < 277548000000)
    (loss:ℕ) (lm:loss≤ D.n0)
    (gate : (D.n0≤680 ∧ 100000*((D.W_F:ℤ)-5242874)+211665*(D.n0:ℤ)+130422*(D.n1:ℤ)+295459*(loss:ℤ)+200000*(Tloss47 D T₀:ℤ) ≤29987053000+119748*(D.n3:ℤ))
      ∨ (680≤ D.n0 ∧ 100000*((D.W_F:ℤ)-5242874)+227771*(D.n0:ℤ)+130566*(D.n1:ℤ)+241563*(loss:ℤ)+200000*(Tloss47 D T₀:ℤ) ≤29989006000+119716*(D.n3:ℤ))) :
    ProjectiveFit47 D T₀ (p.r y).natDegree U.natDegree ix loss := by
  obtain ⟨u,v,w,R,T,A,B,input,sh,tg,bad,zero,⟨data⟩⟩:=move_fit47 h
  have un:U≠0:=left_ne_zero_of_mul (show U*V≠0 from hu ▸ j.hn y g.mem)
  have moved (d:A.TerminalData B w) : ChargeSupport47 d (p.r y) (T₀^2*U) := by
    apply a.support47 b input d g flat c tp.tn cp hu cv du
    intro x h kind site pr hx
    exact tp.price d input.p0 input.bn input.qn input.p2 input.q2 input.r2 x h kind site pr
  obtain ⟨_,_,a0,b0,e,_⟩:=tp.charges
  have ht:=move_core47 (D:=D) (T₀:=T₀) ⟨a0,e⟩
  let sl:=HeightSlack47 D ix
  obtain ⟨la,lb⟩:=step1 _ _ _ _ ha hb
  have det:=det_cap input data ix sl la lb
  obtain ⟨sz,ok⟩:=move_tfit_cap47 _ _ _ g.rn tp.tn un input sh tg bad zero moved
    ix sl ht la lb det tail loss lm gate
  exact ⟨step2 sz lm ((Nat.le_add_right _ _).trans h.bound.2.1),by have :=Tloss47_t D tp.tn; have :=h.bound.2.1; omega,ha,hb,ok⟩

end Pencil

end LinearJet
end

end Family47
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end

section
namespace ProximityPrize.SubmissionBinaryLower.Tangent47
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6407TerminalResultant (planeMap planeValue)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6407Table4Common
open B6407HybridP64 (A BadOn6407)
open B6401FactorBound (G_val)
open B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407LowTangent
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5700
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index


open B6407NativeLabelAssembly B6407NativePlace B6407GateOrdinary B6430StrongFourthGates
open B6402MixedDegree
open B6407MixedTotal (regular three)
open B6407HybridP64 (linePow)

section
def Fits1 (D:KerD45Data) (J:ℕ) : Prop :=
  (D.n0≤680 ∧ 100000*(D.W_F-5242874)+211665*D.n0+130422*D.n1+295459*D.a0+200000*J≤29987053000+119748*D.n3) ∨
  (680≤ D.n0 ∧ 100000*(D.W_F-5242874)+227771*D.n0+130566*D.n1+241563*D.a0+200000*J≤29989006000+119716*D.n3)


theorem Fits1.fits47 {D:KerD45Data} {J:ℕ} (h:Fits1 D J) : Fits47 D := by
  unfold Fits1 at h
  unfold Fits47
  omega

theorem Fits1.mono {D:KerD45Data} {J r:ℕ} (h:Fits1 D J) (le:r≤ J) : Fits1 D r := by
  unfold Fits1 at *
  omega

noncomputable def Joint47 {u₀ u₁:I→ K} {q:ℕ} (g:Model u₀ u₁ q) : Finset I :=
  Finset.univ.filter fun i=>g.k i=1 ∧ ∀(z:K) (P:K[X]) (Az:Finset I), NativeAt g z P Az → i∈Az

theorem joint_one47 {u₀ u₁:I→ K} {q:ℕ} {g:Model u₀ u₁ q} {i:I} (h:i∈Joint47 g) :
    g.k i=1 := (Finset.mem_filter.mp h).2.1

theorem joint_hits47 {u₀ u₁:I→ K} {q:ℕ} {g:Model u₀ u₁ q} {z:K} {P:K[X]} {Az:Finset I}
    (d:NativeAt g z P Az) : Joint47 g⊆Az :=
  fun i h=>(Finset.mem_filter.mp h).2.2 z P Az d
end
end ProximityPrize.SubmissionBinaryLower.Tangent47
end

section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}


section
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section
namespace LinearJet.Pencil.Reduced
open Anchor47
variable {B:K→ K[X]}

def Bound47Joint : Prop :=
  ∀{u₀ u₁:I→ K} {q:ℕ} {S:Finset K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
    {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced},
    q=1∨q=2 → f.Hard → f.Wider → ResidualWindow g →
    (x:Pin f w g P Az) → ∀ {B:K→ K[X]} (rate:ℕ),
    ((SideG x p B ∧ (∀z h, Tangent47.Fits1 (x.d z h).D (Tangent47.Joint47 g).card) ∧ rate=1700000000000000000) ∨ (AbSide47 x p B ∧ rate=280000000000000000)) →
    ∀u:v.Equiv w, Chosen u g B → ∀U:Finset K, (∀y∈U,u.Admit B g y) →
    ∃D⊆U,U.card≤ D.card+rate∧(D.image u.tag47).card≤90000010000


end LinearJet.Pencil.Reduced
end
end Family47
end
section
attribute [local irreducible] Ndom
set_option maxHeartbeats 350000

local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀

open B6407Prefix B6430Wall1R B6401QuotInterp N47
open Family47
namespace Projective47
noncomputable section

def zmap (x:L₀) : K[X] →+* L₀ := (evalRingHom x).comp (mapRingHom N47.ι)

theorem zapply (x:L₀) (p:K[X]) : zmap x p=(p.map N47.ι).eval x :=rfl
theorem zcop (p q:K[X]) : IsCoprime p q ↔ ∀x:L₀,zmap x p≠0 ∨ zmap x q≠0 := by
  rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K L₀]
  simp only [aeval_def,eval₂_eq_eval_map,zapply]

theorem at_real47 (D:KerD45Data) : D.f0.eval D.P+D.P.derivative*D.f1.eval D.P=0 := by
  have hF0 : D.f0.eval D.P + D.P.derivative * D.f1.eval D.P = 0 := by
    have hFdeg : D.F.natDegree ≤ 1 := by
      unfold F
      refine (natDegree_sum_le _ _).trans (Finset.sup_le fun e _ => ?_)
      dsimp only [Function.comp_apply]
      have hm := (mem_kerDIdxFinset_iff wY D.W_F 1 D.hwY_pos e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
      refine natDegree_mul_le.trans ?_
      have h1 : (cC (D.f_coord e)).natDegree = 0 := by unfold cC; simp
      have h2 : (kerDBasisPoly (A := K) e.1).natDegree ≤ e.1.1 + e.1.2.1 := by
        unfold kerDBasisPoly cR cY cX
        refine natDegree_mul_le.trans ?_
        have hb : ((C X ^ 2 : ContactPoly K) ^ e.1.2.2.1).natDegree = 0 := by
          rw [← map_pow, ← map_pow, natDegree_C]
        rw [hb, add_zero]
        refine natDegree_mul_le.trans ?_
        have ha : ((C (C X) ^ 2 : ContactPoly K) ^ e.1.2.2.2).natDegree = 0 := by
          rw [← map_pow, ← map_pow, natDegree_C]
        rw [ha, add_zero]
        refine natDegree_mul_le.trans (Nat.add_le_add (natDegree_X_pow_le _) ?_)
        refine natDegree_pow_le.trans ?_
        have hlin : (C X + C (C X) * X : ContactPoly K).natDegree ≤ 1 :=
          (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
        nlinarith
      omega
    have hFexp : D.F = C D.f0 + C D.f1 * X := by
      apply Polynomial.ext; intro m; cases m with
      | zero => simp [f0, f1]
      | succ m' => cases m' with
        | zero => simp [f0, f1]
        | succ m'' =>
            rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hFdeg (by omega))]
            simp [coeff_C, coeff_mul_X]
    have hv : evalContact D.F D.P=0 := by
      unfold KerD45Data.F
      exact D.hFvan
    rw [hFexp] at hv
    simp only [evalContact, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      eval_add, eval_mul, eval_C, eval_X, Polynomial.coe_evalRingHom] at hv
    simpa [mul_comm] using hv

  exact hF0

theorem nat_prim (ct:ChartNative47 D) (x:L₀) :
    D.f0.map (zmap x)≠0 ∨ D.f1.map (zmap x)≠0 := by
  have t:=ct.prim x
  rw [shifted_fibre,shifted_fibre] at t
  simpa only [zmap, f,h, Polynomial.map_map, taylor_zero] using t

theorem h0 (D:KerD45Data) :
    D.f1=C (D.gj 2)*X^4+C (D.gj 1)*X^2+C (D.gj 0) := by
  rw [D.f1_eq_sum,Fin.sum_univ_three]
  norm_num
  ring

theorem f0 (D:KerD45Data) :
    D.f0=C (Mi D 0)+C (Mi D 1)*X^2+C (Mi D 2)*X^4+
    C (D.gj 0).derivative*X+C (D.gj 1).derivative*X^3+C (D.gj 2).derivative*X^5 := by
  apply Polynomial.funext
  intro q
  rw [←fOne]
  simp [liftF]

theorem primitive_at (ct:ChartNative47 D) (x:L₀)
    (an:zmap x (D.gj 2)=0) (bn:zmap x (D.gj 1)=0) (cn:zmap x (D.gj 0)=0)
    (ad:zmap x (D.gj 2).derivative=0) (bd:zmap x (D.gj 1).derivative=0)
    (m1:zmap x (Mi D 1)=0) (m2:zmap x (Mi D 2)=0) :
    zmap x (D.gj 0).derivative≠0 := by
  intro cd
  have hh : D.f1.map (zmap x)=0 := by rw [h0];simp [an,bn,cn]
  have ff : D.f0.map (zmap x)=C (zmap x (Mi D 0)) := by rw [f0];simp [ad,bd,cd,m1,m2]
  have e:=congrArg (zmap x) (at_real47 D)
  rw [map_add,map_mul,map_zero,←eval_map_apply,←eval_map_apply,ff,hh,
    eval_zero,mul_zero,add_zero,eval_C] at e
  apply (nat_prim ct x).resolve_right (not_not.mpr hh)
  rw [ff,e,C_0]

end
end Projective47
end
section
attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000

local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀

open B6407Prefix B6430Wall1R B6401QuotInterp N47
open Family47
namespace Projective47
noncomputable section

structure Normal (D:KerD45Data) (t:K[X]) where
  G : K[X]
  A : K[X]
  B : K[X]
  C₀ : K[X]
  tn : t≠0
  gt : G∣t
  gn : G≠0
  reduced : ∀x:L₀,zmap x t=0 → zmap x A≠0 ∨ zmap x B≠0 ∨ zmap x C₀≠0
  a : D.gj 2=t^4*(G*A)
  b : D.gj 1=t^2*(G*B)
  c : D.gj 0=G*C₀
  m2 : t^2*G^2∣Mi D 2
  m1 : G^2∣Mi D 1

private theorem sqfac {g p:K[X]} (cp:IsCoprime g g.derivative) (dg:g∣p)
    (fp:p.derivative=0) : g^2∣p := by
  obtain ⟨a,rfl⟩:=dg
  rw [derivative_mul] at fp
  have div : g∣g.derivative*a := by
    refine ⟨-a.derivative,?_⟩
    rw [mul_neg]
    exact eq_neg_of_add_eq_zero_left fp
  rw [pow_two]
  exact mul_dvd_mul_left _ (cp.dvd_of_dvd_mul_left div)

private theorem van {x:L₀} {p q:K[X]} (a:zmap x p=0) (h:p∣q) : zmap x q=0 := by
  obtain ⟨r,rfl⟩:=h
  rw [map_mul,a,zero_mul]

variable {t:K[X]}

private theorem zgcd {x:L₀} {p q:K[X]} (a:zmap x p=0) (b:zmap x q=0) :
    zmap x (EuclideanDomain.gcd p q)=0 := by
  rw [EuclideanDomain.gcd_eq_gcd_ab,map_add,map_mul,map_mul,a,b]
  ring

theorem normal47 (ct:ChartNative47 D) (tp:TInput47 D t) : Nonempty (Normal D t) := by
  obtain ⟨m2,m1,a,b,ea,eb,_⟩:=tp.charges
  let g:=EuclideanDomain.gcd t (EuclideanDomain.gcd a (EuclideanDomain.gcd b (D.gj 0)))
  have gt:g∣t := EuclideanDomain.gcd_dvd_left _ _
  have right:g∣EuclideanDomain.gcd a (EuclideanDomain.gcd b (D.gj 0)) :=
    EuclideanDomain.gcd_dvd_right _ _
  have right':g∣EuclideanDomain.gcd b (D.gj 0):=
    right.trans (EuclideanDomain.gcd_dvd_right _ _)
  have gn:g≠0:=ne_zero_of_dvd_ne_zero tp.tn gt
  obtain ⟨A,hA⟩:=right.trans (EuclideanDomain.gcd_dvd_left _ _)
  obtain ⟨B,hB⟩:=right'.trans (EuclideanDomain.gcd_dvd_left _ _)
  obtain ⟨C₀,hC⟩:=right'.trans (EuclideanDomain.gcd_dvd_right _ _)
  have nz (x:L₀) (h:zmap x t=0) (c:zmap x (D.gj 0)=0) : zmap x (D.gj 0).derivative≠0 := by
    refine primitive_at ct x ?_ ?_ c ?_ ?_ (van h m1) (van h ((dvd_pow_self _ (by decide : 3≠0)).trans m2))
    · rw [ea,map_mul,map_pow,h];simp
    · rw [eb,map_mul,map_pow,h];simp
    · rw [ea,derivative_mul,derivative_fourth,zero_mul,zero_add,map_mul,map_pow,h];simp
    · rw [eb,derivative_mul,derivative_square,zero_mul,zero_add,map_mul,map_pow,h];simp
  have cop:IsCoprime g g.derivative := by
    apply (zcop _ _).mpr
    intro x
    by_cases h:zmap x g=0
    · right
      have n:=nz x (van h gt) (van h ⟨_,hC⟩)
      rw [hC,derivative_mul,map_add,map_mul,map_mul,h,zero_mul,add_zero] at n
      exact left_ne_zero_of_mul n
    · exact Or.inl h
  have m1':g^2∣Mi D 1 := sqfac cop (gt.trans m1) (derivative_comp_square _)
  have m2':t^2*g^2∣Mi D 2 := by
    obtain ⟨s,e⟩:=m2
    rw [pow_succ,mul_assoc] at e
    have d:derivative (Mi D 2)=0:=derivative_comp_square _
    rw [e,derivative_mul,derivative_square,zero_mul,zero_add] at d
    rw [e]
    exact mul_dvd_mul_left _ (sqfac cop (gt.trans (dvd_mul_right _ _))
      ((mul_eq_zero.mp d).resolve_left (pow_ne_zero _ tp.tn)))
  refine ⟨⟨g,A,B,C₀,tp.tn,gt,gn,?_,by rw [ea,hA],by rw [eb,hB],hC,m2',m1'⟩⟩
  intro x h
  by_contra! no
  have ha:zmap x a=0:=by rw [hA,map_mul,no.1,mul_zero]
  have hb:zmap x b=0:=by rw [hB,map_mul,no.2.1,mul_zero]
  have hc:zmap x (D.gj 0)=0:=by rw [hC,map_mul,no.2.2,mul_zero]
  have hg:zmap x g=0:=zgcd h (zgcd ha (zgcd hb hc))
  have n:=nz x h hc
  rw [hC,derivative_mul,map_add,map_mul,map_mul,hg,no.2.2,mul_zero,zero_mul,zero_add] at n
  exact n rfl

end
end Projective47
end
section
attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000

local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀

open B6407Prefix B6430Wall1R B6401QuotInterp N47
open Family47 Family47.S47
namespace Projective47.Normal
noncomputable section

variable {t:K[X]} (n:Normal D t)

def form (a b:K[X]) := n.A*a^4+n.B*a^2*b^2+n.C₀*b^4

theorem hform (a b:K[X]) :
    liftH D a (b*t)=t^4*n.G*n.form a b := by
  rw [liftH,n.a,n.b,n.c,form]
  ring

theorem hscaled : ∃h:K[X][X],sc D.f1 t 4 = C (t^4*n.G)*h := by
  refine ⟨C n.A*X^4+C n.B*X^2+C n.C₀,?_⟩
  apply Polynomial.funext
  intro b
  rw [hval D n.tn]
  have e:=n.hform b 1
  simpa [form] using e

theorem fscaled : ∃f:K[X][X],C t*sc D.f0 t 5 + sc D.f1 t 4*(C t.derivative*X)
    = C (t^4*n.G^2)*f := by
  obtain ⟨a,ta⟩:=n.gt
  obtain ⟨b,e1⟩:=n.m1
  obtain ⟨c,e2⟩:=n.m2
  refine ⟨C (a^2*Mi D 0)+C b*X^2+C c*X^4+
    C (a*n.C₀).derivative*X+C (a*n.B).derivative*X^3+C (a*n.A).derivative*X^5,?_⟩
  have d (k:K[X]) : t*(n.G*k).derivative+t.derivative*(n.G*k)=n.G^2*(a*k).derivative := by
    rw [add_comm,←derivative_mul,congrArg (fun u=>u*(n.G*k)) ta,show n.G*a*(n.G*k)=n.G^2*(a*k) by ring,
      derivative_mul,derivative_square,zero_mul,zero_add]
  apply Polynomial.funext
  intro u
  simp only [eval_add,eval_mul,eval_C,eval_X,eval_pow,fval _ n.tn,hval _ n.tn]
  rw [liftF,liftH,e1,e2,n.a,n.b,n.c,
    show derivative (t^2*(n.G*n.B))=t^2*(n.G*n.B).derivative by rw [derivative_mul,derivative_square,zero_mul,zero_add],
    show derivative (t^4*(n.G*n.A))=t^4*(n.G*n.A).derivative by rw [derivative_mul,derivative_fourth,zero_mul,zero_add]]
  have e0:t^2=n.G^2*a^2:=(congrArg (·^2) ta).trans (mul_pow _ _ _)
  linear_combination t^4*Mi D 0*e0+t^4*u*d n.C₀+t^4*u^3*d n.B+t^4*u^5*d n.A

theorem t_resultant : t^12*n.G^13 ∣ D.ResY := by
  obtain ⟨h,hh⟩:=n.hscaled
  obtain ⟨f,ff⟩:=n.fscaled
  have E:=scaled D t 0
  rw [taylor_zero,taylor_zero] at E
  have ht:(sc D.f1 t 4).natDegree≤4:=by rw [hsc,natDegree_scaleRoots,D.f1_natDegree_eq]
  have lt:(C t.derivative*(X:K[X][X])).natDegree≤1:=natDegree_mul_le.trans (by simp)
  have e : t^24*D.ResY=(t^4*n.G^2)^4*(t^4*n.G)^5*resultant f h 5 4 := by
    calc
      _ = resultant (C t*sc D.f0 t 5 + sc D.f1 t 4*(C t.derivative*X)) (sc D.f1 t 4) 5 4 := by
        rw [resultant_add_mul_left _ _ _ _ _ (Nat.add_le_add_right lt 4) ht,
          resultant_C_mul_left,E]
        unfold KerD45Data.ResY
        ring
      _ = _ := by
        rw [show (sc D.f1 t 4)=C (t^4*n.G)*h from hh] at ff ⊢
        rw [ff,resultant_C_mul_left,resultant_C_mul_right,mul_assoc]
  refine ⟨resultant f h 5 4,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 24 n.tn)
  rw [e]
  ring

end
end Projective47.Normal
end
section
attribute [local irreducible] Ndom
set_option maxHeartbeats 350000

local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀

open B6407Prefix B6430Wall1R B6401QuotInterp N47
open Family47
namespace Projective47.Normal
noncomputable section

variable {t:K[X]} (n:Normal D t)
variable {U:Finset K} {P S:K→ K[X]}

def traceH (x:L₀) := C (zmap x n.A)*X^4+C (zmap x n.B)*X^2+C (zmap x n.C₀)

theorem traceDeg (x:L₀) : (n.traceH x).natDegree≤4 := by
  unfold traceH
  apply (natDegree_add_le _ _).trans
  refine max_le ((natDegree_add_le _ _).trans ?_) (by simp)
  exact max_le (natDegree_mul_le.trans (by simp)) (natDegree_mul_le.trans (by simp))

theorem traceNe {x:L₀} (tx:zmap x t=0) : n.traceH x≠0 := by
  intro eq
  have a:=congrArg (fun r:L₀[X]=>r.coeff 4) eq
  have b:=congrArg (fun r:L₀[X]=>r.coeff 2) eq
  have c:=congrArg (fun r:L₀[X]=>r.coeff 0) eq
  norm_num [traceH, coeff_C_mul,coeff_X_pow] at a b c
  exact (n.reduced x tx).elim (· a) (fun u=>u.elim (· b) (· c))

theorem traceRoot {x:L₀} {p s:K[X]} (sn:zmap x s≠0) (v:zmap x (n.form p s)=0) :
    (n.traceH x).eval (zmap x p/zmap x s)=0 := by
  simp only [form,map_add,map_mul,map_pow] at v
  simp only [traceH,eval_add,eval_mul,eval_C,eval_X,eval_pow]
  field_simp
  linear_combination v

theorem trim (U:Finset K) (P S:K→ K[X])
    (cop:∀i∈U,IsCoprime (S i) t)
    (pair:∀i∈U,∀j∈U,i≠j→ IsCoprime t (P i*S j+P j*S i)) :
    ∃V⊆U,U.card≤ V.card+4*t.natDegree ∧
      ∀y∈V,IsCoprime t (n.form (P y) (S y)) := by
  let roots:=(t.map N47.ι).roots.toFinset
  let bad (x:L₀):=U.filter fun y=>zmap x (n.form (P y) (S y))=0
  have tn:t.map N47.ι≠0:=(Polynomial.map_ne_zero_iff N47.ι.injective).mpr n.tn
  have bound (x:L₀) (hx:x∈roots) : (bad x).card≤4 := by
    have tx:zmap x t=0:=(mem_roots tn).mp (Multiset.mem_toFinset.mp hx)
    let ratio (i:K):=zmap x (P i)/zmap x (S i)
    have sn (i:K) (hi:i∈bad x) : zmap x (S i)≠0:=
      ((zcop _ _).mp (cop i (Finset.mem_filter.mp hi).1) x).resolve_right (not_not.mpr tx)
    have inj : Set.InjOn ratio ↑(bad x) := by
      intro i hi j hj eq
      by_contra ne
      have hh:=((zcop _ _).mp (pair i (Finset.mem_filter.mp hi).1 j
        (Finset.mem_filter.mp hj).1 ne) x).resolve_left (not_not.mpr tx)
      apply hh
      rw [map_add,map_mul,map_mul,(div_eq_div_iff (sn i hi) (sn j hj)).mp eq]
      exact CharTwo.add_self_eq_zero _
    have sub:(bad x).image ratio⊆(n.traceH x).roots.toFinset:=by
      intro r hr
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hr
      exact Multiset.mem_toFinset.mpr ((mem_roots (n.traceNe tx)).mpr
        (n.traceRoot (sn i hi) (Finset.mem_filter.mp hi).2))
    rw [←Finset.card_image_of_injOn inj]
    exact (Finset.card_le_card sub).trans
      ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans (n.traceDeg _)))
  have count:roots.card≤ t.natDegree :=(Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans natDegree_map_le)
  have cut:(roots.biUnion bad).card≤4*t.natDegree :=
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum bound)).trans (by
      rw [Finset.sum_const,Nat.nsmul_eq_mul,mul_comm]
      exact Nat.mul_le_mul_left _ count)
  refine ⟨U \ roots.biUnion bad,Finset.sdiff_subset,?_,?_⟩
  · have c:U.card≤(U \ roots.biUnion bad).card+(roots.biUnion bad).card:=
      Finset.card_le_card_sdiff_add_card
    omega
  intro i hi
  obtain ⟨hu,ne⟩:=Finset.mem_sdiff.mp hi
  apply (zcop _ _).mpr
  intro x
  by_cases tx:zmap x t=0
  · right
    intro hz
    exact ne (Finset.mem_biUnion.mpr ⟨x,Multiset.mem_toFinset.mpr ((mem_roots tn).mpr tx),
      Finset.mem_filter.mpr ⟨hu,hz⟩⟩)
  · exact Or.inl tx

end
end Projective47.Normal
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end

section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X

variable {D:KerD45Data}

open B6430Wall1R B6407NativePlace B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
attribute [local irreducible] Ndom
open B6407NativePlace.Fourth47.Projective47 (zcop zmap zapply)
section
structure Graph47 (D:KerD45Data) (U:Finset K) (P S:K→ K[X]) (r t u g:K[X]) (ix loss:ℕ) : Prop where
  rn : r≠0
  tn : t≠0
  un : u≠0
  gn : g≠0
  ur : u∣r^84333
  gt : g∣t
  rt : IsCoprime r t
  rc : IsCoprime r Ndom
  clear : ∀ i:I,2≤ D.k i→ t.eval (BinaryIRSProfile.domain i)≠0
  res : r^20*u^9∣D.ResY
  trs : t^12*g^13∣D.ResY
  base : ∀y∈U,S y≠0 ∧ (S y).natDegree≤ r.natDegree ∧
    IsCoprime (S y) Ndom ∧ IsCoprime (S y) (D.gj 2) ∧ IsCoprime (S y) t ∧ IsCoprime (S y) r
  cop : ∀y∈U,IsCoprime (P y) (S y)
  deg : ∀y∈U,(P y).natDegree≤1048575+(S y).natDegree+t.natDegree+ix
  graph : ∀y∈U,liftC D (P y) (S y*t)=0 ∧ liftH D (P y) (S y*t)≠0
  rm : ∀y∈U,∃M:K[X],liftH D (P y) (S y*t)=r^4*u*M ∧ IsCoprime M r
  tm : ∀y∈U,∃M:K[X],liftH D (P y) (S y*t)=t^4*g*M ∧ IsCoprime M t
  many : ∀y∈U,1479141≤(fitsProjective47 D (P y) (S y*t) t).card+loss
  pair : ∀y∈U,∀z∈U,y≠z→
    P y*S z+P z*S y≠0 ∧ r∣P y*S z+P z*S y

theorem grid_unit47 {p:K[X]} (h:IsCoprime p Ndom) (i:I) :
    p.eval (BinaryIRSProfile.domain i)≠0 := by
  obtain ⟨a,b,e⟩:=h
  have v:=congrArg (fun q:K[X]=>q.eval (BinaryIRSProfile.domain i)) e
  intro z
  have l:Ndom.eval (BinaryIRSProfile.domain i)=0:=by exact B6407ExteriorNative.locator_root i
  simp [z,l] at v

theorem factor47 (p q:K[X]) (qn:q≠0) :
    ∃a b d:K[X],p=d*a ∧ q=d*b ∧ IsCoprime a b := by
  let d:=EuclideanDomain.gcd p q
  obtain ⟨a,pa⟩:=EuclideanDomain.gcd_dvd_left p q
  obtain ⟨b,qb⟩:=EuclideanDomain.gcd_dvd_right p q
  have dn:d≠0:=left_ne_zero_of_mul (qb ▸ qn : d*b≠0)
  have e:=EuclideanDomain.gcd_eq_gcd_ab p q
  refine ⟨a,b,d,pa,qb,EuclideanDomain.gcdA p q,EuclideanDomain.gcdB p q,?_⟩
  apply mul_left_cancel₀ dn
  rw [mul_one]
  change d*_=d
  linear_combination -(EuclideanDomain.gcdA p q)*pa-(EuclideanDomain.gcdB p q)*qb-e

theorem hmul47 (D:KerD45Data) (d p q:K[X]) :
    liftH D (d*p) (d*q)=d^4*liftH D p q := by
  unfold liftH
  ring
end
section
variable {U:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix loss:ℕ}

theorem take47 {a b d M r:K[X]} (dn:d≠0) (c:IsCoprime d r) (cc:IsCoprime d b)
    (e:d^4*a=r^4*b*M) (mc:IsCoprime M r) :
    ∃m:K[X],a=r^4*b*m ∧ IsCoprime m r := by
  have cop:IsCoprime (d^4) (r^4*b):=(c.pow_right.mul_right cc).pow_left
  obtain ⟨m,em⟩:=cop.dvd_of_dvd_mul_left (show d^4∣r^4*b*M from ⟨a,e.symm⟩)
  refine ⟨m,?_,mc.of_isCoprime_of_dvd_left ⟨d^4,em.trans (mul_comm _ _)⟩⟩
  apply mul_left_cancel₀ (pow_ne_zero 4 dn)
  rw [e,em]
  ring


theorem normalizeGraph47 (ct:ChartNative47 D) (tp:TInput47 D t)
    (b:Projective47 D U P S r t u ix loss)
    (pair:∀i∈U,∀j∈U,i≠j→ IsCoprime t (P i*S j+P j*S i)) :
    ∃V⊆U,U.card≤ V.card+4*t.natDegree ∧
      ∃ (A B:K→ K[X]) (g:K[X]), Graph47 D V A B r t u g ix loss := by
  obtain ⟨n⟩:=Projective47.normal47 ct tp
  obtain ⟨V,sub,sz,tm⟩:=n.trim U P S (fun i hi=>(b.base i hi).2.2.2.2.1) pair
  choose! A B d pa sb cop using fun i (hi:i∈V)=>factor47 (P i) (S i) (b.base i (sub hi)).1
  have dn (i:K) (hi:i∈V) : d i≠0 ∧ B i≠0 := by
    have h:= (b.base i (sub hi)).1
    rw [sb i hi] at h
    exact ⟨left_ne_zero_of_mul h,right_ne_zero_of_mul h⟩
  have dd (i:K) (hi:i∈V) : (d i).natDegree+(B i).natDegree=r.natDegree := by
    rw [←natDegree_mul (dn i hi).1 (dn i hi).2,←sb i hi,(b.base i (sub hi)).2.1]
  have dl (i:K) (hi:i∈V) : d i∣S i := ⟨_,sb i hi⟩
  have hn (i:K) (hi:i∈V) : liftH D (P i) (S i*t)=(d i)^4*liftH D (A i) (B i*t) := by
    rw [pa i hi,sb i hi,mul_assoc,hmul47]
  have cr (i:K) (hi:i∈V) : IsCoprime (d i) r :=
    (b.base i (sub hi)).2.2.2.2.2.of_isCoprime_of_dvd_left (dl i hi)
  refine ⟨V,sub,sz,A,B,n.G,b.rn,b.tn,b.un,n.gn,b.ur,n.gt,b.rt,b.rc,b.clear,b.res,
    n.t_resultant,?_,cop,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨_,_,p,q,w,h⟩:=b.base i (sub hi)
    have div:B i∣S i:=⟨d i,(sb i hi).trans (mul_comm _ _)⟩
    exact ⟨(dn i hi).2,by have:=dd i hi;omega,p.of_isCoprime_of_dvd_left div,
      q.of_isCoprime_of_dvd_left div,w.of_isCoprime_of_dvd_left div,h.of_isCoprime_of_dvd_left div⟩
  · intro i hi
    by_cases z:A i=0
    · simp [z]
    have h:=b.deg i (sub hi)
    rw [pa i hi,natDegree_mul (dn i hi).1 z] at h
    have :=dd i hi
    omega
  · intro i hi
    obtain ⟨g,pn,_⟩:=b.graph i (sub hi)
    rw [pa i hi,sb i hi,mul_assoc,scale_lift47] at g
    rw [hn i hi] at pn
    exact ⟨(mul_eq_zero.mp g).resolve_left (pow_ne_zero _ (dn i hi).1),right_ne_zero_of_mul pn⟩
  · intro i hi
    obtain ⟨_,_,M,e,mc⟩:=b.graph i (sub hi)
    exact take47 (dn i hi).1 (cr i hi)
      ((cr i hi).pow_right.of_isCoprime_of_dvd_right b.ur) ((hn i hi).symm.trans e) mc
  · intro i hi
    have cp: IsCoprime (d i) t := (b.base i (sub hi)).2.2.2.2.1.of_isCoprime_of_dvd_left (dl i hi)
    exact take47 (dn i hi).1 cp (cp.of_isCoprime_of_dvd_right n.gt)
      ((hn i hi).symm.trans (n.hform (P i) (S i))) (tm i hi).symm
  · intro i hi
    have h:=(b.base i (sub hi)).2.2.1.of_isCoprime_of_dvd_left (dl i hi)
    apply (b.many i (sub hi)).trans
    apply Nat.add_le_add_right
    apply Finset.card_le_card
    intro k hk
    obtain ⟨mem,w,e⟩:=Finset.mem_filter.mp hk
    refine Finset.mem_filter.mpr ⟨mem,w,?_⟩
    rw [pa i hi,sb i hi,mul_assoc,eval_mul,eval_mul] at e
    apply mul_left_cancel₀ (grid_unit47 h k)
    rw [e]
    ring
  · intro i hi j hj ne
    obtain ⟨nz,v⟩:=b.pair i (sub hi) j (sub hj) ne
    have eq:P i*S j+P j*S i=d i*d j*(A i*B j+A j*B i):=by
      rw [pa i hi,sb i hi,pa j hj,sb j hj]
      ring
    rw [eq] at nz v
    exact ⟨right_ne_zero_of_mul nz,((cr i hi).mul_left (cr j hj)).symm.dvd_of_dvd_mul_left v⟩
end
section
variable {U:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix loss:ℕ}

structure Slot47 where
  d:Deck L
  live:K→ Prop
  word:K→ L[X]

namespace Slot47
noncomputable section
variable (a:Slot47)
def scored (i:K) (k:List L) : Prop := a.live i ∧ keyMatches k (a.word i)
def value (i:K) (k:List L) : ℤ :=
  (if a.scored i k then 100000 else 0)-(a.d.wt k:ℤ)
def credit (i:K) : ℕ := if a.live i then a.d.reward (a.word i) else 0
def both (i j:K) := a.d.keys.filter fun k=>a.scored i k ∧ a.scored j k
def cnt (i j:K) := (a.both i j).card

theorem self (i:K) : a.cnt i i=if a.live i then a.d.count (a.word i) else 0 := by
  unfold cnt both Deck.count
  rw [Finset.card_filter]
  by_cases q:a.live i <;> simp [scored,q]

theorem points (i:K) :
    a.credit i = ∑k∈a.d.keys,if a.scored i k then a.d.wt k else 0 := by
  unfold credit Deck.reward
  by_cases q:a.live i <;> simp [scored,q]

theorem trace (i j:K) :
    (∑k∈a.d.keys,a.value i k*a.value j k) =
      (a.d.cost:ℤ)+10000000000*(a.cnt i j:ℤ)-100000*((a.credit i:ℤ)+(a.credit j:ℤ)) := by
  rw [points,points]
  unfold Deck.cost cnt both
  rw [Finset.card_filter]
  push_cast
  simp only [Finset.mul_sum, ←Finset.sum_add_distrib, ←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _=>?_
  by_cases p:a.scored i k <;> by_cases q:a.scored j k <;> simp [value,p,q] <;> ring

theorem bound (i j:K) (m:ℕ)
    (test:∀k:ℕ,a.live i→ a.live j→ X^k ∣ a.word i-a.word j→ k≤ m) :
    a.cnt i j≤ m := by
  let code (k:List L):=k.length-1
  have pos (k:List L) (hk:k∈a.both i j) : 0< k.length :=
    List.length_pos_iff.mpr (a.d.pos _ (Finset.mem_filter.mp hk).1)
  have inj : Set.InjOn code ↑(a.both i j) := by
    intro k hk l hl eq
    have pk:=pos k hk
    have pl:=pos l hl
    have ak:=(Finset.mem_filter.mp hk).2.1.2
    have al:=(Finset.mem_filter.mp hl).2.1.2
    unfold code at eq
    refine List.ext_get (by omega) ?_
    intro z hk hl
    exact (ak ⟨z,hk⟩).symm.trans (al ⟨z,hl⟩)
  have sub:(a.both i j).image code⊆Finset.range m := by
    intro z hz
    obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨⟨li,ak⟩,lj,bk⟩:=(Finset.mem_filter.mp hk).2
    have ub := test k.length li lj (X_pow_dvd_iff.mpr fun w hw=>by
      rw [coeff_sub,sub_eq_zero]
      exact (ak ⟨w,hw⟩).trans (bk ⟨w,hw⟩).symm)
    have pk:=pos k hk
    unfold code
    rw [Finset.mem_range]
    omega
  unfold cnt
  rw [←Finset.card_image_of_injOn inj]
  exact (Finset.card_le_card sub).trans_eq (Finset.card_range _)

def blank : Slot47 :=
  ⟨⟨∅,fun _=>0,by simp,by simp⟩,fun _=>False,fun _=>0⟩

@[simp] theorem blank_cost : blank.d.cost=0 := by simp [blank,Deck.cost]
@[simp] theorem blank_credit (i:K) : blank.credit i=0 := by simp [credit,blank]
@[simp] theorem blank_cnt (i j:K) : blank.cnt i j=0 := by simp [cnt,both,blank,scored]

end
end Slot47
end
section
variable {U:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix loss:ℕ}
theorem scalar_scale47 (D:KerD45Data) (u:K[X]) :
    resultant (F47 D u) (H47 D u) 5 4=(u.map ι)^20*resultant47 D := by
  have m:=S47.scaled D u 0
  rw [taylor_zero,taylor_zero] at m
  unfold F47 H47 large47
  rw [resultant_map_map,m]
  unfold resultant47 f h
  rw [resultant_map_map,map_mul,map_pow]
  rfl

theorem scalar_upper47 (D:KerD45Data) (u:K[X]) :
    (F47 D u).natDegree≤5 ∧ (H47 D u).natDegree=4 := by
  constructor
  · apply natDegree_map_le.trans
    unfold S47.sc
    apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_scaleRoots]
    exact D.f0_natDegree_le
  · unfold H47 large47
    rw [S47.hsc,natDegree_map_eq_of_injective (map_injective ι ι.injective),
      natDegree_scaleRoots,D.f1_natDegree_eq]

theorem scalar_sect47 {u Q P b:K[X]} (un:u≠0) (der:u.derivative=0) (e:u=Q*b) (g:liftC D P Q=0 ∧ liftH D P Q≠0) :
    let zz:=(b*P).map ι
    (F47 D u).eval zz=(H47 D u).eval zz*zz.derivative ∧
    (H47 D u).eval zz≠0 ∧
    (H47 D u).eval zz=(b.map ι)^4*(liftH D P Q).map ι := by
  have c:liftC D (b*P) u=0:=by rw [e,mul_comm Q,scale_lift47,g.1,mul_zero]
  have h:liftH D (b*P) u=b^4*liftH D P Q:=by rw [e];unfold liftH;ring
  have v:liftF D (b*P) u=liftH D (b*P) u*(b*P).derivative:=by
    rw [liftC,der,mul_zero,add_zero] at c
    apply mul_left_cancel₀ un
    rw [show u*(liftH D (b*P) u*(b*P).derivative)=(b*P).derivative*u*liftH D (b*P) u by ring]
    rw [eq_neg_of_add_eq_zero_left c,CharTwo.neg_eq]
  have bn:b.map ι≠0:=(Polynomial.map_ne_zero_iff ι.injective).mpr (right_ne_zero_of_mul (e ▸ un : Q*b≠0))
  have gn:(liftH D P Q).map ι≠0:=by
    intro z
    exact g.2 ((Polynomial.map_injective ι ι.injective) (by rwa [Polynomial.map_zero]))
  have t:=mul_ne_zero (pow_ne_zero 4 bn) gn
  dsimp only [F47,H47,large47]
  have se (p:BiPoly K) : (p.map (mapRingHom ι)).eval ((b*P).map ι)=(p.eval (b*P)).map ι :=
    eval_map_apply (f:=mapRingHom ι) (x:=b*P) (p:=p)
  rw [se,se,S47.fval _ un,S47.hval _ un,v,h,derivative_map,Polynomial.map_mul,Polynomial.map_mul,
    Polynomial.map_pow]
  exact ⟨rfl,t,rfl⟩


theorem move_scale_coeff47 (G:BiPoly K) (u:K[X]) (d:ℕ) (cap:G.natDegree≤ d) (j:ℕ) :
    (large47 G u d).coeff j=(G.coeff j).map ι*(u.map ι)^(d-j) := by
  unfold large47 S47.sc
  rw [coeff_map,coeff_C_mul,coeff_scaleRoots]
  by_cases b:G.natDegree< j
  · rw [coeff_eq_zero_of_natDegree_lt b,zero_mul,mul_zero]
    simp
  rw [mul_left_comm,←pow_add,show d-G.natDegree+(G.natDegree-j)=d-j by omega]
  simp only [coe_mapRingHom,Polynomial.map_mul,Polynomial.map_pow]

theorem scale_prim47 {G:BiPoly K} {u:K[X]} {d:ℕ} (cap:G.natDegree≤ d)
    (v:L) (un:(u.map ι).eval v≠0)
    (prim:residue (shiftBi v 0 (G.map (mapRingHom ι)))≠0) :
    residue (shiftBi v 0 (large47 G u d))≠0 := by
  rw [shifted_fibre,taylor_zero] at prim ⊢
  intro h
  apply prim
  ext j
  have e:=congrArg (fun p:L[X]=>p.coeff j) h
  rw [coeff_map,move_scale_coeff47 _ _ _ cap,coe_evalRingHom,eval_mul,eval_pow,coeff_zero] at e
  rw [coeff_map,coeff_map,coe_evalRingHom,coe_mapRingHom,coeff_zero]
  exact (mul_eq_zero.mp e).resolve_right (pow_ne_zero _ un)


theorem common47 (U:Finset K) (Q:K→ K[X]) (qn:∀y∈U,Q y≠0) :
    ∃ (u:K[X]) (b:K→ K[X]),u≠0 ∧ u.derivative=0 ∧ (∀y∈U,u=Q y*b y) ∧
      ∀x:L,(∀y∈U,((Q y).map ι).eval x≠0)→(u.map ι).eval x≠0 := by
  let c:=∏j∈U,Q j
  have cn:c≠0:=Finset.prod_ne_zero_iff.mpr qn
  choose! b hb using fun j (hj:j∈U)=>show Q j∣c^2 from
    dvd_pow (Finset.dvd_prod_of_mem Q hj) (by decide)
  refine ⟨c^2,b,pow_ne_zero _ cn,?_,hb,?_⟩
  · rw [sq,derivative_mul,mul_comm c,CharTwo.add_self_eq_zero]
  · intro x nz
    change zmap x ((∏j∈U,Q j)^2)≠0
    rw [map_pow,map_prod]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr nz)
end
section
variable {U:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix loss:ℕ}

namespace Graph47
noncomputable section
variable (a:Graph47 D U P S r t u g ix loss)

def q (t:K[X]) (S:K→ K[X]) (j:K):=S j*t
def hval (D:KerD45Data) (P S:K→ K[X]) (t:K[X]) (j:K) := liftH D (P j) (S j*t)
def dif (P S:K→ K[X]) (i j:K) := P i*S j+P j*S i
def cover (S:K→ K[X]) (t:K[X]) (ix:ℕ) (j:K):=(S j).natDegree+t.natDegree+ix
def width (S:K→ K[X]) (t:K[X]) (ix:ℕ) (i j:K):=
  1048575+(S i).natDegree+(S j).natDegree+t.natDegree+ix
def ord (v:L) (p:K[X]):=rootMultiplicity v (p.map ι)
def getFit (D:KerD45Data) (P S:K→ K[X]) (t:K[X]) (j:K) (i:I):=
  flag (i∈fitsProjective47 D (P j) (S j*t) t)

theorem mapped {p:K[X]} (pn:p≠0) : p.map ι≠0 := (Polynomial.map_ne_zero_iff ι.injective).mpr pn

theorem ord_add (v:L) {p q:K[X]} (n:p*q≠0) : ord v (p*q)=ord v p+ord v q := by
  have m:=mapped n
  unfold ord
  rw [Polynomial.map_mul] at m ⊢
  exact rootMultiplicity_mul m


theorem ord_pow (v:L) {p:K[X]} (pn:p≠0) (k:ℕ) : ord v (p^k)=k*ord v p := by
  induction k with
  | zero => simp [ord]
  | succ k ih =>
    rw [pow_succ,ord_add v (mul_ne_zero (pow_ne_zero _ pn) pn),ih,Nat.succ_mul]

theorem ord_zero {v:L} {p:K[X]} (h:zmap v p≠0) : ord v p=0 := rootMultiplicity_eq_zero h

theorem ord_dvd (v:L) {p q:K[X]} (qn:q≠0) (d:p∣q) : ord v p≤ ord v q := by
  obtain ⟨k,rfl⟩:=d
  rw [ord_add v qn]
  omega

include a
theorem qn {j:K} (hj:j∈U) : q t S j≠0 := mul_ne_zero (a.base j hj).1 a.tn
theorem hn {j:K} (hj:j∈U) : hval D P S t j≠0 := (a.graph j hj).2
theorem dn {i j:K} (hi:i∈U) (hj:j∈U) (ne:i≠j) : dif P S i j≠0 := (a.pair i hi j hj ne).1

theorem dd {i j:K} (hi:i∈U) (hj:j∈U) :
    (dif P S i j).natDegree≤ width S t ix i j := by
  unfold dif width
  have p:=a.deg i hi
  have s:=a.deg j hj
  apply (natDegree_add_le _ _).trans
  exact max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega))

theorem match_bound {i j:K} (hi:i∈U) (hj:j∈U) (ne:i≠j)
    {v:L} {c z w:L[X]} (cn:c.eval v≠0)
    (ez:z*(S i*t).map ι=c*(P i).map ι)
    (ew:w*(S j*t).map ι=c*(P j).map ι)
    (l:ℕ) (dv:X^l∣taylor v z-taylor v w) : l≤ ord v (dif P S i j) := by
  have hn:c≠0:=by intro e;simp [e] at cn
  have cn':¬IsRoot c v:=cn
  have pn:=mapped (a.dn hi hj ne)
  have nn:=mul_ne_zero hn pn
  have eq:c*(dif P S i j).map ι=(z-w)*((S i).map ι*(S j).map ι*t.map ι) := by
    rw [dif,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul]
    rw [Polynomial.map_mul] at ez ew
    rw [CharTwo.sub_eq_add]
    linear_combination -(S j).map ι*ez-(S i).map ι*ew
  have h:l≤ rootMultiplicity v (c*(dif P S i j).map ι) := by
    rw [le_rootMultiplicity_iff nn,eq]
    apply dvd_mul_of_dvd_left
    rw [←taylor_power_dvd]
    simpa only [map_sub] using dv
  rw [rootMultiplicity_mul nn,rootMultiplicity_eq_zero cn',zero_add] at h
  exact h

end
end Graph47
end
section
variable {U:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix loss:ℕ}

namespace Graph47
noncomputable section
variable (a:Graph47 D U P S r t u g ix loss)

include a

theorem pole (v:L) (tt:zmap v t≠0) (i:K) (hi:i∈U) (e:zmap v (S i*t)=0) :
    ord v (hval D P S t i)=0 := by
  have sm:zmap v (S i)=0:=(mul_eq_zero.mp ((map_mul _ _ _).symm.trans e)).resolve_right tt
  have sn:=(zcop _ _).mp (a.cop i hi) v
  have pn:=sn.resolve_right (not_not.mpr sm)
  have an:=((zcop _ _).mp (a.base i hi).2.2.2.1 v).resolve_left (not_not.mpr sm)
  apply ord_zero
  unfold hval liftH
  simp only [map_add,map_mul,map_pow] at e ⊢
  simp [sm,pn,an]

theorem outside (ct:ChartNative47 D) (v:L) (tt:zmap v t≠0) :
    ∃d:Slot47,d.d.cost≤9425^2*rootMultiplicity v (resultant47 D) ∧
      (∀i∈U,9425*ord v (hval D P S t i)≤ d.credit i ∧ d.cnt i i≤ ord v (hval D P S t i)) ∧
      (∀i∈U,∀j∈U,i≠j→ d.cnt i j≤ ord v (dif P S i j)) := by
  let V:=U.filter fun i=>zmap v (S i*t)≠0
  have sub:V⊆U:=Finset.filter_subset _ _
  obtain ⟨c,b,cn,der,eq,nz⟩:=common47 V (q t S) (fun _ hi=>a.qn (sub hi))
  have cv:(c.map ι).eval v≠0:=nz v (fun _ hi=>(Finset.mem_filter.mp hi).2)
  have w:=scalar_upper47 D c
  have hh : residue (shiftBi v 0 (F47 D c))≠0 ∨ residue (shiftBi v 0 (H47 D c))≠0 :=
    (ct.prim v).imp (scale_prim47 D.f0_natDegree_le v cv) (scale_prim47 D.f1_natDegree_eq.le v cv)
  have rn:resultant (F47 D c) (H47 D c) 5 4≠0:=by
    rw [scalar_scale47]
    exact mul_ne_zero (pow_ne_zero _ (mapped cn)) ct.rn
  have nt:¬IsRoot ((c.map ι)^20) v:=by rw [IsRoot,eval_pow];exact pow_ne_zero _ cv
  let m (i:K):=ord v (hval D P S t i)
  obtain ⟨d,fee,gain⟩:=outside_deck47 (V.sup m) (F47 D c) (H47 D c) v w.1 w.2 hh rn
  rw [scalar_scale47,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (mapped cn)) ct.rn),
    rootMultiplicity_eq_zero nt,zero_add] at fee
  let z (i:K):=(b i*P i).map ι
  let e:Slot47:=⟨d,(·∈V),fun i=>taylor v (z i)⟩
  refine ⟨e,fee,?_,?_⟩
  · intro i hi
    rw [Slot47.self]
    by_cases vi:i∈V
    · obtain ⟨g,n,h⟩:=scalar_sect47 cn der (eq i vi) (a.graph i hi)
      have ev: ((b i).map ι).eval v ≠ 0 := by
        intro ze
        rw [eq i vi,Polynomial.map_mul,eval_mul,ze,mul_zero] at cv
        exact cv rfl
      have nb:¬IsRoot (((b i).map ι)^4) v:=by rw [IsRoot,eval_pow];exact pow_ne_zero _ ev
      have mv:rootMultiplicity v ((H47 D c).eval (z i))=ord v (hval D P S t i):=by
        unfold z
        rw [h,rootMultiplicity_mul (h ▸ n),rootMultiplicity_eq_zero nb,zero_add]
        rfl
      have gh:=gain (z i) n g (mv.le.trans (Finset.le_sup (f:=m) vi))
      rw [mv] at gh
      simpa only [e,Slot47.credit,if_pos vi] using gh
    · have ze:zmap v (S i*t)=0:=by
        by_contra no
        exact vi (Finset.mem_filter.mpr ⟨hi,no⟩)
      simp [a.pole v tt i hi ze,e,vi]
  · intro i hi j hj ne
    apply e.bound
    intro k li lj dv
    have e0 (h:K) (hh:h∈V):z h*(S h*t).map ι=(c.map ι)*(P h).map ι:=by
      unfold z
      rw [eq h hh]
      simp only [q,Polynomial.map_mul]
      ring
    exact a.match_bound hi hj ne cv (e0 i li) (e0 j lj) k dv

end
end Graph47
end
section
variable {U:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix loss:ℕ}

namespace Graph47
noncomputable section
variable (a:Graph47 D U P S r t u g ix loss)

include a

theorem grid_hit (i:I) (j:K) (ht:t.eval (BinaryIRSProfile.domain i)≠0)
    (hj:j∈U) {c z:L[X]} (one:c.eval (x i)=1)
    (e:z*(S j*t).map ι=c*(P j).map ι) :
    hit D z i=getFit D P S t j i := by
  let d:=BinaryIRSProfile.domain i
  have sm:(S j*t).eval d≠0:=by
    rw [eval_mul]
    exact mul_ne_zero (grid_unit47 (a.base _ hj).2.2.1 i) ht
  have f:=(congrArg (fun q:L[X]=>q.eval (x i)) e)
  rw [eval_mul,eval_mul,one,one_mul] at f
  change z.eval (x i)*((S j*t).map ι).eval (ι d)=((P j).map ι).eval (ι d) at f
  rw [eval_map_apply,eval_map_apply] at f
  have iff1 : z.eval (x i)=y D i ↔ (P j).eval d = D.y i*(S j*t).eval d := by
    refine ⟨fun h=>ι.injective ?_,fun h=>?_⟩
    · rw [map_mul,←f,h]
    · apply mul_right_cancel₀ ((map_ne_zero_iff ι ι.injective).mpr sm)
      rw [f,h,map_mul]
  simp [hit,getFit,fitsProjective47,ht,iff1,d]


theorem at_grid (ct:ChartNative47 D) (i:I) (cap:D.k i≤3) (ht:t.eval (BinaryIRSProfile.domain i)≠0) :
    ∃ (d:Slot47) (c:ℕ),
    d.d.cost+3104700318*zero D i+1065256734*one D i ≤
      9425^2*rootMultiplicity (x i) (resultant47 D)+3997485086+3426426789*three D i+200000*c ∧
    (i∈regular D → [y D i]∈d.d.keys ∧ ∀j∈U,
      (70531:ℤ)^2 ≤ d.value j [y D i]*d.value j [y D i]+4106200000*(getFit D P S t j i:ℤ)) ∧
    (∀j∈U,9425*ord (x i) (hval D P S t j)+42256*getFit D P S t j i+10619*three D i+c ≤ d.credit j ∧
       d.cnt j j+2*getFit D P S t j i ≤ ord (x i) (hval D P S t j)+4*(zero D i+one D i+exceptional D i)) ∧
    (∀j∈U,∀k∈U,j≠k→ d.cnt j k≤ ord (x i) (dif P S j k)) := by
  have qn (j:K) (hj:j∈U) : (q t S j).eval (BinaryIRSProfile.domain i)≠0 := by
    rw [q,eval_mul]
    exact mul_ne_zero (grid_unit47 (a.base _ hj).2.2.1 i) ht
  obtain ⟨d,c,b,z,un,cost,mark,earn⟩:=projective_cell47 ct i cap U P (q t S) qn a.graph
  let w:Slot47:=⟨d,fun _=>True,fun j=>taylor (x i) (z j)⟩
  refine ⟨w,c,cost,?_,?_,?_⟩
  · intro reg
    obtain ⟨key,wt⟩:=mark reg
    refine ⟨key,?_⟩
    intro j hj
    have eq : w.scored j [y D i] ↔ (z j).eval (x i)=y D i := by
      change True ∧ keyMatches [y D i] (taylor (x i) (z j)) ↔ _
      simp [keyMatches,coeff_zero_eq_eval_zero,taylor_apply]
    have val : w.value j [y D i] =
      (if (z j).eval (x i)=y D i then 100000 else 0)-70531 := by
      unfold Slot47.value
      rw [eq,show w.d.wt [y D i]=70531 from wt]
      rfl
    rw [val,←a.grid_hit i j ht hj un (earn j hj).1]
    unfold hit flag
    split_ifs <;> decide
  · intro j hj
    obtain ⟨e,paid⟩:=earn j hj
    rw [Slot47.self,←a.grid_hit i j ht hj un e]
    simpa only [w,Slot47.credit,ite_true,ord,hval,q] using paid
  · intro j hj k hk ne
    apply w.bound
    intro n _ _ dv
    have bn : b.eval (x i)≠0:=by rw [un]; exact one_ne_zero
    exact a.match_bound hj hk ne bn (earn j hj).1 (earn k hk).1 n dv

end
end Graph47
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
end
