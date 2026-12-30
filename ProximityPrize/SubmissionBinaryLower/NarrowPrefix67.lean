import ProximityPrize.SubmissionBinaryLower.GradedShearResultant6407
import ProximityPrize.SubmissionBinaryLower.Narrow61Base
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial ucw uoI
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F]
section
variable {S:Source F} {h l p:F[X]}
private def uAe7 (h u v:F[X])(m k:ℕ)(i:Fin (m+1) × Bool × Fin (k+1)):F[X] :=
 h^i.1.val*pick u v i.2.1*Polynomial.X^i.2.2.val
private lemma uCHv {ι:Type} [Fintype ι](P:ι->F[X])(g:∀i,P i≠0)(c:Function.Injective (fun i=>(P i).natDegree))(w:ι->F)(d:w≠0):(∑ i,C (w i)*P i)≠0:=by
 classical
 intro a;obtain ⟨k,n⟩:∃k,w k≠0:=by by_contra! h;exact d (funext h)
 have b:(Finset.univ.filter (fun i=>w i≠0)).Nonempty:=⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,n⟩⟩
 obtain ⟨i,hi,top⟩:=Finset.exists_max_image _ (fun i=>(P i).natDegree) b
 have wi:=(Finset.mem_filter.mp hi).2;have e:=congrArg (fun f:F[X]=>f.coeff (P i).natDegree) a
 rw[finsetSum_coeff,coeff_zero,Finset.sum_eq_single i] at e
 .rw[coeff_C_mul] at e
  exact (mul_ne_zero wi (leadingCoeff_ne_zero.mpr (g i))) e
 .intro j _ hji
  rw[coeff_C_mul]
  by_cases wj:w j=0
  .rw[wj,zero_mul]
  have lt:=lt_of_le_of_ne (top j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,wj⟩)) (fun a=>hji (c a))
  rw[coeff_eq_zero_of_natDegree_lt lt,mul_zero]
 .simp
lemma Frame.uCHt (f:Frame S 256 8192 h l p)(n:h.natDegree=8192)(m c k r M:ℕ)(v:max S.e.natDegree p.natDegree<=c)(dk:k<=1218)(ad:S.U.natDegree=256*S.e.natDegree+2048 \/ S.U.natDegree=256*S.e.natDegree+4096)(ac:0<r)(ae:r<=256)(high:m*8192+S.U.natDegree+k<(M+1)*r)(ab:(m*c+k+1)*r<(m+1)*(2*(k+1))):Cut S M:=by
 have o:h≠0:=by intro z;rw[z,natDegree_zero] at n;omega
 have e0:Packed S 1 0 c (1:F[X]):=by
  refine ⟨here S.e,(here_deg S.e).trans ((le_max_left _ _).trans v),?_⟩;intro R _ _ σ x y nil hJ hU he;rw[map_one,see_here,pow_one,pow_zero,mul_one,one_mul]
 have e1:Packed S 1 0 c h:=by
  refine ⟨here S.e*C h-here p,?_,?_⟩
  .apply (natDegree_sub_le _ _).trans
   apply le_trans _ v;apply max_le_max _ (here_deg p);exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (here_deg S.e) (natDegree_C h).le)
  intro R _ _ σ x y nil hJ hU he;rw[f.ej,eval₂_add,eval₂_mul] at hJ;simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,see_here,see_eval];change S.e.eval₂ σ x*(h.eval₂ σ (x+y))=_;rw[f.high R σ x y];linear_combination hJ
 obtain ⟨_,_,pu,pv⟩:=f.pack (le_refl _);have dv:(S.e^S.ℓ).natDegree<=S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega
 let R:=uAe7 h S.U (S.e^S.ℓ) m k
 have pk (z):Packed S m S.ℓ (m*c+k) (R z):=by
  have a:Packed S m 0 (m*c) (h^z.1.val):=by
   have q:=(e0.pow (m-z.1.val)).mul (e1.pow z.1.val)
   rw[one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
    <-add_mul,Nat.sub_add_cancel (show z.1.val<=m by omega)] at q
   exact q
  have b:Packed S 0 S.ℓ 0 (pick S.U (S.e^S.ℓ) z.2.1):=by unfold pick;split;exact pu;exact pv
  simpa [R,uAe7] using ((a.mul b).shift z.2.2.val).raise
   (show m*c+0+z.2.2.val<=m*c+k by omega)
 have top (z):(R z).natDegree<=m*8192+S.U.natDegree+k:=by
  apply natDegree_mul_le.trans;apply Nat.add_le_add
  .apply natDegree_mul_le.trans
   refine Nat.add_le_add ?_ (by unfold pick;split;exact le_rfl;exact dv)
   rw[natDegree_pow,n];exact Nat.mul_le_mul_right 8192 (by omega)
  rw[natDegree_X_pow];omega
 have nc:(m*c+k+1)*r<Fintype.card (Fin (m+1) × Bool × Fin (k+1)):=by
  simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using ab
 have s (b:Bool):pick S.U (S.e^S.ℓ) b≠0:=by
  unfold pick;split;exact f.un;exact pow_ne_zero _ f.en
 have nn (i):R i≠0:=mul_ne_zero (mul_ne_zero (pow_ne_zero _ o) (s _)) (pow_ne_zero _ X_ne_zero)
 have deg (i:Fin (m+1)) (b:Bool) (t:Fin (k+1)):
   (R (i,b,t)).natDegree=i.val*8192+(if b then S.U.natDegree else 256*S.e.natDegree)+t.val:=by
  unfold R uAe7;simp only
  rw[natDegree_mul (mul_ne_zero (pow_ne_zero _ o) (s _)) (pow_ne_zero _ X_ne_zero),
    natDegree_mul (pow_ne_zero _ o) (s _),natDegree_pow,n,natDegree_X_pow]
  unfold pick;split;rfl;rw[natDegree_pow,f.len]
 have aa:Function.Injective (fun z=>(R z).natDegree):=by
  rintro ⟨i,b,t⟩ ⟨j,d,u⟩ eq;dsimp only at eq;rw[deg,deg] at eq
  cases b <;> cases d <;> simp only[Bool.false_eq_true,ite_false,ite_true,Prod.mk.injEq] at eq ⊢ <;> first | omega | exact ⟨Fin.ext (by omega),True.intro,Fin.ext (by omega)⟩
 obtain ⟨g,gn,dg,w⟩:=interpolateWith S R m S.ℓ (m*c+k) r _ pk top
   (uCHv R nn aa) (by rwa [f.len]) nc
 exact ⟨r,ac,g,gn,dg.trans_lt high,w⟩
end
namespace uADQ
section StratumAndPrice61
variable [CharP F 2]
lemma uAeQ (i:ℕ)(p q:F[X]) :
    residue 256 i (p * q ^ 256) = residue 256 i p * q ^ 256:=by
  ext n;rw [coeff_residue,coeff_mul,coeff_mul];split_ifs with h
  . apply Finset.sum_congr rfl
    rintro ⟨u,v⟩ mem;have a : u + v = n:=Finset.mem_antidiagonal.mp mem;dsimp only
    by_cases z : (q ^ 256).coeff v = 0
    . rw [z,mul_zero,mul_zero]
    obtain ⟨k,hk,_⟩:=uiL q 8 v (by simpa using z)
    norm_num at hk;rw [coeff_residue,ite_eq_left (show u % 256 = i by omega)]
  . symm
    apply Finset.sum_eq_zero;rintro ⟨u,v⟩ mem;have a : u + v = n:=Finset.mem_antidiagonal.mp mem;dsimp only
    by_cases z : (q ^ 256).coeff v = 0
    . rw [z,mul_zero]
    obtain ⟨k,hk,_⟩:=uiL q 8 v (by simpa using z)
    norm_num at hk;rw [coeff_residue,ite_eq_right (show u % 256 ≠ i by omega),zero_mul]
private lemma uq5 [PerfectRing F 2](i:ℕ)(p:F[X]) :
    ∃ q:F[X],residue 256 i p = Polynomial.X ^ i * q ^ 256:=by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a,ea⟩:=hp;obtain ⟨b,eb⟩:=hq;exact ⟨a + b,by rw [residue_add,ea,eb,show (256:ℕ) = 2 ^ 8 by decide,add_pow_char_pow _ _ 2,mul_add]⟩
  | monomial n c =>
    by_cases e : n % 256 = i
    . have h : residue 256 i (monomial n c) = monomial n c:=by
        ext j
        by_cases k : n = j
        . subst j;simp [coeff_residue,e]
        . simp [coeff_residue,coeff_monomial,k]
      let z:=((frobeniusEquiv F 2).symm^[8]) c;have d : z ^ 256 = c:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 c 8;refine ⟨C z * Polynomial.X ^ (n / 256),?_⟩
      rw [h,<- C_mul_X_pow_eq_monomial,mul_pow,<- map_pow,d,<- pow_mul,mul_left_comm,<- pow_add,
        show i + n / 256 * 256 = n by omega]
    . refine ⟨0,?_⟩
      rw [zero_pow (by decide : (256:ℕ) ≠ 0),mul_zero]
      ext j
      by_cases k : n = j
      . subst j;simp [coeff_residue,e]
      . simp [coeff_residue,coeff_monomial,k]
lemma uxG [PerfectRing F 2](i:ℕ)(p:F[X]) :
    ∃ q:F[X],residue 256 i p = Polynomial.X ^ i * q ^ 256 /\ 256 * q.natDegree <= p.natDegree:=by
  obtain ⟨q,e⟩:=uq5 i p;refine ⟨q,e,?_⟩
  by_cases a : q = 0
  . simp [a]
  have bound : (residue 256 i p).natDegree <= p.natDegree:=by
    apply natDegree_le_iff_coeff_eq_zero.mpr;intro j hj;simp [coeff_residue,coeff_eq_zero_of_natDegree_lt hj]
  rw [e,natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ a),
    natDegree_X_pow,natDegree_pow] at bound
  omega
private lemma uAXY {g b f W p h d a c w:F[X]} {i:ℕ}(aa : b.natDegree <= 800)(ab : f.natDegree <= 1060)(dW:W.natDegree <= 7075)(j : h.natDegree = 32)(e : g * (h ^ 2) ^ 256 + b * h ^ 256 + f = W * p ^ 256)(x : residue 256 i g = Polynomial.X ^ i * d ^ 256)(v : residue 256 i b = Polynomial.X ^ i * a ^ 256)(y : residue 256 i f = Polynomial.X ^ i * c ^ 256)(ew : residue 256 i W = Polynomial.X ^ i * w ^ 256)(ac : 256 * a.natDegree <= b.natDegree)(ad : 256 * c.natDegree <= f.natDegree)(dw : 256 * w.natDegree <= W.natDegree) :
    d * h ^ 2 + a * h + c = w * p /\
    w ^ 256 * g = W * d ^ 256 /\
    w ^ 256 * b = W * a ^ 256 /\
    w ^ 256 * f = W * c ^ 256:=by
  have m:=congrArg (residue 256 i) e
  rw [residue_add,residue_add,uAeQ,uAeQ,uAeQ,
    x,v,y,ew,mul_assoc,mul_assoc,mul_assoc,<- mul_add,<- mul_add] at m
  have s:=mul_left_cancel₀ (pow_ne_zero i (X_ne_zero (R:=F))) m
  have r : d * h ^ 2 + a * h + c = w * p:=by
    have pe : (d * h ^ 2 + a * h + c) ^ (2 ^ 8) = (w * p) ^ (2 ^ 8):=by
      rw [add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2,mul_pow,mul_pow,mul_pow];exact s
    have z : (d * h ^ 2 + a * h + c - w * p) ^ (2 ^ 8) = 0:=by
      rw [sub_pow_char_pow _ _ 8,pe,sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero z)
  have id : (w ^ 256 * g - W * d ^ 256) * (h ^ 2) ^ 256 +
      (w ^ 256 * b - W * a ^ 256) * h ^ 256 +
      (w ^ 256 * f - W * c ^ 256) = 0:=by
    linear_combination w ^ 256 * e - W * s
  have l : h ≠ 0:=by intro zz;rw [zz,natDegree_zero] at j;omega
  have q : ((w ^ 256 * b - W * a ^ 256) * h ^ 256).natDegree <= 16067:=by
    apply natDegree_mul_le.trans;rw [natDegree_pow,j]
    have d1 : (w ^ 256 * b - W * a ^ 256).natDegree <= 7875:=by
      apply (natDegree_sub_le _ _).trans;apply max_le
      . apply natDegree_mul_le.trans;rw [natDegree_pow];omega
      . apply natDegree_mul_le.trans;rw [natDegree_pow];omega
    omega
  have t : (w ^ 256 * f - W * c ^ 256).natDegree <= 8135:=by
    apply (natDegree_sub_le _ _).trans;apply max_le
    . apply natDegree_mul_le.trans;rw [natDegree_pow];omega
    . apply natDegree_mul_le.trans;rw [natDegree_pow];omega
  have o : w ^ 256 * g = W * d ^ 256:=by
    by_contra hne
    have top : 16384 <= ((w ^ 256 * g - W * d ^ 256) * (h ^ 2) ^ 256).natDegree:=by
      rw [natDegree_mul (sub_ne_zero.mpr hne) (pow_ne_zero _ (pow_ne_zero _ l)),
        natDegree_pow,natDegree_pow,j]
      omega
    have k : (w ^ 256 * g - W * d ^ 256) * (h ^ 2) ^ 256 =
        -((w ^ 256 * b - W * a ^ 256) * h ^ 256 + (w ^ 256 * f - W * c ^ 256)):=by
      linear_combination id
    rw [k,natDegree_neg] at top;have ub:=(natDegree_add_le _ _).trans (max_le q (t.trans (by decide)))
    omega
  rw [o,sub_self,zero_mul,zero_add] at id
  have n : w ^ 256 * b = W * a ^ 256:=by
    by_contra hne
    have top : 8192 <= ((w ^ 256 * b - W * a ^ 256) * h ^ 256).natDegree:=by
      rw [natDegree_mul (sub_ne_zero.mpr hne) (pow_ne_zero _ l),natDegree_pow,j];omega
    have k : (w ^ 256 * b - W * a ^ 256) * h ^ 256 = -(w ^ 256 * f - W * c ^ 256):=by
      linear_combination id
    rw [k,natDegree_neg] at top;omega
  rw [n,sub_self,zero_mul,zero_add] at id;exact ⟨r,o,n,sub_eq_zero.mp id⟩
lemma uDAU [PerfectRing F 2](η:BF64 →+* F)
    {b c a f d m W p e U:F[X]}(az : b.natDegree <= 670)(ay : c.natDegree <= 670)(ax : a.natDegree <= 670)(aC : f.natDegree <= 670)(aB : d.natDegree <= 670)(aA : m.natDegree <= 670)(lo : 9984 <= U.natDegree)(v:W ≠ 0)(en : e ≠ 0)(o : b * (linear η high6) ^ 2 + c * linear η high6 + a = W * e ^ 256)(t : f * (linear η high6) ^ 2 + d * linear η high6 + m = W * U)(eu:U = linear η low6 * e ^ 256 + p ^ 256)(ak : f * p ^ 2 + d * e * p + m * e ^ 2 = 0) : False:=by
  have un:U ≠ 0:=by intro zu;rw [zu,natDegree_zero] at lo;omega
  have aF : (linear η high6).natDegree <= 8192:=ujC η high6 13 (by decide)
  have dW:W.natDegree <= 7070:=by
    have dl : (f * (linear η high6) ^ 2 + d * linear η high6 + m).natDegree <= 17054:=by
      apply (natDegree_add_le _ _).trans;refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) (by omega)
      . exact natDegree_mul_le.trans (by rw [natDegree_pow];omega)
      . exact natDegree_mul_le.trans (by omega)
    rw [t,natDegree_mul v un] at dl;omega
  let y:=linear η base61;let h:=linear η top61;let l:=linear η low6;have dy : y.natDegree <= 128:=ujC η base61 7 (by decide)
  have s : h.natDegree = 32:=udv η top61 5 (by decide) (by decide +kernel)
  have dl : l.natDegree <= 128:=ujC η low6 7 (by decide)
  have ab : (2:F[X]) = 0:=CharTwo.two_eq_zero
  have ai : (linear η high6) ^ 2 = y ^ 2 + (h ^ 2) ^ 256:=by
    rw [uAmN η,add_pow_char];ring
  let r:=a + c * y + b * y ^ 2;let k:=f + l * b;let j:=d + l * c;let g:=m + l * a + j * y + k * y ^ 2
  have aD : r.natDegree <= 926:=by
    apply (natDegree_add_le _ _).trans;refine max_le ((natDegree_add_le _ _).trans (max_le (by omega) ?_)) ?_
    . exact natDegree_mul_le.trans (by omega)
    . exact natDegree_mul_le.trans (by rw [natDegree_pow];omega)
  have av : k.natDegree <= 798 :=
    (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))
  have au : j.natDegree <= 798 :=
    (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))
  have aE : g.natDegree <= 1054:=by
    apply (natDegree_add_le _ _).trans;refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
    . exact (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))
    . exact natDegree_mul_le.trans (by omega)
    . exact natDegree_mul_le.trans (by rw [natDegree_pow];omega)
  have aj : b * (h ^ 2) ^ 256 + c * h ^ 256 + r = W * e ^ 256:=by
    rw [ai,uAmN η] at o;unfold r;change b * (y ^ 2 + (h ^ 2) ^ 256) + c * (y + h ^ 256) + a = W * e ^ 256 at o
    linear_combination o
  have aa : k * (h ^ 2) ^ 256 + j * h ^ 256 + g = W * p ^ 256:=by
    rw [ai,uAmN η,eu] at t;change f * (y ^ 2 + (h ^ 2) ^ 256) + d * (y + h ^ 256) + m = W * (l * e ^ 256 + p ^ 256) at t;unfold k j g;linear_combination t + l * aj + (l * W * e ^ 256) * ab
  by_cases hA : b = 0 /\ c = 0
  .
    obtain ⟨hA2,hA1⟩:=hA;rw [hA2,hA1,zero_mul,zero_mul,zero_add,zero_add] at o
    have am : a ≠ 0:=by
      intro z;rw [z] at o
      exact mul_ne_zero v (pow_ne_zero 256 en) o.symm
    let i:=a.natDegree % 256;obtain ⟨c0,ec0,dc0⟩:=uxG i a;obtain ⟨b2,eb2,db2⟩:=uxG i f;obtain ⟨b1,eb1,db1⟩:=uxG i d;obtain ⟨d0,ed0,dd0⟩:=uxG i g;obtain ⟨w,ew,dw⟩:=uxG i W
    have an : c0 ≠ 0:=by
      intro z;have top : a.coeff a.natDegree ≠ 0:=leadingCoeff_ne_zero.mpr am
      have q : (residue 256 i a).coeff a.natDegree = a.coeff a.natDegree:=by
        rw [coeff_residue,ite_eq_left rfl]
      rw [ec0,z,zero_pow (by decide : (256:ℕ) ≠ 0),mul_zero,coeff_zero] at q
      exact top q.symm
    have al : (0:F[X]) * (h ^ 2) ^ 256 + 0 * h ^ 256 + a = W * e ^ 256:=by simpa using o
    have af : residue 256 i 0 = Polynomial.X ^ i * (0:F[X]) ^ 256:=by
      ext n;simp [coeff_residue]
    obtain ⟨x1,_,_,x4⟩:=uAXY (by simp) (by omega) (by omega) s al
      af af ec0 ew (by simp) dc0 dw
    have ah : k = f:=by simp [k,hA2]
    have ag : j = d:=by simp [j,hA1]
    rw [ah,ag] at aa
    obtain ⟨y1,y2,y3,y4⟩:=uAXY (by omega) (by omega) (by omega) s aa
      eb2 eb1 ed0 ew db1 dd0 dw
    have ad : c0 = w * e:=by simpa using x1
    have ae : g = m + l * a + d * y + f * y ^ 2:=by simp [g,ag,ah]
    have aw : g.natDegree <= 926:=by
      rw [ae];apply (natDegree_add_le _ _).trans;refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
      . exact (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))
      . exact natDegree_mul_le.trans (by omega)
      . exact natDegree_mul_le.trans (by rw [natDegree_pow];omega)
    have x :
        b2 ^ 256 * (b2 * h ^ 2 + b1 * h + d0 + y * c0) ^ 2 +
        b1 ^ 256 * c0 * (b2 * h ^ 2 + b1 * h + d0 + y * c0) +
        (d0 ^ 256 + l * c0 ^ 256) * c0 ^ 2 = 0:=by
      have ac : (b2 * h ^ 2 + b1 * h + d0 + y * c0) ^ 2 = w ^ 2 * (p ^ 2 + y ^ 2 * e ^ 2):=by
        rw [y1,ad,add_pow_char];ring
      have aq : c0 * (b2 * h ^ 2 + b1 * h + d0 + y * c0) = w ^ 2 * (e * p + y * e ^ 2):=by
        rw [y1,ad];ring
      have ap : c0 ^ 2 = w ^ 2 * e ^ 2:=by rw [ad];ring
      rw [ac,mul_assoc (b1 ^ 256),aq,ap];apply mul_left_cancel₀ v
      linear_combination w ^ 2 * w ^ 256 * ak
        - w ^ 2 * (p ^ 2 + y ^ 2 * e ^ 2) * y2
        - w ^ 2 * (e * p + y * e ^ 2) * y3
        - w ^ 2 * e ^ 2 * y4
        - w ^ 2 * l * e ^ 2 * x4
        + w ^ 2 * e ^ 2 * w ^ 256 * ae
        + (w ^ 2 * w ^ 256 * (f * y ^ 2 * e ^ 2 + d * y * e ^ 2 + l * a * e ^ 2)) * ab
    exact uBSv η (by omega) (by omega) (by omega) (by omega) an x
  .
    let T:=if b = 0 then c else b;have ao:T ≠ 0:=by unfold T;split <;> tauto
    let i:=T.natDegree % 256;obtain ⟨a2,ea2,da2⟩:=uxG i b;obtain ⟨a1,ea1,da1⟩:=uxG i c;obtain ⟨c0,ec0,dc0⟩:=uxG i r;obtain ⟨b2,eb2,db2⟩:=uxG i k;obtain ⟨b1,eb1,db1⟩:=uxG i j;obtain ⟨d0,ed0,dd0⟩:=uxG i g;obtain ⟨w,ew,dw⟩:=uxG i W
    have ar : a2 ≠ 0 \/ a1 ≠ 0:=by
      by_contra! z
      have top:T.coeff T.natDegree ≠ 0:=leadingCoeff_ne_zero.mpr ao
      have q : (residue 256 i T).coeff T.natDegree = T.coeff T.natDegree:=by
        rw [coeff_residue,ite_eq_left rfl]
      have tr : residue 256 i T = 0:=by
        unfold T;split
        . rw [ea1,z.2,zero_pow (by decide : (256:ℕ) ≠ 0),mul_zero]
        . rw [ea2,z.1,zero_pow (by decide : (256:ℕ) ≠ 0),mul_zero]
      rw [tr,coeff_zero] at q;exact top q.symm
    obtain ⟨x1,x2,x3,x4⟩:=uAXY (by omega) (by omega) (by omega) s aj
      ea2 ea1 ec0 ew da1 dc0 dw
    obtain ⟨y1,y2,y3,y4⟩:=uAXY (by omega) (by omega) (by omega) s aa
      eb2 eb1 ed0 ew db1 dd0 dw
    have x :
        (b2 ^ 256 + l * a2 ^ 256) * ((b2 * h ^ 2 + b1 * h + d0) + y * (a2 * h ^ 2 + a1 * h + c0)) ^ 2 +
        (b1 ^ 256 + l * a1 ^ 256) * (a2 * h ^ 2 + a1 * h + c0) *
          ((b2 * h ^ 2 + b1 * h + d0) + y * (a2 * h ^ 2 + a1 * h + c0)) +
        (d0 ^ 256 + l * c0 ^ 256) * (a2 * h ^ 2 + a1 * h + c0) ^ 2 = 0:=by
      rw [x1,y1];apply mul_left_cancel₀ v
      have ac : (w * p + y * (w * e)) ^ 2 = w ^ 2 * p ^ 2 + y ^ 2 * w ^ 2 * e ^ 2:=by
        rw [add_pow_char];ring
      rw [ac]
      linear_combination w ^ 2 * w ^ 256 * ak
        - w ^ 2 * (p ^ 2 + y ^ 2 * e ^ 2) * (y2 + l * x2)
        - w ^ 2 * (e * p + y * e ^ 2) * (y3 + l * x3)
        - w ^ 2 * e ^ 2 * (y4 + l * x4)
        + (w ^ 2 * w ^ 256 * (f * y ^ 2 * e ^ 2 + d * y * e ^ 2 +
            l * b * p ^ 2 + 2 * l * b * y ^ 2 * e ^ 2 +
            l * c * e * p + 2 * l * c * y * e ^ 2 + l * a * e ^ 2)) * ab
    exact uCIN η (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      ar x
variable {S:Source F} {p:F[X]}(η:BF64 →+* F)
local notation "Hi" => linear η high6
local notation "Lo" => linear η low6
attribute [local irreducible] linear
private lemma mix61 (f:Frame S 256 8192 Hi Lo p)(m:S.e.natDegree <= 67)(o : p.natDegree <= 67)(q : 9984 <= S.U.natDegree)(no : ¬ Cut S ((16384 + S.U.natDegree + 10 * (S.U.natDegree / 256)) / 5))
    {a b c W:F[X]}(l : a.natDegree <= 670)(k : b.natDegree <= 670)(j : c.natDegree <= 670)(g : a * Hi ^ 2 + b * Hi + c = W * S.U) :
    a * p ^ 2 + b * S.e * p + c * S.e ^ 2 = 0:=by
  by_contra n
  apply no;refine ⟨1,by decide,a * p ^ 2 + b * S.e * p + c * S.e ^ 2,n,?_,?_⟩
  . apply (natDegree_add_le _ _).trans_lt
    refine max_lt ((natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)) ?_
    . exact natDegree_mul_le.trans_lt (by rw [natDegree_pow];omega)
    . exact natDegree_mul_le.trans_lt (Nat.add_le_add natDegree_mul_le le_rfl |>.trans_lt (by omega))
    . exact natDegree_mul_le.trans_lt (by rw [natDegree_pow];omega)
  . intro R _ _ σ x y nil hJ hU he
    rw [pow_one] at nil;have d : (2:F[X]) = 0:=CharTwo.two_eq_zero
    have z : a * p ^ 2 + b * S.e * p + c * S.e ^ 2 =
        S.J * (a * S.J + b * S.e) + W * S.e ^ 2 * S.U:=by
      rw [f.ej];linear_combination S.e ^ 2 * g - (a * Hi * S.e * p + a * Hi ^ 2 * S.e ^ 2 + b * Hi * S.e ^ 2) * d
    rw [nil,add_zero,z,map_add,map_mul,map_mul];have i : (eval₂RingHom σ x) S.J = 0:=hJ;have h : (eval₂RingHom σ x) S.U = 0:=hU;rw [i,h,zero_mul,mul_zero,add_zero]
private lemma uCY8 [PerfectRing F 2](f:Frame S 256 8192 Hi Lo p)(lo : 9984 <= S.U.natDegree)(de:S.e.natDegree <= 67)(dp : p.natDegree <= 67)(no : ¬ Cut S ((16384 + S.U.natDegree + 10 * (S.U.natDegree / 256)) / 5))
    {h g d c b a:F[X]}(t : h.natDegree <= 670)(s : g.natDegree <= 670)(r : d.natDegree <= 670)(m : c.natDegree <= 670)(l : b.natDegree <= 670)(k : a.natDegree <= 670)(y : (h * Hi ^ 2 + g * Hi + d) * S.U = (c * Hi ^ 2 + b * Hi + a) * S.e ^ S.ℓ) :
    h = 0 /\ g = 0 /\ d = 0 /\ c = 0 /\ b = 0 /\ a = 0:=by
  have ex:S.e ^ S.ℓ ∣ h * Hi ^ 2 + g * Hi + d :=
    f.redU.symm.dvd_of_dvd_mul_right ⟨c * Hi ^ 2 + b * Hi + a,by rw [y,mul_comm]⟩
  obtain ⟨W,hw⟩:=ex;rw [mul_comm (S.e ^ S.ℓ)] at hw
  have j : c * Hi ^ 2 + b * Hi + a = W * S.U:=by
    apply mul_right_cancel₀ (pow_ne_zero S.ℓ f.en);rw [<- y,hw];ring
  have i : (Hi).natDegree = 8192:=udv η high6 13 unA.1 unA.2;have q:Hi ≠ 0:=by intro z;rw [z,natDegree_zero] at i;omega
  by_cases wn:W = 0
  . have x (a2 a1 a0:F[X]) (d2 : a2.natDegree <= 670) (d1 : a1.natDegree <= 670) (d0 : a0.natDegree <= 670)
        (he : a2 * Hi ^ 2 + a1 * Hi + a0 = 0) : a2 = 0 /\ a1 = 0 /\ a0 = 0:=by
      have w : a2 = 0:=by
        by_contra nz
        have top : 16384 <= (a2 * Hi ^ 2).natDegree:=by
          rw [natDegree_mul nz (pow_ne_zero 2 q),natDegree_pow,i];omega
        have aa : (a1 * Hi + a0).natDegree <= 8862 :=
          (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (by omega))
        have n : (a1 * Hi + a0).natDegree < (a2 * Hi ^ 2).natDegree:=by omega
        have o:=natDegree_add_eq_left_of_natDegree_lt n;rw [show a2 * Hi ^ 2 + (a1 * Hi + a0) = 0 by linear_combination he,natDegree_zero] at o
        omega
      rw [w,zero_mul,zero_add] at he
      have v : a1 = 0:=by
        by_contra nz
        have n : a0.natDegree < (a1 * Hi).natDegree:=by rw [natDegree_mul nz q,i];omega
        have o:=natDegree_add_eq_left_of_natDegree_lt n;rw [he,natDegree_zero,natDegree_mul nz q,i] at o;omega
      rw [v,zero_mul,zero_add] at he;exact ⟨w,v,he⟩
    rw [wn,zero_mul] at hw j;obtain ⟨a2,a1,a0⟩:=x h g d t s r hw;obtain ⟨b2,b1,b0⟩:=x c b a m l k j;exact ⟨a2,a1,a0,b2,b1,b0⟩
  rw [f.len] at hw
  exact False.elim (uDAU η t s r m l k lo wn f.en hw j
    (by rw [f.eu,f.len]) (mix61 η f de dp lo no m l k j))
lemma uBCB [PerfectRing F 2](f:Frame S 256 8192 Hi Lo p)(v : 9984 <= S.U.natDegree)(hi:S.U.natDegree <= 17152) :
    Cut S ((16384 + S.U.natDegree + 10 * (S.U.natDegree / 256)) / 5):=by
  let c:=S.U.natDegree / 256;have t:=f.top;have cm : c <= 67:=by unfold c;omega
  have l : max S.e.natDegree p.natDegree <= c:=by unfold c;omega
  have m:S.e.natDegree <= 67:=by omega
  have n : p.natDegree <= 67:=by omega
  have d : (Hi).natDegree = 8192:=udv η high6 13 unA.1 unA.2;have ax:=f.u4e d (by decide) c l
  by_contra no
  obtain ⟨_,_,pu,pv⟩:=f.pack le_rfl
  let B (z:Fin 3 × Bool × Fin (10*c+1)) : F[X] :=
    Hi ^ z.1.val * pick S.U (S.e ^ S.ℓ) z.2.1 * Polynomial.X ^ z.2.2.val
  have y (z) : Packed S 2 S.ℓ (2 * c + 10*c) (B z):=by
    have p1:Packed S 2 0 (2 * c) (Hi ^ z.1.val):=by
      have q:=(ax.1.pow (2 - z.1.val)).mul (ax.2.pow z.1.val);have s : z.1.val <= 2:=by omega
      rw [one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
        <- add_mul,Nat.sub_add_cancel s] at q
      exact q
    have b:Packed S 0 S.ℓ 0 (pick S.U (S.e ^ S.ℓ) z.2.1):=by unfold pick;split;exact pu;exact pv
    simpa [B] using ((p1.mul b).shift z.2.2.val).raise (by omega)
  have top (z) : (B z).natDegree <= 16384 + S.U.natDegree + 10*c:=by
    apply natDegree_mul_le.trans;apply Nat.add_le_add
    . apply natDegree_mul_le.trans
      refine Nat.add_le_add ?_ ?_
      . rw [natDegree_pow,d];have:=z.1.isLt;omega
      . unfold pick;split
        . exact le_rfl
        . rw [natDegree_pow,f.len];omega
    . rw [natDegree_X_pow];have:=z.2.2.isLt;omega
  have k (w:Fin 3 × Bool × Fin (10*c+1) -> F) (hn : w ≠ 0) : (∑ z,C (w z) * B z) ≠ 0:=by
    let r (i:Fin 3) (j:Bool) : F[X]:=row (fun t=>w (i,j,t))
    have o : (∑ z,C (w z) * B z) =
        (r 2 true * Hi ^ 2 + r 1 true * Hi + r 0 true) * S.U +
        (r 2 false * Hi ^ 2 + r 1 false * Hi + r 0 false) * S.e ^ S.ℓ:=by
      rw [Fintype.sum_prod_type];simp only[Fin.sum_univ_three,Fintype.sum_prod_type,Fintype.sum_bool]
      have x (i:Fin 3) (j:Bool) :
          (∑ t:Fin (10*c+1),C (w (i,j,t)) * B (i,j,t)) =
            r i j * Hi ^ i.val * pick S.U (S.e ^ S.ℓ) j:=by
        unfold r row;rw [Finset.sum_mul,Finset.sum_mul];apply Finset.sum_congr rfl;intro t _;unfold B;ring
      simp only[x,pick,ite_true,Bool.false_eq_true,ite_false,
        Fin.val_zero,Fin.val_one,Fin.val_two]
      ring
    intro z;rw [o] at z;have a (i:Fin 3) (j:Bool) : (r i j).natDegree <= 670:=(row_deg _).trans (by omega)
    have h : (2:F[X]) = 0:=CharTwo.two_eq_zero
    obtain ⟨a2,a1,a0,b2,b1,b0⟩:=uCY8 η f v m n no
      (a 2 true) (a 1 true) (a 0 true) (a 2 false) (a 1 false) (a 0 false)
      (by linear_combination z - ((r 2 false * Hi ^ 2 + r 1 false * Hi + r 0 false) * S.e ^ S.ℓ) * h)
    have zr : ∀ (i:Fin 3) (j:Bool),r i j = 0:=by
      intro i j
      fin_cases i <;> cases j
      . exact b0
      . exact a0
      . exact b1
      . exact a1
      . exact b2
      . exact a2
    apply hn;funext ⟨i,j,t⟩;exact row_zero _ (zr i j) t
  have g : (2 * c + 10*c + 1) * 5 < Fintype.card (Fin 3 × Bool × Fin (10*c+1)):=by
    simp only[Fintype.card_prod,Fintype.card_fin,Fintype.card_bool];omega
  obtain ⟨q,hq,dq,cut⟩:=interpolateWith S B 2 S.ℓ (2 * c + 10*c) 5 _ y top k
    (by rw [f.len];decide) g
  exact no ⟨5,by decide,q,hq,by unfold c at *;omega,cut⟩
end StratumAndPrice61
end uADQ
end
end ProximityPrize.SubmissionBinaryLower.ucG
end
