import ProximityPrize.SubmissionLower.RevisedStone
import ProximityPrize.SubmissionLower.CramerLink
import ProximityPrize.SubmissionLower.PeakRule7114
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
noncomputable section
namespace ahk.Geo.baE.gip.pvv
set_option backward.isDefEq.respectTransparency false
open abk.Geometry MvPolynomial Finset Flow
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open a6C (L a7X)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) dVZ
open baw baw.baA
open scoped Classical
variable{M N:Raw}{i:ℕ}{x:Fin 5→dVZ}{y:Polynomial L}
variable{Γ Δ:Finset K}{g:a5j}{s z:K}{h:ℕ}
section
open af1 (chain)
def den(M:Raw):=M^2
def force(M N:Raw):=M*N
def ajE(M N:Raw):=2*(M*kff M -
 N*pderiv 0 M)
def aNz(M N F:Raw):=den M*kff F-force M N*pderiv 0 F
def num(M N:Raw):ℕ→Raw
 | 0=>v 0
 | i+1=>C (↑(i+1:ℕ):dVZ)⁻¹ *
   (aNz M N (num M N i)-(i:Raw)*ajE M N*num M N i)
theorem regular(M N:Raw):aNz M N (den M)=den M*ajE M N:=by
 simp only[aNz,den,sq,force,ajE,mDu,Derivation.leibniz,smul_eq_mul]
 ring
theorem rRo(hx:∀i:Fin 5,i≠0→dX (x i)=0)(hz:eval x N+eval x M*dX (x 0)=0)(F:Raw):
  eval x (aNz M N F)=eval x (den M)*dX (eval x F):=by
 rw[chain hx F]
 simp only[aNz,den,force,map_sub,map_mul,map_pow]
 linear_combination -eval x M*eval x (pderiv 0 F)*hz
theorem succ_ne(h:i+1≤136659):(↑(i+1:ℕ):dVZ)≠0:=by
 have hn:=nmx (n:=i+1) (by omega) (h.trans_lt Dp)
 intro he
 apply hn
 rw[←map_natCast (algebraMap dVZ Ω),he,map_zero]
theorem aLB(hx:∀i:Fin 5,i≠0→dX (x i)=0)(hz:eval x N+eval x M*dX (x 0)=0)
  (hy:x 0=ι y)(hb:eval x (den M)≠0)(hi:i≤136659):
  eval x (num M N i)=eval x (den M)^i*ι (Polynomial.hasseDeriv i y):=by
 have hL:eval x (ajE M N)=dX (eval x (den M)):=by
  apply mul_left_cancel₀ hb
  rw[←map_mul,←regular,rRo hx hz]
 induction i with
 | zero=>rw[num,eval_X,hy,pow_zero,one_mul,Polynomial.hasseDeriv_zero];rfl
 | succ i ih=>
  rw[num,map_mul,eval_C,map_sub,rRo hx hz,map_mul,map_mul,map_natCast,hL,ih (by omega),
   mCx,mCC,bbU.rRq]
  apply mul_left_cancel₀ (succ_ne hi)
  rw[←mul_assoc,mul_inv_cancel₀ (succ_ne hi),one_mul]
  cases i with
  | zero=>simp
  | succ i=>
   simp only[Nat.add_sub_cancel,Nat.cast_succ,pow_succ]
   ring
end
section
open af1 (rRE rRG rRs)
variable{d:ℕ}{a:Fin 2→ℕ}
theorem d4q(h:Bound M d 0 a):
  Bound (den M) (2*d) 0 (fun i=>2*a i):=by
 rw[den,pow_two]
 exact rRs h h
theorem d01(h:Bound M d 0 a)(k:Bound N d 0 a):
  Bound (ajE M N) (2*d) 0 (fun i=>2*a i):=
 ((rRs h (rRG h)).sub
  (rRs k (rRE h))).two_mul
theorem d4w(h:Bound M d 0 a)(k:Bound N d 0 a)(hd:1≤d)(n:ℕ):
  Bound (num M N n) ((5+n)*(2*d)) 0 (fun j=>(5+n)*(2*a j)):=by
 induction n with
 | zero=>
  rw[num]
  apply rRa.mpr
  intro e he
  rw[support_X,mem_singleton] at he
  subst e
  simp
  omega
 | succ i ih=>
  have hh:Bound (force M N) (2*d) 0 (fun i=>2*a i):=
   rRs h k
  rw[num,aNz,←add_assoc]
  simp only[Nat.add_mul (5+i) 1,one_mul]
  apply Bound.const_mul
  apply Bound.sub
  · apply Bound.sub
    · exact((d4q h).mul (rRG ih)).mono (by omega) le_rfl (fun i=>by omega)
    exact(hh.mul (rRE ih)).mono (by omega) le_rfl (fun i=>by omega)
  exact(((d01 h k).nat_mul i).mul ih).mono (by omega) le_rfl (fun i=>by omega)
theorem rRk(h:Bound M d 0 a):
  bb4 (den M)∈afH slots (2*d) 0 (fun i=>2*a i) 1:=by
 simp only[afH,one_mul]
 exact qse.mp (d4q h)
theorem rRr(h:Bound M d 0 a)(k:Bound N d 0 a)(hd:1≤d)(n:ℕ):
  bb4 (num M N n)∈afH slots (2*d) 0 (fun i=>2*a i) (5+n):=by
 simp only[afH,mul_zero]
 exact qse.mp (d4w h k hd n)
end
section
open af1 (down ak5 rRv rRj rRt pair short rRB rRA)
variable{d a:ℕ}
variable{U B:R}{G:ℕ→R}
theorem rRl(q:ajh (afH slots (2*d) 0
  (fun i=>2* (![a,0]:Fin 2→ℕ) i) 2) U B G):
  ajh (ak5 d a) (down U) (down B) (fun i=>down (G i)):=by
 intro f k hf
 let D:=afH slots (2*d) 0 (fun i=>2* (![a,0]:Fin 2→ℕ) i) 2
 have he:down.comp (aeval (R:=Ω) (inputs U B G)) =
   aeval (R:=Ω) (inputs (down U) (down B) (fun i=>down (G i))):=by
  ext i
  rw[AlgHom.comp_apply,aeval_X,aeval_X]
  rcases i with _|(_|i)<;>rfl
 change _∈(D.map down.toLinearMap)^k
 rw[←he,AlgHom.comp_apply,←Submodule.map_pow]
 exact⟨_,q hf,map_pow down _ _⟩
theorem akA(h:Bound M d 0 ![a,0])(k:Bound N d 0 ![a,0])(hd:1≤d)(ha:1≤a):
  rQ6 ⊥ (ak5 d a) (down (bb4 (den M)))
   (fun i=>down (bb4 (num M N i))):=by
 refine⟨rRv ..,?_⟩
 intro J _ _ hj
 obtain⟨i,hi⟩:=rRj hj
 obtain⟨U,he,hU⟩:=rRt hd ha i
 refine⟨down U,by rw[he];exact hi,?_⟩
 exact rRl (rRp (Nat.zero_le _) hU (rRk h) (fun i _=>rRr h k hd i))
theorem rRz(hz:∀z∈Γ,eval (short g s z) N+eval (short g s z) M*dX (short g s z 0)=0)
  (hb:∀z∈Γ,eval (af1.pair g s z) (down (bb4 (den M)))≠0):
  hFF (af1.pair g s) g Γ (down (bb4 (den M))) (fun i=>down (bb4 (num M N i))) 136659:=by
 intro z hm i hi
 have he:=hz z hm
 have hn:=hb z hm
 rw[rRA,map_ne_zero_iff _ (algebraMap dVZ Ω).injective] at hn
 rw[rRA,rRA,aLB (rRB g s z) he (y:=a7X (g z)) rfl hn hi,map_mul,map_pow,
  a7X,Polynomial.hasseDeriv_map]
 rfl
end
section
open af1 (down ak5 rRv rRw short rRA)
theorem rRu:
  mixed (⊥ : Ideal rQ7) [ak5 5 325,ak5 5 325]≤52000:=by
 have hh:dim (⊥ : Ideal rQ7)≤1+1:=by simp
 have hl:hEW ([]:List (Submodule Ω rQ7)):=by simp[hEW]
 have hp:=rRv 5 325
 have hc:=kcL Ω ![4*325,4*5]
 refine(hJu (hl.cons hp) hh hp hc (rRw 5 325)).trans ?_
 rw[ptn (I:=(⊥ : Ideal rQ7)) ((hl.cons hp).cons hc) hh
  (List.Perm.swap (ak5 5 325) (aqf Ω ![4*325,4*5]) [])]
 refine(hJu (hl.cons hc) hh hp hc (rRw 5 325)).trans ?_
 rw[ahm.kez]
 norm_num
theorem cost(pk:Agreement g s Γ h)(hh:h≤5588)(hs:Δ⊆Γ)
  (hm:Bound M 5 0 ![325,0])(hn:Bound N 5 0 ![325,0])
  (hz:∀z∈Δ,eval (short g 0 z) N+eval (short g 0 z) M*dX (short g 0 z 0)=0)
  (hb:∀z∈Δ,eval (short g 0 z) M≠0):
  Δ.card≤226937767888000:=by
 have hd:∀z∈Δ,eval (af1.pair g 0 z) (down (bb4 (den M)))≠0:=by
  intro z he
  rw[rRA,map_ne_zero_iff _ (algebraMap dVZ Ω).injective,den,map_pow]
  exact pow_ne_zero _ (hb z he)
 have h₁:=(akA hm hn Dp Dp).total pk hh hs (rRz hz hd)
  hd (af1.pair_inj g 0).injOn (J:=⊥) (by infer_instance) le_rfl (n:=2)
  (by simp) (fun z _=>by simp)
 change (Δ.card:ℚ)≤66062^2*mixed ⊥ [ak5 5 325,ak5 5 325] at h₁
 have hu:(Δ.card:ℚ)≤226937767888000:=by linarith only[h₁,rRu]
 exact_mod_cast hu
end
section
open a6I (Law jetDegree a6y Input)
open af1 (short)
variable{G:Law}{j:Fin 4}
section
def rRb(G:Law):Raw:=
 rename rRx (MvPolynomial.map Slope.coeffEquiv.toRingHom G)
theorem rRh(G:Law):bb4 (rRb G)=Slope.embed G:=by
 rw[rRb,bb4,map_rename,MvPolynomial.map_map]
 rfl
theorem rRf(g:a5j)(z:K)(G:Law):
  eval (kfg g 0 z) (rRb G)=Slope.coeffEquiv (eval (a6I.point g z) G):=by
 have h:Slope.pu2 0=0:=by
  funext i
  fin_cases i<;>simp[Slope.pu2,ghP.seed]
 apply(algebraMap dVZ Ω).injective
 rw[←h5A,rRh,Slope.rRm,aeval_rename,Slope.rRn,h,sub_zero,
  aeval_eq_eval,eval_map,←eval₂_comp]
 rfl
theorem rRe(G:Law)(i:Fin 4):
  degreeOf (rRx i) (rRb G)=degreeOf i G:=by
 rw[rRb,degreeOf_rename_of_injective rRy,degreeOf_eq_sup,
  support_map_of_injective _ Slope.coeffEquiv.injective,←degreeOf_eq_sup]
theorem rRg(G:Law):degreeOf 2 (rRb G)=0:=by
 unfold rRb
 by_contra h
 obtain⟨i,_,he⟩:=mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr h)
 exact Fin.succAbove_ne _ _ he
theorem rRd(hu:degreeOf 0 G≤5)(hv:degreeOf 1 G=0)
  (ha:degreeOf 2 G≤325)(hb:degreeOf 3 G=0):
  Bound (rRb G) 5 0 ![325,0]:=by
 apply rRa.mpr
 intro e he
 have h₀:e 0≤5:=(le_degreeOf_of_mem_support (rRx 0) he).trans ((rRe G 0).le.trans hu)
 have h₁:e 1≤0:=(le_degreeOf_of_mem_support (rRx 1) he).trans ((rRe G 1).le.trans hv.le)
 have h₂:e 2≤0:=(le_degreeOf_of_mem_support 2 he).trans (rRg G).le
 have h₃:e 3≤325:=(le_degreeOf_of_mem_support (rRx 2) he).trans ((rRe G 2).le.trans ha)
 have h₄:e 4≤0:=(le_degreeOf_of_mem_support (rRx 3) he).trans ((rRe G 3).le.trans hb.le)
 exact⟨by omega,by omega,h₃,h₄⟩
theorem rRc(x:Fin 5→dVZ)(hv:degreeOf 1 G=0)(hb:degreeOf 3 G=0):
  eval ![x 0,0,0,x 3,0] (rRb G)=eval x (rRb G):=by
 refine eval₂Hom_congr' rfl ?_ rfl
 intro i hi _
 have h:=mem_vars_iff_degreeOf_ne_zero.mp hi
 fin_cases i
 · rfl
 · exact(h ((rRe G 1).trans hv)).elim
 · exact(h (rRg G)).elim
 · rfl
 · exact(h ((rRe G 3).trans hb)).elim
theorem rRi(g:a5j)(z:K)(hv:degreeOf 1 G=0)(hb:degreeOf 3 G=0):
  eval (short g 0 z) (rRb G)=Slope.coeffEquiv (eval (a6I.point g z) G):=by
 rw[←rRf]
 exact rRc (kfg g 0 z) hv hb
end
section
def rRC(G:Law):=pderiv 1 G
def rQ8(G:Law):=G-v 1*rRC G
theorem nub(hv:degreeOf 1 G≤1):degreeOf 1 (rRC G)=0:=
 Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le_sub_one 1 G).trans (by omega))
theorem nuc(hv:degreeOf 1 G=1):rRC G≠0:=by
 apply pderiv_ne_zero_of_natCast_ne_zero
 rw[hv,Nat.cast_one]
 exact one_ne_zero
theorem rRD(j:Fin 4)(G:Law):degreeOf j (rRC G)≤degreeOf j G:=
 degreeOf_pderiv_le ..
theorem bnK(hv:degreeOf 1 G≤1):degreeOf 1 (rQ8 G)=0:=by
 have he:degreeOf 1 (rQ8 G)≤1:=by
  refine(degreeOf_sub_le ..).trans (max_le hv ((degreeOf_mul_le ..).trans ?_))
  rw[nub hv,degreeOf_X_self]
 by_contra hn
 apply nuc (show degreeOf 1 (rQ8 G)=1 by omega)
 rw[rRC,rQ8,map_sub,pderiv_mul,pderiv_eq_zero_of_degreeOf_eq_zero (nub hv)]
 simp[rRC]
theorem rQ9(hj:j≠1)(G:Law):degreeOf j (rQ8 G)≤degreeOf j G:=by
 refine(degreeOf_sub_le ..).trans (max_le le_rfl ((degreeOf_mul_le ..).trans ?_))
 rw[degreeOf_X_of_ne hj,zero_add]
 exact degreeOf_pderiv_le ..
theorem speed(g:a5j)(z:K):
  dX (short g 0 z 0)=Slope.coeffEquiv (a6I.point g z 1):=by
 apply(algebraMap dVZ Ω).injective
 have h₁:=congrFun (Slope.rRn g 0 z) 1
 change point g 0 z 1=Slope.puX (a6I.point g z 1-0) at h₁
 rw[sub_zero] at h₁
 change algebraMap dVZ Ω (dX (ι (a7X (g z))))=Slope.puX (a6I.point g z 1)
 rw[mCs]
 exact h₁
theorem solve(hv:degreeOf 1 G=1)(hb:degreeOf 3 G=0)
  (hz:eval (a6I.point g z) G=0):
  eval (short g 0 z) (rRb (rQ8 G))+eval (short g 0 z) (rRb (rRC G)) *
   dX (short g 0 z 0)=0:=by
 rw[rRi g z (bnK hv.le) (Nat.eq_zero_of_le_zero
   ((rQ9 (show(3:Fin 4)≠1 by decide) G).trans hb.le)),
  rRi g z (nub hv.le) (Nat.eq_zero_of_le_zero ((rRD 3 G).trans hb.le)),
  speed,rQ8,map_sub,hz,map_mul,eval_X,map_sub,map_zero,map_mul]
 ring
end
section
variable{r:I→K}{B₁ V₁:Polynomial K}{J:a5j}{a:ℕ}
theorem igi(hv:degreeOf 1 G=1):
  ∃H:Law,H∣G∧Irreducible H∧degreeOf 1 H=1:=by
 induction G using UniqueFactorizationMonoid.induction_on_prime with
 | h₁=>simp at hv
 | h₂ c hc=>
  obtain⟨q,_,he⟩:=isUnit_iff_eq_C_of_isReduced.mp hc
  rw[he,degreeOf_C] at hv
  contradiction
 | h₃ f q hf hq ih=>
  rw[degreeOf_mul_eq hq.ne_zero hf] at hv
  by_cases he:degreeOf 1 q=1
  · exact⟨q,dvd_mul_right ..,hq.irreducible,he⟩
  obtain⟨H,hd,hi,hv⟩:=ih (by omega)
  exact⟨H,hd.trans (dvd_mul_left ..),hi,hv⟩
theorem scalar(q:Input r g Γ B₁ V₁ J a s)(hs:Δ⊆Γ)(hn:G≠0)
  (hu:degreeOf 0 G≤5)(hv:degreeOf 1 G=0)
  (ha:degreeOf 2 G≤325)(hb:degreeOf 3 G≤7)(hc:a6y g Δ G):
  Δ.card≤550000000000:=by
 have he:a6I.a8L G≤14914945356:=by
  unfold a6I.a8L a6J.a6M.p
  omega
 have ht:=q.h5F hs hn hu hv (ha.trans_lt Dp) he Dp Dp hc
 omega
theorem active(q:Input r g Γ B₁ V₁ J a s)(pk:Agreement g s Γ h)(hh:h≤5588)
  (hs:Δ⊆Γ)(hu:degreeOf 0 G≤5)(hv:degreeOf 1 G=1)
  (ha:degreeOf 2 G≤325)(hb:degreeOf 3 G=0)(hc:a6y g Δ G):
  Δ.card≤227487767888000:=by
 let A:=Δ.filter (fun z=>eval (a6I.point g z) (rRC G)=0)
 let U:=Δ.filter (fun z=> ¬ eval (a6I.point g z) (rRC G)=0)
 have hm:degreeOf 3 (rRC G)=0:=Nat.eq_zero_of_le_zero ((rRD 3 G).trans hb.le)
 have ht:A.card≤550000000000:=
  scalar q ((filter_subset ..).trans hs) (nuc hv) ((rRD 0 G).trans hu) (nub hv.le)
   ((rRD 2 G).trans ha) (hm.le.trans Dp) (fun _ hz=>(mem_filter.mp hz).2)
 have hU:U.card≤226937767888000:=by
  refine cost pk hh ((filter_subset ..).trans hs)
   (rRd ((rRD 0 G).trans hu) (nub hv.le) ((rRD 2 G).trans ha) hm)
   (rRd ((rQ9 Dp G).trans hu) (bnK hv.le) ((rQ9 Dp G).trans ha)
    (Nat.eq_zero_of_le_zero ((rQ9 Dp G).trans hb.le)))
   (fun z hz=>solve hv hb (hc z (mem_filter.mp hz).1)) ?_
  intro z hz
  rw[rRi g z (nub hv.le) hm,map_ne_zero_iff _ Slope.coeffEquiv.injective]
  exact(mem_filter.mp hz).2
 have hsum:A.card+U.card=Δ.card:=card_filter_add_card_filter_not _
 omega
end
end
end ahk.Geo.baE.gip.pvv
end
end
section
section
/-!
Three polynomials of different degrees below the characteristic have independent
jets of orders 0, 1 and 2 at a transcendental point.  The factor of two in the
leading coefficient calculation is only used as a multiplier.
-/
namespace puT
open Polynomial
variable{k E:Type*} [Field k][Field E]
private def lxv{R:Type*} [CommRing R](a b c d e f g h i:R):R:=
 a*e*i+b*f*g+c*d*h-a*f*h-b*d*i-c*e*g
private theorem rU8{a b c d e f g h i u v w:E}
  (hn:u≠0∨v≠0∨w≠0)
  (h₁:u*a+v*b+w*c=0)(h₂:u*d+v*e+w*f=0)
  (h₃:u*g+v*h+w*i=0):
  lxv a b c d e f g h i=0:=by
 unfold lxv
 rcases hn with hu | hv | hw
 · apply(mul_eq_zero.mp (show u*_=0 from ?_)).resolve_left hu
   linear_combination (e*i-f*h)*h₁+(c*h-b*i)*h₂+(b*f-c*e)*h₃
 · apply(mul_eq_zero.mp (show v*_=0 from ?_)).resolve_left hv
   linear_combination (f*g-d*i)*h₁+(a*i-c*g)*h₂+(c*d-a*f)*h₃
 · apply(mul_eq_zero.mp (show w*_=0 from ?_)).resolve_left hw
   linear_combination (d*h-e*g)*h₁+(b*g-a*h)*h₂+(a*e-b*d)*h₃
private noncomputable def atw(n:ℕ)(f:k[X]):k[X]:=Polynomial.X^n*hasseDeriv n f
private theorem rVD(n:ℕ)(f:k[X])(m:ℕ):
  (atw n f).coeff m=(m.choose n:k)*f.coeff m:=by
 rw[atw,coeff_X_pow_mul']
 split_ifs with h
 · rw[hasseDeriv_coeff,Nat.sub_add_cancel h]
 · simp[Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]
private theorem rVE(n:ℕ)(f:k[X]):
  (atw n f).natDegree≤f.natDegree:=by
 refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm=> ?_
 rw[rVD,coeff_eq_zero_of_natDegree_lt hm,mul_zero]
private theorem rVx(f g h:k[X])(a b c:ℕ):
  (atw a f*atw b g*atw c h).coeff
   (f.natDegree+g.natDegree+h.natDegree) =
  ((f.natDegree.choose a:k)*f.leadingCoeff) *
   ((g.natDegree.choose b:k)*g.leadingCoeff) *
   ((h.natDegree.choose c:k)*h.leadingCoeff):=by
 have hab:=natDegree_mul_le.trans
  (Nat.add_le_add (rVE a f) (rVE b g))
 rw[coeff_mul_add_eq_of_natDegree_le hab (rVE c h),
   coeff_mul_add_eq_of_natDegree_le (rVE a f) (rVE b g)]
 simp only[rVD,coeff_natDegree]
private theorem rVy(n:ℕ):2*(n.choose 2:k)=(n:k)^2-(n:k):=by
 cases n with
 | zero=>simp
 | succ n=>
  have h:2*(n+1).choose 2=(n+1)*n:=by
   simpa[Nat.mul_comm] using (Nat.add_one_mul_choose_eq n 1).symm
  have h':2*((n+1).choose 2:k)=((n:k)+1)*n:=by
   simpa only[Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using
    congrArg (Nat.cast:ℕ→k) h
  rw[h',Nat.cast_succ]
  ring
private noncomputable def wr(f g h:k[X]):k[X]:=
 lxv (atw 0 f) (atw 1 f) (atw 2 f)
    (atw 0 g) (atw 1 g) (atw 2 g)
    (atw 0 h) (atw 1 h) (atw 2 h)
private theorem rVF(f g h:k[X]):
  2*(wr f g h).coeff (f.natDegree+g.natDegree+h.natDegree) =
  f.leadingCoeff*g.leadingCoeff*h.leadingCoeff *
   ((g.natDegree:k)-f.natDegree) *
   ((h.natDegree:k)-f.natDegree) *
   ((h.natDegree:k)-g.natDegree):=by
 simp only[wr,lxv,coeff_sub,coeff_add,rVx,
  Nat.choose_zero_right,Nat.choose_one_right,Nat.cast_one,one_mul]
 let t:=f.leadingCoeff*g.leadingCoeff*h.leadingCoeff
 linear_combination
  t*((h.natDegree:k)-g.natDegree)*(rVy (k:=k) f.natDegree) +
  t*((f.natDegree:k)-h.natDegree)*(rVy (k:=k) g.natDegree) +
  t*((g.natDegree:k)-f.natDegree)*(rVy (k:=k) h.natDegree)
private theorem rVG(j:k[X] →+* E)(hj:Function.Injective j)
  {u v w:E}(hn:u≠0∨v≠0∨w≠0){f g h:k[X]}
  (hf:u*j f+v*j (derivative f)+w*j (hasseDeriv 2 f)=0)
  (hg:u*j g+v*j (derivative g)+w*j (hasseDeriv 2 g)=0)
  (hh:u*j h+v*j (derivative h)+w*j (hasseDeriv 2 h)=0):
  wr f g h=0:=by
 have H:=rU8 hn hf hg hh
 apply hj
 rw[map_zero]
 simp only[wr,lxv,atw,hasseDeriv_zero,hasseDeriv_one,
  LinearMap.id_apply,map_mul,map_add,map_sub,map_pow,pow_zero,pow_one,one_mul]
 unfold lxv at H
 linear_combination (j Polynomial.X)^3*H
private theorem pick(S:Submodule k k[X])(hs:2<Module.finrank k S)(a b:ℕ):
  ∃f∈S,f≠0∧f.natDegree≠a∧f.natDegree≠b:=by
 let L:S →ₗ[k] k×k:=((lcoeff k a).prod (lcoeff k b)).comp S.subtype
 have hL:LinearMap.ker L≠ ⊥ := by
  intro he
  have hr:=LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp he)
  exact hs.not_ge (by simpa[Module.finrank_prod] using hr)
 obtain⟨f,hf,hn⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hL
 have hfn:(f:k[X])≠0:=fun e=>hn (Subtype.ext e)
 have hc:((f:k[X]).coeff a,(f:k[X]).coeff b)=(0,0):=hf
 have ha:=congrArg Prod.fst hc
 have hb:=congrArg Prod.snd hc
 refine⟨f,f.property,hfn, ?_, ?_⟩
 · intro e
   exact(leadingCoeff_ne_zero.mpr hfn) (by rw[leadingCoeff,e];exact ha)
 · intro e
   exact(leadingCoeff_ne_zero.mpr hfn) (by rw[leadingCoeff,e];exact hb)
/-- A nonzero linear relation on the first three jets at a transcendental point
cuts the space of polynomials of degree less than the characteristic down to
dimension at most two. -/
theorem finrank_le_two{p d:ℕ} [CharP k p](j:k[X] →+* E)
  (hj:Function.Injective j)(hd:d<p)
  {u v w:E}(huvw:u≠0∨v≠0∨w≠0)
  (S:Submodule k k[X])(hdeg:∀f∈S,f.natDegree≤d)
  (hvan:∀f∈S,u*j f+v*j (derivative f)+w*j (hasseDeriv 2 f)=0):
  Module.finrank k S≤2:=by
 by_contra! hs
 obtain⟨f,hf,hf₀, -, -⟩:=pick S hs 0 0
 obtain⟨g,hg,hg₀,hgf, -⟩:=pick S hs f.natDegree f.natDegree
 obtain⟨h,hh,hh₀,hhf,hhg⟩:=pick S hs f.natDegree g.natDegree
 have hcast (a b:k[X]) (ha:a∈S) (hb:b∈S) (hne:a.natDegree≠b.natDegree):
   (a.natDegree:k)-b.natDegree≠0:=by
  exact sub_ne_zero.mpr fun e=>hne (CharP.natCast_injOn_Iio k p
   ((hdeg a ha).trans_lt hd) ((hdeg b hb).trans_lt hd) e)
 have amJ:=rVF f g h
 rw[rVG j hj huvw (hvan f hf) (hvan g hg) (hvan h hh),coeff_zero,mul_zero] at amJ
 exact(mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
  (mul_ne_zero (leadingCoeff_ne_zero.mpr hf₀) (leadingCoeff_ne_zero.mpr hg₀))
  (leadingCoeff_ne_zero.mpr hh₀)) (hcast g f hg hf hgf)) (hcast h f hh hf hhf))
  (hcast h g hh hg hhg)) amJ.symm
end puT
end
section
/-! Common denominators for parameter-dependent linear systems at finitely many points. -/
noncomputable section
namespace rUY
open Matrix MvPolynomial
variable{k V W ι:Type*} [Field k][Fintype V]
/-- If a family of rows has trivial common kernel, a square submatrix is invertible.
The original row index need not be finite. -/
private theorem square[DecidableEq V](A:W→V→k)
  (h:∀y:V→k,(∀w,A w ⬝ᵥ y=0)→y=0):
  ∃f:V→ W,(Matrix.of (fun i j=>A (f i) j)).det≠0:=by
 classical
 obtain⟨κ,f,_,hspan,hli⟩:=exists_linearIndependent' k A
 letI:Finite κ:=hli.finite
 letI:Fintype κ:=Fintype.ofFinite κ
 let B:Matrix κ V k:=Matrix.of (A ∘ f)
 have hker:LinearMap.ker B.mulVecLin= ⊥ := by
  apply Matrix.ker_mulVecLin_eq_bot_iff.mpr
  intro y hy
  apply h y
  intro w
  have hw:A w∈Submodule.span k (Set.range (A ∘ f)):=by
   rw[hspan]
   exact Submodule.subset_span (Set.mem_range_self w)
  generalize A w=t at hw ⊢
  induction hw using Submodule.span_induction with
  | mem a ha=>
   obtain⟨i,rfl⟩:=ha
   exact congrFun hy i
  | zero=>simp
  | add a b _ _ ha hb=>rw[add_dotProduct,ha,hb,add_zero]
  | smul c a _ ha=>rw[smul_dotProduct,ha,smul_zero]
 have hc:LinearIndependent k B.col:=
  Matrix.mulVec_injective_iff.mp (LinearMap.ker_eq_bot.mp hker)
 have hn:Fintype.card V=Fintype.card κ:=by
  apply Nat.le_antisymm
  · simpa only[Module.finrank_pi] using hc.fintype_card_le_finrank
  · simpa only[Module.finrank_pi] using hli.fintype_card_le_finrank
 let e:V ≃ κ:=Fintype.equivOfCardEq hn
 refine⟨f ∘ e,Matrix.nonsingular_iff_det_ne_zero.mp (Matrix.linearIndependent_row_iff.mp ?_)⟩
 exact hli.comp e e.injective
private theorem rU7[DecidableEq V](A:Matrix V V (MvPolynomial (Fin 2) k))
  (i:Fin 2)(d:ℕ)(ha:∀v w,(A v w).degreeOf i≤d):
  A.det.degreeOf i≤Fintype.card V*d:=by
 classical
 rw[Matrix.det_apply]
 apply(degreeOf_sum_le _ _ _).trans
 apply Finset.sup_le
 intro σ _
 have hp:degreeOf i (∏v,A (σ v) v)≤Fintype.card V*d:=by
  apply(degreeOf_prod_le _ _ _).trans
  calc
   _≤ ∑_v:V,d:=Finset.sum_le_sum (fun v _=>ha (σ v) v)
   _=_:=by simp
 rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;>
  simpa[h,Units.smul_def,degreeOf_neg] using hp
/-- Cramer's identity holds at every evaluation, even at points where the chosen
minor vanishes. -/
private theorem rU5[DecidableEq V]
  (A:Matrix V V (MvPolynomial (Fin 2) k))(b:V→MvPolynomial (Fin 2) k)
  (t:Fin 2→k)(x:V→k)(v:V)
  (h:∀i, ∑j,eval t (A i j)*x j=eval t (b i)):
  eval t (A.updateCol v b).det=x v*eval t A.det:=by
 have he:A.map (eval t) *ᵥ x=eval t ∘ b:=funext h
 rw[RingHom.map_det,RingHom.map_det]
 change ((A.updateCol v b).map (eval t)).det=x v*(A.map (eval t)).det
 rw[Matrix.map_updateCol, ←Matrix.cramer_apply, ←he,Matrix.cramer_eq_adjugate_mulVec,
  Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec,
  Pi.smul_apply,smul_eq_mul,mul_comm]
/-- Combine the candidate solutions by constant linear combinations. At each step,
there is at most one forbidden coefficient for each point with nonzero second
denominator. -/
private theorem glue[Infinite k](s:Finset ι)(u:ι→Fin 2→k)
  (good:MvPolynomial (Fin 2) k→(V→MvPolynomial (Fin 2) k)→ Prop)
  (hzero:good 0 0)
  (hadd:∀R P T Q c,good R P→ good T Q →
   good (R+C c*T) (fun v=>P v+C c*Q v))
  (hloc:∀z∈s, ∃R P,good R P∧eval (u z) R≠0):
  ∃R P,good R P∧ ∀z∈s,eval (u z) R≠0:=by
 classical
 induction s using Finset.induction_on with
 | empty=>exact⟨0,0,hzero,by simp⟩
 | @insert z t _ ih=>
  obtain⟨R,P,hR,hr⟩:=ih (fun w hw=>hloc w (Finset.mem_insert_of_mem hw))
  obtain⟨T,Q,hT,ht⟩:=hloc z (Finset.mem_insert_self ..)
  let bad (w:ι):k:= -eval (u w) R/eval (u w) T
  obtain⟨c,hc⟩:=Infinite.exists_notMem_finset ((insert z t).image bad)
  refine⟨_,_,hadd R P T Q c hR hT, ?_⟩
  intro w hw hf
  rw[map_add,map_mul,eval_C] at hf
  by_cases hw':eval (u w) T=0
  · rw[hw',mul_zero,add_zero] at hf
    rcases Finset.mem_insert.mp hw with rfl|h
    · exact ht hw'
    · exact hr w h hf
  · apply hc
    refine Finset.mem_image.mpr ⟨w,hw, ?_⟩
    exact((eq_div_iff hw').mpr (eq_neg_of_add_eq_zero_right hf)).symm
/-- A single common denominator for a family of uniquely solvable parameterized
linear systems. The coefficient and right-hand side bounds hold separately in
each variable. -/
theorem common[Infinite k](s:Finset ι)(u:ι→Fin 2→k)
  (M:V→ W→MvPolynomial (Fin 2) k)(h:W→MvPolynomial (Fin 2) k)
  (x:ι→V→k)(d:Fin 2→ℕ)
  (hM:∀v w i,(M v w).degreeOf i≤d i)
  (hh:∀w i,(h w).degreeOf i≤d i)
  (hx:∀z∈s, ∀w, ∑v,eval (u z) (M v w)*x z v=eval (u z) (h w))
  (hu:∀z∈s, ∀y:V→k,
   (∀w, ∑v,eval (u z) (M v w)*y v=eval (u z) (h w))→y=x z):
  ∃R:MvPolynomial (Fin 2) k, ∃P:V→MvPolynomial (Fin 2) k,
   (∀i,R.degreeOf i≤Fintype.card V*d i) ∧
   (∀v i,(P v).degreeOf i≤Fintype.card V*d i) ∧
   (∀z∈s,eval (u z) R≠0) ∧
   ∀z∈s, ∀v,eval (u z) (P v)=x z v*eval (u z) R
  := by
 classical
 let good (R:MvPolynomial (Fin 2) k) (P:V→MvPolynomial (Fin 2) k):=
  (∀i,R.degreeOf i≤Fintype.card V*d i) ∧
  (∀v i,(P v).degreeOf i≤Fintype.card V*d i) ∧
  ∀z∈s, ∀v,eval (u z) (P v)=x z v*eval (u z) R
 have hz:good 0 0:=by simp[good]
 have hmix:∀R P T Q c,good R P→ good T Q →
   good (R+C c*T) (fun v=>P v+C c*Q v):=by
  rintro R P T Q c ⟨hr,hp,ha⟩ ⟨ht,hq,hb⟩
  refine⟨fun i=>(degreeOf_add_le ..).trans
   (max_le (hr i) ((degreeOf_C_mul_le ..).trans (ht i))),
   fun v i=>(degreeOf_add_le ..).trans
   (max_le (hp v i) ((degreeOf_C_mul_le ..).trans (hq v i))), ?_⟩
  intro z hzs v
  simp only[map_add,map_mul,ha z hzs v,hb z hzs v]
  ring
 have hloc:∀z∈s, ∃R P,good R P∧eval (u z) R≠0:=by
  intro z hzs
  let A (w:W) (v:V):=eval (u z) (M v w)
  have hk:∀y,(∀w,A w ⬝ᵥ y=0)→y=0:=by
   intro y hy
   have hxy:x z+y=x z:=by
    apply hu z hzs
    intro w
    change A w ⬝ᵥ (x z+y)=_
    rw[dotProduct_add,hy,add_zero]
    exact hx z hzs w
   exact add_left_cancel (hxy.trans (add_zero (x z)).symm)
  obtain⟨f,hf⟩:=square A hk
  let B:Matrix V V (MvPolynomial (Fin 2) k):=Matrix.of (fun i j=>M j (f i))
  let b (i:V):=h (f i)
  refine⟨B.det,fun v=>(B.updateCol v b).det,⟨?_, ?_, ?_⟩, ?_⟩
  · exact fun i=>rU7 B i (d i) (fun v w=>hM w (f v) i)
  · intro v i
    apply rU7
    intro a c
    rw[Matrix.updateCol_apply]
    split
    · exact hh (f a) i
    · exact hM c (f a) i
  · exact fun w hw v=>rU5 B b (u w) (x w) v (fun i=>hx w hw (f i))
  · rw[RingHom.map_det]
    exact hf
 obtain⟨R,P,⟨hr,hp,ha⟩,he⟩:=glue s u good hz hmix hloc
 exact⟨R,P,hr,hp,he,ha⟩
end rUY
end
end
namespace rUY
open MvPolynomial
variable{k E V W ι σ:Type*} [Field k][Field E][Algebra k E][Fintype V]
/-- Apply a linear functional to the coefficients. -/
private noncomputable def project(φ:E →ₗ[k] k)(p:MvPolynomial σ E):
  MvPolynomial σ k:=
 ∑m∈p.support,monomial m (φ (p.coeff m))
private theorem d4y(φ:E →ₗ[k] k)(p:MvPolynomial σ E)(i:σ):
  (project φ p).degreeOf i≤p.degreeOf i:=by
 refine(degreeOf_sum_le i _ _).trans (Finset.sup_le ?_)
 intro m hm
 by_cases h:φ (p.coeff m)=0
 · simp[h]
 · rw[degreeOf_monomial_eq _ _ h]
   exact monomial_le_degreeOf i hm
private theorem aBK(φ:E →ₗ[k] k)(a:E)(b:k):
  φ (a*algebraMap k E b)=φ a*b:=by
 rw[mul_comm a, ←Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
private theorem rVp(φ:E →ₗ[k] k)(p:MvPolynomial σ E)(u:σ→k):
  eval u (project φ p)=φ (eval (algebraMap k E ∘ u) p):=by
 rw[project,map_sum,eval_eq _ p,map_sum]
 refine Finset.sum_congr rfl fun m _↦ ?_
 rw[eval_monomial,Finsupp.prod, ←aBK]
 simp only[map_prod,map_pow,Function.comp_apply]
/-- The full algebraic dual separates vectors in any vector space over a field. -/
private theorem rVo(u:σ→k)(m:V→MvPolynomial σ E)
  (b:MvPolynomial σ E)(y:V→k):
  (∀φ:E →ₗ[k] k, ∑v,eval u (project φ (m v))*y v=eval u (project φ b))↔
   ∑v,eval (algebraMap k E ∘ u) (m v)*algebraMap k E (y v) =
    eval (algebraMap k E ∘ u) b:=by
 simp_rw [rVp, ←aBK, ←map_sum]
 constructor
 · intro h
   apply Module.eval_apply_injective k
   exact LinearMap.ext h
 · exact fun h φ↦congrArg φ h
/-- Common Cramer denominators over the base field for equations with extension
coefficients and base-field unknowns. No finiteness is required of the extension. -/
theorem «over» [Infinite k] (s : Finset ι) (u : ι → Fin 2 → k)
  (M:V→ W→MvPolynomial (Fin 2) E)(h:W→MvPolynomial (Fin 2) E)
  (x:ι→V→k)(d:Fin 2→ℕ)
  (hM:∀v w i,(M v w).degreeOf i≤d i)
  (hh:∀w i,(h w).degreeOf i≤d i)
  (hx:∀z∈s, ∀w, ∑v,eval (algebraMap k E ∘ u z) (M v w)*algebraMap k E (x z v) =
   eval (algebraMap k E ∘ u z) (h w))
  (hu:∀z∈s, ∀y:V→k,
   (∀w, ∑v,eval (algebraMap k E ∘ u z) (M v w)*algebraMap k E (y v) =
    eval (algebraMap k E ∘ u z) (h w))→y=x z):
  ∃R:MvPolynomial (Fin 2) k, ∃P:V→MvPolynomial (Fin 2) k,
   (∀i,R.degreeOf i≤Fintype.card V*d i) ∧
   (∀v i,(P v).degreeOf i≤Fintype.card V*d i) ∧
   (∀z∈s,eval (u z) R≠0) ∧
   ∀z∈s, ∀v,eval (u z) (P v)=x z v*eval (u z) R:=by
 refine common (W:=W×(E →ₗ[k] k)) s u
  (fun v w↦project w.2 (M v w.1)) (fun w↦project w.2 (h w.1)) x d
  (fun v w i↦(d4y _ _ i).trans (hM v w.1 i))
  (fun w i↦(d4y _ _ i).trans (hh w.1 i)) ?_ ?_
 · rintro z hz ⟨w,φ⟩
   exact(rVo (u z) (fun v↦M v w) (h w) (x z)).mpr (hx z hz w) φ
 · intro z hz y hy
   refine hu z hz y fun w↦ ?_
   exact(rVo (u z) (fun v↦M v w) (h w) y).mp fun φ↦hy (w,φ)
end rUY
noncomputable section
namespace a6D.Decode
open MvPolynomial
open scoped Classical
variable{E:Type} [Field E]{a b:ℕ}
private def rVt(m:Fin 5 →₀ ℕ):Fin 2 →₀ ℕ:=
 Finsupp.equivFunOnFinite.symm ![m 3,m 4]
private def d4m(F:MvPolynomial (Fin 5) E)(p:(Fin 5 →₀ ℕ)→ Prop):
  MvPolynomial (Fin 2) E:=
 ∑m∈F.support,if p m then monomial (rVt m) (F.coeff m) else 0
private theorem rVk(F:MvPolynomial (Fin 5) E)(p:(Fin 5 →₀ ℕ)→ Prop)
  (ha:degreeOf 3 F≤a)(hb:degreeOf 4 F≤b):
  degreeOf 0 (d4m F p)≤a∧degreeOf 1 (d4m F p)≤b:=by
 have bound (i:Fin 2) (d:ℕ) (h:∀m∈F.support,rVt m i≤d):
   degreeOf i (d4m F p)≤d:=by
  unfold d4m
  refine(degreeOf_sum_le _ _ _).trans (Finset.sup_le ?_)
  intro m hm
  by_cases hp:p m
  · rw[ite_eq_left hp,degreeOf_monomial_eq _ _ (mem_support_iff.mp hm)]
    exact h m hm
  · simp[hp]
 exact⟨bound 0 a (degreeOf_le_iff.mp ha),bound 1 b (degreeOf_le_iff.mp hb)⟩
private theorem rVl(F:MvPolynomial (Fin 5) E)
  (hx:∀m∈F.support,m 0+m 1+m 2≤1)
  (hw:∃m∈F.support,1< m 1+2*m 2):
  d4m F (fun m=>m 2=1)≠0:=by
 obtain⟨m,hm,hw⟩:=hw
 have hm':=hx m hm
 have hm2:m 2=1:=by omega
 have hc:(d4m F (fun m=>m 2=1)).coeff (rVt m)=F.coeff m:=by
  unfold d4m
  rw[coeff_sum,Finset.sum_eq_single_of_mem m hm]
  · simp[hm2]
  intro n hn hnm
  by_cases hn2:n 2=1
  · have hn':=hx n hn
    have hd:rVt n≠rVt m:=by
     intro he
     have h3:n 3=m 3:=congrArg (fun t:Fin 2 →₀ ℕ=>t 0) he
     have h4:n 4=m 4:=congrArg (fun t:Fin 2 →₀ ℕ=>t 1) he
     apply hnm
     ext i
     fin_cases i<;>simp<;>omega
    simp[hn2,hd]
  · simp[hn2]
 intro h
 exact mem_support_iff.mp hm (by simpa[h] using hc.symm)
/-- Split an affine polynomial into its three linear coefficients and its constant
part. The weighted support witness forces the third coefficient to be nonzero. -/
theorem linearize(F:MvPolynomial (Fin 5) E)
  (hx:∀m∈F.support,m 0+m 1+m 2≤1)
  (ha:degreeOf 3 F≤a)(hb:degreeOf 4 F≤b)
  (hw:∃m∈F.support,1< m 1+2*m 2):
  ∃P Q R S:MvPolynomial (Fin 2) E,
   (degreeOf 0 P≤a∧degreeOf 1 P≤b) ∧
   (degreeOf 0 Q≤a∧degreeOf 1 Q≤b) ∧
   (degreeOf 0 R≤a∧degreeOf 1 R≤b) ∧
   (degreeOf 0 S≤a∧degreeOf 1 S≤b)∧R≠0 ∧
   ∀x:Fin 5→E,eval x F=eval ![x 3,x 4] P*x 0 +
    eval ![x 3,x 4] Q*x 1+eval ![x 3,x 4] R*x 2+eval ![x 3,x 4] S:=by
 refine⟨d4m F (fun m=>m 0=1),d4m F (fun m=>m 1=1),
  d4m F (fun m=>m 2=1),d4m F (fun m=>m 0+m 1+m 2=0),
  rVk F _ ha hb,rVk F _ ha hb,rVk F _ ha hb,
  rVk F _ ha hb,rVl F hx hw, ?_⟩
 intro x
 rw[eval_eq' x F]
 simp only[d4m,map_sum,Finset.sum_mul, ←Finset.sum_add_distrib]
 refine Finset.sum_congr rfl ?_
 intro m hm
 have hm':=hx m hm
 have hcases:
   (m 0=1∧m 1=0∧m 2=0)∨(m 0=0∧m 1=1∧m 2=0) ∨
   (m 0=0∧m 1=0∧m 2=1)∨(m 0=0∧m 1=0∧m 2=0):=by omega
 rw[Fin.prod_univ_five]
 rcases hcases with ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ <;>
  simp[h0,h1,h2,eval_monomial,Finsupp.prod_pow,Fin.prod_univ_two,rVt] <;>
  ring
private def weight(q:ℕ)(m:Fin 2 →₀ ℕ):ℕ:=m 0+q*m 1
private def a6O(q:ℕ)(R:MvPolynomial (Fin 2) E):Polynomial E:=
 ∑m∈R.support,Polynomial.monomial (weight q m) (R.coeff m)
private theorem rVC{q:ℕ}{m n:Fin 2 →₀ ℕ}(hm:m 0<q)
  (hn:n 0<q)(h:weight q n=weight q m):n=m:=by
 unfold weight at h
 have he:n 0=m 0:=by
  have t:=congrArg (fun v=>v%q) h
  simpa[Nat.add_mod,Nat.mod_eq_of_lt hm,Nat.mod_eq_of_lt hn] using t
 have hf:n 1=m 1:=Nat.eq_of_mul_eq_mul_left (by omega:0<q)
  (Nat.add_left_cancel (he ▸ h:m 0+q*n 1=m 0+q*m 1))
 ext i
 fin_cases i<;>assumption
private theorem rU0{q:ℕ}(R:MvPolynomial (Fin 2) E)(hR:R≠0)
  (ha:degreeOf 0 R<q):a6O q R≠0:=by
 obtain⟨m,hm⟩:=support_nonempty.mpr hR
 have hc:(a6O q R).coeff (weight q m)=R.coeff m:=by
  unfold a6O
  rw[Polynomial.finsetSum_coeff,Finset.sum_eq_single_of_mem m hm]
  · simp
  intro n hn hnm
  have hd:weight q n≠weight q m:=fun he=>hnm
   (rVC ((monomial_le_degreeOf 0 hm).trans_lt ha)
    ((monomial_le_degreeOf 0 hn).trans_lt ha) he)
  simp[Polynomial.coeff_monomial,Ne.symm hd]
 intro h
 exact mem_support_iff.mp hm (by rw[←hc,h,Polynomial.coeff_zero])
private theorem kYo(q:ℕ)(R:MvPolynomial (Fin 2) E)
  (x:Fin 2→E)(hx:x 1=x 0^q):(a6O q R).eval (x 0)=eval x R:=by
 rw[a6O,Polynomial.eval_finsetSum,eval_eq']
 refine Finset.sum_congr rfl ?_
 intro m _
 rw[Polynomial.eval_monomial,weight,pow_add,pow_mul,Fin.prod_univ_two,hx]
private theorem rUZ(q:ℕ)(R:MvPolynomial (Fin 2) E)
  (ha:degreeOf 0 R≤a)(hb:degreeOf 1 R≤b):
  (a6O q R).natDegree≤a+q*b:=by
 unfold a6O
 apply Polynomial.natDegree_sum_le_of_forall_le
 intro m hm
 exact(Polynomial.natDegree_monomial_le _).trans
  (Nat.add_le_add (degreeOf_le_iff.mp ha m hm) (Nat.mul_le_mul_left q (degreeOf_le_iff.mp hb m hm)))
/-- Root bound on the graph of the power map for distinct first coordinates. -/
theorem pvc{ι:Type}{q:ℕ}(T:Finset ι)(u:ι→Fin 2→E)
  (hu:Set.InjOn (fun z=>u z 0) (↑T:Set ι))
  (hp:∀z∈T,u z 1=(u z 0)^q)
  (R:MvPolynomial (Fin 2) E)(hR:R≠0)
  (ha:degreeOf 0 R≤a)(hb:degreeOf 1 R≤b)(haq:a<q):
  (T.filter fun z=>eval (u z) R=0).card≤a+q*b:=by
 have hn:=rU0 R hR (ha.trans_lt haq)
 refine le_trans ?_ (rUZ q R ha hb)
 refine le_trans ?_ (Polynomial.card_roots' (a6O q R))
 refine le_trans ?_ (Multiset.toFinset_card_le _)
 refine Finset.card_le_card_of_injOn (fun z=>u z 0) ?_ ?_
 · intro z hz
   obtain⟨hz,hzero⟩:=Finset.mem_filter.mp hz
   exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hn).mpr
    ((kYo q R (u z) (hp z hz)).trans hzero))
 · exact hu.mono fun _ hz=>(Finset.mem_filter.mp hz).1
theorem rVu{ι:Type}(T:Finset ι)(u:ι→Fin 2→E)
  (hu:Set.InjOn (fun z=>u z 0) (↑T:Set ι))
  (hp:∀z∈T,u z 1=(u z 0)^2130706433)
  (R:MvPolynomial (Fin 2) E)(hR:R≠0)
  (ha:degreeOf 0 R≤a)(hb:degreeOf 1 R≤b)(hab:a+11*b≤42):
  (T.filter fun z=>eval (u z) R=0).card≤7000000000:=by
 exact(pvc T u hu hp R hR ha hb (by omega)).trans (by omega)
end a6D.Decode
end
namespace a6D
open Finset Polynomial
variable{k I ι:Type} [Field k][Fintype I]
private noncomputable def rU6(V:Submodule k (Polynomial k))(x:k):Submodule k (Polynomial k):=
 V⊓LinearMap.ker (Polynomial.aeval x).toLinearMap
private theorem rVc{V:Submodule k (Polynomial k)}{D:ℕ}
  (hd:∀f∈V,f.natDegree≤D):Module.Finite k V:=by
 have hle:V≤Polynomial.degreeLT k (D+1):=by
  intro f hf
  exact Polynomial.mem_degreeLT.mpr
   (Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_of_le (hd f hf))))
 exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
private theorem rVi(aSW:I→k)(hinj:Function.Injective aSW)
  (hc:Fintype.card I=262144)(T:Finset ι)(akt:ι→Finset I)
  (hh:∀z∈T,178180≤(akt z).card)(U:ι→ Submodule k (Polynomial k))
  {d:ℕ}(hr:∀z∈T,Module.finrank k (U z)≤d+1)
  (hd:∀z∈T, ∀f∈U z,f.natDegree≤136864):
  ∃i:I, ∃s:Finset ι,s⊆T∧20*T.card≤127*s.card ∧
   (∀z∈s,i∈akt z) ∧
   (∀z∈s,Module.finrank k (rU6 (U z) (aSW i))≤d):=by
 classical
 let G (z:ι) (i:I):=i∈akt z∧Module.finrank k (rU6 (U z) (aSW i))≤d
 have many:∀z∈T,41316≤((univ:Finset I).bipartiteAbove G z).card:=by
  intro z hz
  have mass:=hh z hz
  by_cases h0:U z= ⊥
  · have sub:akt z⊆(univ:Finset I).bipartiteAbove G z:=by
     intro i hi
     refine mem_filter.mpr ⟨mem_univ _,hi, ?_⟩
     rw[h0,rU6,bot_inf_eq,finrank_bot]
     exact Nat.zero_le d
    exact le_trans (by omega:41316≤(akt z).card) (card_le_card sub)
  obtain⟨f,hf,hne⟩:=Submodule.exists_mem_ne_zero_of_ne_bot h0
  have:Module.Finite k (U z):=rVc (hd z hz)
  let bad:=(akt z).filter fun i=>f.eval (aSW i)=0
  have hb:bad.card≤136864:=by
   rw[←card_image_of_injective bad hinj]
   refine le_trans (Polynomial.card_le_degree_of_subset_roots (p:=f) ?_) (hd z hz f hf)
   intro x hx
   obtain⟨i,hi,rfl⟩:=mem_image.mp hx
   exact(Polynomial.mem_roots hne).mpr (mem_filter.mp hi).2
  have sub:((akt z).filter fun i=> ¬ f.eval (aSW i)=0) ⊆
    (univ:Finset I).bipartiteAbove G z:=by
   intro i hi
   obtain⟨hmem,hnot⟩:=mem_filter.mp hi
   refine mem_filter.mpr ⟨mem_univ _,hmem, ?_⟩
   have strict:rU6 (U z) (aSW i)<U z:=by
    refine lt_of_le_not_ge inf_le_left ?_
    intro he
    exact hnot (LinearMap.mem_ker.mp (he hf).2)
   exact Nat.le_of_lt_succ ((Submodule.finrank_lt_finrank_of_lt strict).trans_le (hr z hz))
  apply le_trans _ (card_le_card sub)
  have he:=Finset.card_filter_add_card_filter_not (s:=akt z) (fun i=>f.eval (aSW i)=0)
  unfold bad at hb
  omega
 have hn:(univ:Finset I).Nonempty:=by
  rw[←card_pos,card_univ,hc]
  decide
 obtain⟨i,_,hmax⟩:=exists_max_image univ (fun i=>(T.bipartiteBelow G i).card) hn
 have hcount:=Finset.card_mul_le_card_mul G many hmax
 rw[card_univ,hc] at hcount
 refine⟨i,T.bipartiteBelow G i,filter_subset _ _, ?_, ?_, ?_⟩
 · omega
 · exact fun z hz=>(mem_filter.mp hz).2.1
 · exact fun z hz=>(mem_filter.mp hz).2.2
theorem pve(aSW:I→k)(hinj:Function.Injective aSW)
  (hc:Fintype.card I=262144)(T:Finset ι)(akt:ι→Finset I)
  (hh:∀z∈T,178180≤(akt z).card)(U:ι→ Submodule k (Polynomial k))
  (hr:∀z∈T,Module.finrank k (U z)≤2)
  (hd:∀z∈T, ∀f∈U z,f.natDegree≤136864):
  ∃i j:I, ∃s:Finset ι,s⊆T∧400*T.card≤16129*s.card ∧
   (∀z∈s,i∈akt z∧j∈akt z) ∧
   (∀z∈s, ∀f∈U z,f.eval (aSW i)=0→f.eval (aSW j)=0→f=0):=by
 obtain⟨i,t,ht,ct,hi,hr'⟩:=rVi (d:=1) aSW hinj hc T akt hh U hr hd
 let V:=fun z=>rU6 (U z) (aSW i)
 have hd':∀z∈t, ∀f∈V z,f.natDegree≤136864:=
  fun z hz f hf=>hd z (ht hz) f hf.1
 obtain⟨j,s,hs,cs,hj,hr''⟩:=rVi (d:=0) aSW hinj hc t akt
  (fun z hz=>hh z (ht hz)) V hr' hd'
 refine⟨i,j,s,hs.trans ht,by omega,fun z hz=>⟨hi z (hs hz),hj z hz⟩,?_⟩
 intro z hz f hf hfi hfj
 have:Module.Finite k (rU6 (V z) (aSW j)):=
  rVc (D:=136864) (fun g hg=>hd' z (hs hz) g hg.1)
 have hzero:rU6 (V z) (aSW j)= ⊥ :=
  Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero (hr'' z hz))
 have hmem:f∈rU6 (V z) (aSW j):=
  ⟨⟨hf,LinearMap.mem_ker.mpr hfi⟩,LinearMap.mem_ker.mpr hfj⟩
 rwa[hzero,Submodule.mem_bot] at hmem
end a6D
section
/-!
A bidegree Bézout bound for evaluations at points with distinct first coordinates.
We compare the rank of evaluation on a rectangle of monomials with the rank
of the multiples of the two equations inside that rectangle.
-/
noncomputable section
namespace aaa
open MvPolynomial Module
namespace rUW
abbrev Poly(k:Type*) [Field k]:=MvPolynomial (Fin 2) k
def indices(a b:ℕ):Set (Fin 2 →₀ ℕ):={m | m 0≤a∧m 1≤b}
def rVd(a b:ℕ):indices a b ≃ Fin (a+1)×Fin (b+1) where
 toFun m:=(⟨m.val 0,Nat.lt_succ_of_le m.property.1⟩,⟨m.val 1,Nat.lt_succ_of_le m.property.2⟩)
 invFun ij:=⟨Finsupp.equivFunOnFinite.symm ![ij.1.val,ij.2.val],by
  simpa[indices] using And.intro (Nat.le_of_lt_succ ij.1.isLt) (Nat.le_of_lt_succ ij.2.isLt)⟩
 left_inv m:=by
  apply Subtype.ext
  ext i
  fin_cases i<;>simp
 right_inv ij:=by
  ext<;>simp
instance rVe (a b:ℕ):Fintype (indices a b):=
 Fintype.ofEquiv _ (rVd a b).symm
variable{k ι:Type*} [Field k]
def fuK(k:Type*)[Field k](a b:ℕ):Submodule k (Poly k):=
 restrictSupport k (indices a b)
instance rVr (a b:ℕ):Module.Finite k (fuK k a b):=
 Module.Finite.of_basis (basisRestrictSupport k (indices a b))
theorem rU9(a b:ℕ):finrank k (fuK k a b)=(a+1)*(b+1):=by
 rw[fuK,Module.finrank_eq_card_basis (basisRestrictSupport k (indices a b)),
  Fintype.card_congr (rVd a b)]
 simp
theorem nq3{a b:ℕ}{F:Poly k}:
  F∈fuK k a b↔F.degreeOf 0≤a∧F.degreeOf 1≤b:=by
 rw[fuK,mem_restrictSupport_iff,degreeOf_le_iff,degreeOf_le_iff]
 exact⟨fun h=>⟨fun _ hm=>(h hm).1,fun _ hm=>(h hm).2⟩,
  fun h _ hm=>⟨h.1 _ hm,h.2 _ hm⟩⟩
def times(F:Poly k){a b:ℕ}(ha:F.degreeOf 0≤a)(hb:F.degreeOf 1≤b)
  (c d:ℕ):fuK k c d →ₗ[k] fuK k (a+c) (b+d):=
 ((LinearMap.mulLeft k F).comp (fuK k c d).subtype).codRestrict _ (fun P=>
  nq3.mpr ⟨(degreeOf_mul_le 0 F P.val).trans (Nat.add_le_add ha (nq3.mp P.property).1),
   (degreeOf_mul_le 1 F P.val).trans (Nat.add_le_add hb (nq3.mp P.property).2)⟩)
def evalMap(T:Finset ι)(J:ι→Fin 2→k)(a b:ℕ):
  fuK k a b →ₗ[k] (T→k):=
 LinearMap.pi fun i=>(aeval (J i.val)).toLinearMap.comp (fuK k a b).subtype
theorem rVa{T:Finset ι}{J:ι→Fin 2→k}{a b:ℕ}
  (P:fuK k a b)(i:T):
  evalMap T J a b P i=eval (J i.val) P.val:=by
 change aeval (J i.val) P.val=_
 rw[aeval_eq_eval]
theorem eval_surjective{T:Finset ι}{J:ι→Fin 2→k}
  (hinj:Set.InjOn (fun i=>J i 0) (↑T:Set ι))
  {a b:ℕ}(ha:T.card≤a)(hb:T.card≤b):
  Function.Surjective (evalMap T J a b):=by
 classical
 let ξ:T→k:=fun i=>J i.val 0
 have hξ:Function.Injective ξ:=by
  intro i j hij
  exact Subtype.ext (hinj i.property j.property hij)
 let L:T→T→ Poly k:=fun i j=>C ((ξ i-ξ j)⁻¹)*(MvPolynomial.X 0-C (ξ j))
 let P:T→ Poly k:=fun i=> ∏j∈Finset.univ.erase i,L i j
 have deg (i:T) (r:Fin 2):(P i).degreeOf r≤T.card:=by
  refine(degreeOf_prod_le r (Finset.univ.erase i) (L i)).trans ?_
  calc
   _≤ ∑_j∈Finset.univ.erase i,1:=by
    apply Finset.sum_le_sum
    intro j _
    refine(degreeOf_mul_le r _ _).trans ?_
    rw[degreeOf_C,zero_add]
    refine(degreeOf_sub_le r _ _).trans ?_
    simp[degreeOf_C,degreeOf_X]
    split<;>decide
   _≤T.card:=by simp[Finset.card_erase_of_mem]
 have at_self (i:T):eval (J i.val) (P i)=1:=by
  unfold P
  rw[map_prod]
  refine Finset.prod_eq_one ?_
  intro j hj
  have ne:=sub_ne_zero.mpr (hξ.ne (Finset.ne_of_mem_erase hj).symm)
  simp only[L,map_mul,map_sub,eval_C,eval_X]
  exact inv_mul_cancel₀ ne
 have at_other (i j:T) (h:i≠j):eval (J j.val) (P i)=0:=by
  unfold P
  rw[map_prod]
  refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h.symm,Finset.mem_univ j⟩) ?_
  simp[L,ξ]
 intro w
 refine⟨⟨∑i,C (w i)*P i, ?_⟩, ?_⟩
 · apply Submodule.sum_mem
   intro i _
   exact nq3.mpr ⟨(degreeOf_C_mul_le _ _ _).trans ((deg i 0).trans ha),
    (degreeOf_C_mul_le _ _ _).trans ((deg i 1).trans hb)⟩
 · funext j
   rw[rVa]
   simp only[map_sum,map_mul,eval_C]
   rw[Finset.sum_eq_single j]
   · rw[at_self,mul_one]
   · intro i _ hij
     rw[at_other i j hij,mul_zero]
   · simp
def adG(F:Poly k){c d A B:ℕ}
  (ha:F.degreeOf 0+c≤A)(hb:F.degreeOf 1+d≤B):
  fuK k c d →ₗ[k] fuK k A B:=
 ((LinearMap.mulLeft k F).comp (fuK k c d).subtype).codRestrict _ (fun P=>
  nq3.mpr ⟨(degreeOf_mul_le 0 F P.val).trans
   ((Nat.add_le_add_left (nq3.mp P.property).1 _).trans ha),
   (degreeOf_mul_le 1 F P.val).trans
   ((Nat.add_le_add_left (nq3.mp P.property).2 _).trans hb)⟩)
theorem rU3{F W:Poly k}(hF:F≠0){t:ℕ}
  (h:F*W∈fuK k (F.degreeOf 0+t) (F.degreeOf 1+t)):
  W∈fuK k t t:=by
 by_cases hw:W=0
 · rw[hw]
   exact Submodule.zero_mem _
 rw[nq3,degreeOf_mul_eq hF hw,degreeOf_mul_eq hF hw] at h
 exact nq3.mpr ⟨Nat.le_of_add_le_add_left h.1,Nat.le_of_add_le_add_left h.2⟩
theorem count{U V W D:Type*}
  [AddCommGroup U][AddCommGroup V][AddCommGroup W][AddCommGroup D]
  [Module k U][Module k V][Module k W][Module k D]
  [Module.Finite k U][Module.Finite k V][Module.Finite k W]
  (ψ:U →ₗ[k] V)(φ:V →ₗ[k] W)(ε:W →ₗ[k] D)
  (hψ:LinearMap.ker φ≤LinearMap.range ψ)
  (hφ:LinearMap.range φ≤LinearMap.ker ε)
  (hε:Function.Surjective ε):
  finrank k D+finrank k V≤finrank k W+finrank k U:=by
 have h₁:=(Submodule.finrank_mono hψ).trans ψ.finrank_range_le
 have h₂:=Submodule.finrank_mono hφ
 have h₃:=φ.finrank_range_add_finrank_ker
 have h₄:=ε.finrank_range_add_finrank_ker
 rw[LinearMap.range_eq_top.mpr hε,finrank_top] at h₄
 omega
theorem arith(a b c d t:ℕ)
  (h:t+((c+t+1)*(d+t+1)+(a+t+1)*(b+t+1)) ≤
   (a+c+t+1)*(b+d+t+1)+(t+1)*(t+1)):
  t≤a*d+b*c:=by
 rw[show(a+c+t+1)*(b+d+t+1)+(t+1)*(t+1) =
  a*d+b*c+((c+t+1)*(d+t+1)+(a+t+1)*(b+t+1)) by ring] at h
 exact Nat.le_of_add_le_add_right h
theorem dXF{F G:Poly k}{T:Finset ι}{J:ι→Fin 2→k}
  (hF:F≠0)(hcop:IsRelPrime F G)
  (hinj:Set.InjOn (fun i=>J i 0) (↑T:Set ι))
  (hf:∀i∈T,eval (J i) F=0)(hg:∀i∈T,eval (J i) G=0):
  T.card≤F.degreeOf 0*G.degreeOf 1+F.degreeOf 1*G.degreeOf 0:=by
 let a:=F.degreeOf 0
 let b:=F.degreeOf 1
 let c:=G.degreeOf 0
 let d:=G.degreeOf 1
 let t:=T.card
 let ψ:fuK k t t →ₗ[k] fuK k (c+t) (d+t)×fuK k (a+t) (b+t):=
  (times G le_rfl le_rfl t t).prod (times F le_rfl le_rfl t t)
 let f:fuK k (c+t) (d+t) →ₗ[k] fuK k (a+c+t) (b+d+t):=
  adG F (by dsimp[a];omega) (by dsimp[b];omega)
 let g:fuK k (a+t) (b+t) →ₗ[k] fuK k (a+c+t) (b+d+t):=
  adG G (by dsimp[c];omega) (by dsimp[d];omega)
 let φ:(fuK k (c+t) (d+t)×fuK k (a+t) (b+t)) →ₗ[k] fuK k (a+c+t) (b+d+t):=
  f.comp (LinearMap.fst k _ _)-g.comp (LinearMap.snd k _ _)
 let ε:=evalMap T J (a+c+t) (b+d+t)
 have hφ:LinearMap.range φ≤LinearMap.ker ε:=by
  rintro _ ⟨⟨U,V⟩,rfl⟩
  rw[LinearMap.mem_ker]
  funext i
  unfold ε
  rw[rVa]
  change eval (J i.val) (F*U.val-G*V.val)=0
  rw[map_sub,map_mul,map_mul,hf _ i.property,hg _ i.property,zero_mul,zero_mul,sub_zero]
 have hψ:LinearMap.ker φ≤LinearMap.range ψ:=by
  rintro ⟨U,V⟩ h
  rw[LinearMap.mem_ker] at h
  have eq:F*U.val=G*V.val:=by
   apply sub_eq_zero.mp
   exact congrArg Subtype.val h
  obtain⟨W,hW⟩:=hcop.dvd_of_dvd_mul_left (show F∣G*V.val from ⟨U.val,eq.symm⟩)
  have hw:W∈fuK k t t:=rU3 hF (by rw[←hW];exact V.property)
  refine⟨⟨W,hw⟩,Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
  · change G*W=U.val
    apply mul_left_cancel₀ hF
    rw[eq,hW,mul_left_comm F G]
  · exact hW.symm
 have hε:Function.Surjective ε:=eval_surjective hinj (by unfold t;omega) (by unfold t;omega)
 have h:=count ψ φ ε hψ hφ hε
 rw[finrank_pi,Fintype.card_coe,finrank_prod,rU9,rU9,rU9,rU9] at h
 exact arith a b c d t h
end rUW
variable{k ι:Type*} [Field k]{F G:MvPolynomial (Fin 2) k}
  {a b c d:ℕ}{T:Finset ι}{J:ι→Fin 2→k}
/-- At most `a*d+b*c` points with distinct first coordinates can be common zeros
of relatively prime polynomials of bidegrees bounded by `(a,b)` and `(c,d)`. -/
theorem rU1(hF:F≠0)(_hG:G≠0)(hcop:IsRelPrime F G)
  (ha:F.degreeOf 0≤a)(hb:F.degreeOf 1≤b)
  (hc:G.degreeOf 0≤c)(hd:G.degreeOf 1≤d)
  (hinj:Set.InjOn (fun i=>J i 0) (↑T:Set ι))
  (hf:∀i∈T,eval (J i) F=0)(hg:∀i∈T,eval (J i) G=0):
  T.card≤a*d+b*c:=
 (rUW.dXF hF hcop hinj hf hg).trans
  (Nat.add_le_add (Nat.mul_le_mul ha hd) (Nat.mul_le_mul hb hc))
/-- The same estimate expressed by excluding a common prime divisor. -/
theorem rU2(hF:F≠0)(hG:G≠0)
  (hcop:∀P,Prime P→ P∣F→ P∣G→False)
  (ha:F.degreeOf 0≤a)(hb:F.degreeOf 1≤b)
  (hc:G.degreeOf 0≤c)(hd:G.degreeOf 1≤d)
  (hinj:Set.InjOn (fun i=>J i 0) (↑T:Set ι))
  (hf:∀i∈T,eval (J i) F=0)(hg:∀i∈T,eval (J i) G=0):
  T.card≤a*d+b*c:=
 rU1 hF hG ((UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors hF).mpr
  (fun P hP hQ hp=>hcop P hp hP hQ)) ha hb hc hd hinj hf hg
end aaa
end
end
namespace aaa
open MvPolynomial Finset
open scoped Classical
section
namespace rUX
variable{k ι I:Type*} [Field k][Fintype I]
/-- Discard indices that vanish on a whole set and find a dense remaining row. -/
theorem dense(S:Finset ι)(R:ι→I→ Prop)(bad:I→ Prop)
  (hn:Fintype.card I=262144)
  (hp:∀x∈S, ∀y∈S,x≠y →
   (univ.filter fun i=>R x i∧R y i).card≤136864)
  (hh:∀x∈S,178180≤(univ.filter fun i=>R x i).card)
  (hb:∀i,bad i→ ∀x∈S,R x i)
  (hs:1<S.card):
  ∃i, ¬ bad i∧20*S.card≤61*(S.filter fun x=>R x i).card:=by
 obtain⟨x,hx,y,hy,hxy⟩:=one_lt_card.mp hs
 have he:(univ.filter bad).card≤136864:=by
  refine le_trans (card_le_card ?_) (hp x hx y hy hxy)
  exact fun i hi=>mem_filter.mpr ⟨mem_univ _,
   hb i (mem_filter.mp hi).2 x hx,hb i (mem_filter.mp hi).2 y hy⟩
 let f (i:I):=(S.filter fun x=>R x i).card
 have lower:S.card*178180≤ ∑i,f i:=by
  calc
   S.card*178180= ∑_x∈S,(178180:ℕ):=by rw[sum_const,smul_eq_mul]
   _≤ ∑x∈S,(univ.filter fun i=>R x i).card:=sum_le_sum hh
   _= ∑i,f i:=by simp only[f,card_filter];rw[sum_comm]
 by_contra! h
 have upper (i:I):61*f i≤20*S.card+(if bad i then 41*S.card else 0):=by
  by_cases hi:bad i
  · rw[if_pos hi]
    have hle:f i≤S.card:=card_filter_le _ _
    omega
  · rw[if_neg hi,add_zero]
    exact(h i hi).le
 have cost:61*(∑i,f i)≤262144*(20*S.card)+136864*(41*S.card):=by
  rw[mul_sum]
  refine(sum_le_sum (s:=univ) (fun i _=>upper i)).trans ?_
  rw[sum_add_distrib,←sum_filter,sum_const,sum_const,card_univ,hn,smul_eq_mul,smul_eq_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ he) _
 omega
/-- Every prime polynomial spends a positive unit of the bidegree budget. -/
theorem positive{P:MvPolynomial (Fin 2) k}{A B:ℕ}
  (hA:1≤A)(hB:1≤B)(hp:Prime P):
  1≤P.degreeOf 0*B+P.degreeOf 1*A:=by
 have nz:P.vars.Nonempty:=by
  by_contra hn
  have he:P=C (P.coeff 0):=vars_eq_empty_iff_eq_C.mp (not_nonempty_iff_eq_empty.mp hn)
  have h0:P.coeff 0≠0:=by
   intro h
   exact hp.ne_zero (he.trans (by rw[h,map_zero]))
  exact hp.not_unit (he.symm ▸ (isUnit_iff_ne_zero.mpr h0).map C)
 obtain⟨i,hi⟩:=nz
 have hd:0<P.degreeOf i:=Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hi)
 fin_cases i
 · exact le_trans (Nat.mul_pos hd hB) (Nat.le_add_right ..)
 · exact le_trans (Nat.mul_pos hd hA) (Nat.le_add_left ..)
end rUX
end
section
namespace rUX
variable{k ι I:Type*} [Field k][Fintype I]
def Bezout(k ι:Type*)[Field k]:Prop:=
 ∀{F G:MvPolynomial (Fin 2) k} {a b c d:ℕ} {T:Finset ι} {J:ι→Fin 2→k},
  F≠0→G≠0→(∀P,Prime P→ P∣F→ P∣G→False) →
  F.degreeOf 0≤a→F.degreeOf 1≤b→G.degreeOf 0≤c→G.degreeOf 1≤d →
  Set.InjOn (fun i=>J i 0) (↑T:Set ι) →
  (∀i∈T,eval (J i) F=0)→(∀i∈T,eval (J i) G=0) →
  T.card≤a*d+b*c
variable(T:Finset ι)(J:ι→Fin 2→k)(H:I→MvPolynomial (Fin 2) k)
  {A B:ℕ}(hA:1≤A)(hB:1≤B)
  (hn:Fintype.card I=262144)
  (hinj:Set.InjOn (fun x=>J x 0) (↑T:Set ι))
  (hdeg:∀i,degreeOf 0 (H i)≤A∧degreeOf 1 (H i)≤B)
  (hpair:∀x∈T, ∀y∈T,x≠y →
   (univ.filter fun i=>eval (J x) (H i)=0∧eval (J y) (H i)=0).card≤136864)
  (hhit:∀x∈T,178180≤(univ.filter fun i=>eval (J x) (H i)=0).card)
include hA hB hn hinj hdeg hpair hhit
/-- For a prime curve, select an equation not containing it and apply Bézout. -/
theorem apr(bez:Bezout k ι){P:MvPolynomial (Fin 2) k}(hp:Prime P)
  {S:Finset ι}(hs:S⊆T)(hz:∀x∈S,eval (J x) P=0):
  20*S.card≤61*(P.degreeOf 0*B+P.degreeOf 1*A):=by
 by_cases h:1<S.card
 · obtain⟨i,hi,hm⟩:=dense S (fun x i=>eval (J x) (H i)=0) (fun i=>P∣H i)
    hn (fun x hx y hy=>hpair x (hs hx) y (hs hy)) (fun x hx=>hhit x (hs hx))
    (fun i hd x hx=>by
     have hq:=map_dvd (eval (J x)) hd
     rw[hz x hx,zero_dvd_iff] at hq
     exact hq) h
   let U:=S.filter fun x=>eval (J x) (H i)=0
   have hU:U⊆S:=filter_subset _ _
   have hg:H i≠0:=by
    intro e
    exact hi (e.symm ▸ dvd_zero P)
   have hc (Q:MvPolynomial (Fin 2) k) (hq:Prime Q) (h1:Q∣P) (h2:Q∣H i):False:=
    hi ((hq.irreducible.dvd_symm hp.irreducible h1).trans h2)
   have hb:U.card≤P.degreeOf 0*B+P.degreeOf 1*A:=
    bez (T:=U) (J:=J) hp.ne_zero hg hc le_rfl le_rfl (hdeg i).1 (hdeg i).2
     (hinj.mono (show(↑U:Set ι) ⊆ ↑T from fun _ hu=>hs (hU hu)))
     (fun x hx=>hz x (hU hx)) (fun _ hx=>(mem_filter.mp hx).2)
   exact hm.trans (Nat.mul_le_mul_left 61 hb)
 have hp':=positive hA hB hp
 omega
/-- Factor a nonzero equation and pay separately for its prime components. -/
theorem rVh(bez:Bezout k ι)(F:MvPolynomial (Fin 2) k)(hf:F≠0):
  20*(T.filter fun x=>eval (J x) F=0).card ≤
   61*(F.degreeOf 0*B+F.degreeOf 1*A):=by
 induction F using UniqueFactorizationMonoid.induction_on_prime with
 | h₁=>exact(hf rfl).elim
 | h₂ u hu=>
  have he:(T.filter fun x=>eval (J x) u=0)= ∅ :=
   eq_empty_of_forall_notMem fun x hx=>(hu.map (eval (J x))).ne_zero (mem_filter.mp hx).2
  rw[he,card_empty,mul_zero]
  exact Nat.zero_le _
 | h₃ f p hf' hp ih=>
  let U:=T.filter fun x=>eval (J x) p=0
  let V:=T.filter fun x=>eval (J x) f=0
  have hu:20*U.card≤61*(p.degreeOf 0*B+p.degreeOf 1*A):=
   apr T J H hA hB hn hinj hdeg hpair hhit bez hp (filter_subset _ _)
    (fun _ hx=>(mem_filter.mp hx).2)
  have hv:20*V.card≤61*(f.degreeOf 0*B+f.degreeOf 1*A):=ih hf'
  have sub:(T.filter fun x=>eval (J x) (p*f)=0)⊆U ∪ V:=by
   intro x hx
   obtain⟨hx,hz⟩:=mem_filter.mp hx
   rw[map_mul,mul_eq_zero] at hz
   exact mem_union.mpr (hz.imp (fun h=>mem_filter.mpr ⟨hx,h⟩) (fun h=>mem_filter.mpr ⟨hx,h⟩))
  have hc:=(card_le_card sub).trans (card_union_le U V)
  rw[degreeOf_mul_eq hp.ne_zero hf',degreeOf_mul_eq hp.ne_zero hf',add_mul,add_mul]
  omega
theorem bound(bez:Bezout k ι):400*T.card≤7442*A*B:=by
 by_cases h:1<T.card
 · obtain⟨i,hi,hm⟩:=dense T (fun x i=>eval (J x) (H i)=0) (fun i=>H i=0)
    hn hpair hhit (fun i he x _=>by rw[he,map_zero]) h
   have ht:=rVh T J H hA hB hn hinj hdeg hpair hhit bez (H i) hi
   have h0:=Nat.mul_le_mul_right B (hdeg i).1
   have h1:=Nat.mul_le_mul_right A (hdeg i).2
   rw[Nat.mul_comm B A] at h1
   rw[Nat.mul_assoc 7442]
   omega
 have hp:1≤A*B:=Nat.mul_pos hA hB
 rw[Nat.mul_assoc 7442]
 omega
end rUX
end
section
/-- An incidence bound for a bivariate family with bounded pairwise overlap. -/
theorem puV{k ι I:Type*} [Field k][Fintype I]
  (T:Finset ι)(J:ι→Fin 2→k)(H:I→MvPolynomial (Fin 2) k)
  {A B:ℕ}(hA:1≤A)(hB:1≤B)
  (hn:Fintype.card I=262144)
  (hinj:Set.InjOn (fun x=>J x 0) (↑T:Set ι))
  (hdeg:∀i,degreeOf 0 (H i)≤A∧degreeOf 1 (H i)≤B)
  (hpair:∀x∈T, ∀y∈T,x≠y →
   (univ.filter fun i=>eval (J x) (H i)=0∧eval (J y) (H i)=0).card≤136864)
  (hhit:∀x∈T,178180≤(univ.filter fun i=>eval (J x) (H i)=0).card):
  400*T.card≤7442*A*B:=by
 apply rUX.bound T J H hA hB hn hinj hdeg hpair hhit
 intro F G a b c d U K
 exact rU2 (F:=F) (G:=G) (a:=a) (b:=b) (c:=c) (d:=d) (T:=U) (J:=K)
end
end aaa
section
section
noncomputable section
namespace a6D.puU
open Finset MvPolynomial
open scoped Classical Polynomial
variable{k E I ι:Type} [Field k][Field E][Algebra k E]
variable{n:ℕ}
local notation "Bi" => MvPolynomial (Fin 2)
local notation "atSeed" => MvPolynomial.eval
def unpack(k:Type)[Field k](n:ℕ):(Fin n→k) →ₗ[k] Polynomial k:=
 (Polynomial.degreeLT k n).subtype.comp (Polynomial.degreeLTEquiv k n).symm.toLinearMap
theorem rVA:Function.Injective (unpack k n):=by
 intro x y h
 apply(Polynomial.degreeLTEquiv k n).symm.injective
 exact Subtype.ext h
theorem rVB(y:Fin n→k):unpack k n y∈Polynomial.degreeLT k n:=
 ((Polynomial.degreeLTEquiv k n).symm y).property
theorem rVz{f:Polynomial k}(hf:f∈Polynomial.degreeLT k n):
  unpack k n (Polynomial.degreeLTEquiv k n ⟨f,hf⟩)=f:=by
 simp[unpack]
theorem rU4(T:Polynomial k →ₗ[k] E)(x:Fin n→k):
  ∑v,T (unpack k n (Pi.single v 1))*algebraMap k E (x v)=T (unpack k n x):=by
 have hv:(∑v,x v•(Pi.single v 1:Fin n→k))=x:=by
  ext i
  simp[Finset.sum_apply,Pi.single_apply,apply_ite,mul_ite]
 calc
  _=T (unpack k n (∑v,x v•(Pi.single v 1:Fin n→k))):=by
   rw[map_sum,map_sum]
   exact Finset.sum_congr rfl fun v hv=>by
    rw[map_smul,map_smul,Algebra.smul_def,mul_comm]
  _=T (unpack k n x):=by rw[hv]
def op(j:Polynomial k →ₐ[k] E)(a b c:E):Polynomial k →ₗ[k] E:=
 a•j.toLinearMap+b•(j.toLinearMap.comp Polynomial.derivative) +
  c•(j.toLinearMap.comp (Polynomial.hasseDeriv 2))
theorem rVj(j:Polynomial k →ₐ[k] E)(a b c:E)(f:Polynomial k):
  op j a b c f =
   a*j f+b*j (Polynomial.derivative f)+c*j (Polynomial.hasseDeriv 2 f):=
 rfl
def mult(P Q R:Bi E)(j:Polynomial k →ₐ[k] E)(f:Polynomial k):=
 P*C (j f)+Q*C (j (Polynomial.derivative f))+R*C (j (Polynomial.hasseDeriv 2 f))
theorem rVg(P Q R:Bi E)(j:Polynomial k →ₐ[k] E)(f:Polynomial k)
  {i:Fin 2}{m:ℕ}(p:P.degreeOf i≤ m)(q:Q.degreeOf i≤ m)(r:R.degreeOf i≤ m):
  (mult P Q R j f).degreeOf i≤ m:=
 (degreeOf_add_le _ _ _).trans (max_le
  ((degreeOf_add_le _ _ _).trans (max_le
   ((degreeOf_mul_C_le _ _ _).trans p) ((degreeOf_mul_C_le _ _ _).trans q)))
  ((degreeOf_mul_C_le _ _ _).trans r))
theorem pva[Infinite k](s:Finset ι)(u:ι→Fin 2→k)
  (j:Polynomial k →ₐ[k] E)(P Q R S:Bi E)
  (c r:Bool→k)(f:ι→ Polynomial k)(d:Fin 2→ℕ)
  (hp:∀i,degreeOf i P≤d i)(hq:∀i,degreeOf i Q≤d i)
  (hr:∀i,degreeOf i R≤d i)(hs:∀i,degreeOf i S≤d i)
  (hz:∀z∈s,f z∈Polynomial.degreeLT k n)
  (law:ι→ Polynomial k →ₗ[k] E)
  (he:∀z∈s,law z= op j (atSeed (algebraMap k E ∘ u z) P)
    (atSeed (algebraMap k E ∘ u z) Q) (atSeed (algebraMap k E ∘ u z) R))
  (hl:∀z∈s,law z (f z)= -atSeed (algebraMap k E ∘ u z) S)
  (akt:∀z∈s, ∀i,(f z).eval (c i)=r i)
  (uniq:∀z∈s, ∀p∈Polynomial.degreeLT k n,law z p=0 →
   (∀i,p.eval (c i)=0)→p=0):
  ∃D:Bi k, ∃A:Fin n→Bi k,
   (∀i,D.degreeOf i≤n*d i) ∧
   (∀v i,(A v).degreeOf i≤n*d i) ∧
   (∀z∈s,atSeed (u z) D≠0) ∧
   ∀z∈s, ∀t:k, ∑v:Fin n,atSeed (u z) (A v)*t^v.val =
    (f z).eval t*atSeed (u z) D:=by
 let x (z:ι):Fin n→k:=
  if h:f z∈Polynomial.degreeLT k n then Polynomial.degreeLTEquiv k n ⟨f z,h⟩ else 0
 have hx (z) (h:z∈s):unpack k n (x z)=f z:=by
  simp only[x,dif_pos (hz z h),rVz]
 let M (v:Fin n):Option Bool→Bi E
  | none=>mult P Q R j (unpack k n (Pi.single v 1))
  | some i=>C (algebraMap k E ((c i)^v.val))
 let rhs:Option Bool→Bi E
  | none=> -S
  | some i=>C (algebraMap k E (r i))
 have hM (v w i):degreeOf i (M v w)≤d i:=by
  cases w with
  | none=>exact rVg _ _ _ _ _ (hp i) (hq i) (hr i)
  | some t=>simp only[M,degreeOf_C,Nat.zero_le]
 have hrhs (w i):degreeOf i (rhs w)≤d i:=by
  cases w<;>simp[rhs,hs i]
 have equations (z) (hw:z∈s) (y:Fin n→k):
   (∀w:Option Bool, ∑v,atSeed (algebraMap k E ∘ u z) (M v w)*algebraMap k E (y v) =
    atSeed (algebraMap k E ∘ u z) (rhs w))↔
   law z (unpack k n y)= -atSeed (algebraMap k E ∘ u z) S ∧
    ∀i,(unpack k n y).eval (c i)=r i:=by
  have hnone:
    ∑v,atSeed (algebraMap k E ∘ u z) (M v none)*algebraMap k E (y v) =
     law z (unpack k n y):=by
   rw[←rU4 (law z) y]
   apply Finset.sum_congr rfl
   intro v hv
   rw[he z hw]
   simp only[M,mult,map_add,map_mul,eval_C,rVj]
  have hsome (i):
    ∑v,atSeed (algebraMap k E ∘ u z) (M v (some i))*algebraMap k E (y v) =
     algebraMap k E ((unpack k n y).eval (c i)):=by
   rw[Polynomial.eval_eq_sum_degreeLTEquiv (rVB y),map_sum]
   have hd:Polynomial.degreeLTEquiv k n ⟨unpack k n y,rVB y⟩=y:=
    (Polynomial.degreeLTEquiv k n).apply_symm_apply _
   rw[hd]
   exact Finset.sum_congr rfl fun v hv=>by simp[M,mul_comm]
  constructor
  · intro hall
    refine⟨?_,fun i=> ?_⟩
    · simpa only[hnone,rhs,map_neg] using hall none
    · apply(algebraMap k E).injective
      simpa only[hsome,rhs,eval_C] using hall (some i)
  · rintro ⟨h1,h2⟩ (_ | i)
    · rw[hnone,h1];simp[rhs]
    · rw[hsome,h2];simp[rhs]
 have sol (z) (hw:z∈s):=(equations z hw (x z)).mpr (by
  rw[hx z hw];exact⟨hl z hw,akt z hw⟩)
 obtain⟨D,A,hD,hA,hne,hpoint⟩:=rUY.over s u M rhs x d hM hrhs sol
  (by
   intro z hw y h
   obtain⟨h1,h2⟩:=(equations z hw y).mp h
   apply rVA
   rw[hx z hw]
   apply sub_eq_zero.mp
   refine uniq z hw _ ((Polynomial.degreeLT k n).sub_mem (rVB _) (hz _ hw)) ?_ ?_
   · rw[map_sub,h1,hl z hw,sub_self]
   · intro i
     rw[Polynomial.eval_sub,h2,akt z hw,sub_self])
 refine⟨D,A,by simpa using hD,by simpa using hA,hne,?_⟩
 intro z hw t
 rw[Polynomial.eval_eq_sum_degreeLTEquiv (hz z hw),Finset.sum_mul]
 exact sum_congr rfl fun v hv=>by
  rw[hpoint z hw v]
  simp only[x,dif_pos (hz z hw)]
  ring
theorem rVn{a b:ℕ}(hab:a+11*b≤42):max 1 a*max 1 b≤42:=by
 have:b≤3:=by omega
 interval_cases b<;>norm_num<;>omega
variable[Fintype I]
theorem ayl(f:ι→ Polynomial k)(aSW word:I→k)
  (hg:Function.Injective aSW){z w:ι}
  (hd:(f z).natDegree≤136864)(hd':(f w).natDegree≤136864)
  (hn:f z≠f w):
  (univ.filter (fun i=>(f z).eval (aSW i)=word i ∧
   (f w).eval (aSW i)=word i)).card≤136864:=by
 let S:=univ.filter fun i=>(f z).eval (aSW i)=word i∧(f w).eval (aSW i)=word i
 have hs:(S.image aSW).val⊆(f z-f w).roots:=by
  intro x hx
  obtain⟨i,hi,rfl⟩:=mem_image.mp (show x∈S.image aSW from hx)
  obtain⟨_,h₀,h₁⟩:=mem_filter.mp hi
  rw[Polynomial.mem_roots (sub_ne_zero.mpr hn),Polynomial.IsRoot.def,
   Polynomial.eval_sub,h₀,h₁,sub_self]
 change S.card≤_
 rw[←card_image_of_injective _ hg]
 exact(Polynomial.card_le_degree_of_subset_roots hs).trans
  ((Polynomial.natDegree_sub_le _ _).trans (max_le hd hd'))
theorem sparse(t:Finset ι)(u:ι→Fin 2→k)
  (f:ι→ Polynomial k)(aSW word:I→k)
  (D:Bi k)(A:Fin 136865→Bi k)
  (hinj:Function.Injective aSW)(hc:Fintype.card I=262144)
  (hU:Set.InjOn (fun z=>u z 0) (↑t:Set ι))
  (hf:Set.InjOn f (↑t:Set ι))
  (hd:∀z∈t,(f z).natDegree≤136864)
  (hh:∀z∈t,178180≤(univ.filter fun i=>(f z).eval (aSW i)=word i).card)
  (a b:ℕ)(hab:a+11*b≤42)
  (hD:∀i,D.degreeOf i≤136865 * ![a,b] i)
  (hA:∀v i,(A v).degreeOf i≤136865 * ![a,b] i)
  (hne:∀z∈t,atSeed (u z) D≠0)
  (hsum:∀z∈t, ∀x:k, ∑v:Fin 136865,atSeed (u z) (A v)*x^v.val =
    (f z).eval x*atSeed (u z) D):
  400*t.card≤7442*136865*136865*42:=by
 let H:=fun i=>(∑v:Fin 136865,A v*C (aSW i^v.val))-D*C (word i)
 have hdeg (i:I) (j:Fin 2):degreeOf j (H i)≤136865*max 1 (![a,b] j):=by
  apply le_trans _ (Nat.mul_le_mul_left 136865 (le_max_right 1 _))
  apply(degreeOf_sub_le j _ _).trans
  refine max_le ((degreeOf_sum_le _ _ _).trans (Finset.sup_le ?_))
   ((degreeOf_mul_C_le _ _ _).trans (hD _))
  exact fun v _=>(degreeOf_mul_C_le _ _ _).trans (hA v _)
 have he (z) (hz:z∈t) (i:I):
   atSeed (u z) (H i)=0↔(f z).eval (aSW i)=word i:=by
  simp only[H,map_sub,map_sum,map_mul,eval_C,hsum z hz,sub_eq_zero]
  rw[mul_comm (atSeed (u z) D),mul_left_inj' (hne z hz)]
 have hbase:=aaa.puV t u H (A:=136865*max 1 a) (B:=136865*max 1 b)
  (by have:=le_max_left 1 a;omega) (by have:=le_max_left 1 b;omega)
  hc hU (fun i=>⟨hdeg i 0,hdeg i 1⟩)
  (by
   intro z hz w hw hzw
   have hwz:f z≠f w:=fun h=>hzw (hf hz hw h)
   simpa only[he z hz,he w hw] using ayl f aSW word hinj (hd z hz) (hd w hw) hwz)
  (fun z hz=>by simpa only[he z hz] using hh z hz)
 refine hbase.trans ?_
 calc
  _=7442*136865*136865*(max 1 a*max 1 b):=by ring
  _≤_:=Nat.mul_le_mul_left _ (rVn hab)
theorem amB[Infinite k][CharP k 2130706433]
  (aSW word:I→k)(hinj:Function.Injective aSW)(hc:Fintype.card I=262144)
  (T:Finset ι)(u:ι→Fin 2→k)(f:ι→ Polynomial k)
  (hU:Set.InjOn (fun z=>u z 0) (↑T:Set ι))
  (hf:Set.InjOn f (↑T:Set ι))
  (hd:∀z∈T,(f z).natDegree≤136864)
  (hh:∀z∈T,178180≤(univ.filter fun i=>(f z).eval (aSW i)=word i).card)
  (j:Polynomial k →ₐ[k] E)(hj:Function.Injective j)
  (P Q R S:Bi E)(a b:ℕ)(hab:a+11*b≤42)
  (hp:degreeOf 0 P≤a∧degreeOf 1 P≤b)
  (hq:degreeOf 0 Q≤a∧degreeOf 1 Q≤b)
  (hr:degreeOf 0 R≤a∧degreeOf 1 R≤b)
  (hs:degreeOf 0 S≤a∧degreeOf 1 S≤b)
  (hn:∀z∈T,atSeed (algebraMap k E ∘ u z) R≠0)
  (hl:∀z∈T,op j (atSeed (algebraMap k E ∘ u z) P)
    (atSeed (algebraMap k E ∘ u z) Q) (atSeed (algebraMap k E ∘ u z) R)
    (f z)= -atSeed (algebraMap k E ∘ u z) S):
  T.card≤616993000000000:=by
 let law:=fun z=>op j (atSeed (algebraMap k E ∘ u z) P)
  (atSeed (algebraMap k E ∘ u z) Q) (atSeed (algebraMap k E ∘ u z) R)
 let W:=fun z=>Polynomial.degreeLT k 136865⊓LinearMap.ker (law z)
 have hdeg (z) (_:z∈T) (p) (hp:p∈W z):p.natDegree≤136864:=by
  have ha:=Polynomial.mem_degreeLT.mp hp.1
  by_cases h:p=0
  · simp[h]
  exact Nat.le_of_lt_succ ((Polynomial.natDegree_lt_iff_degree_lt h).mpr ha)
 have hfin (z) (hz:z∈T):Module.finrank k (W z)≤2:=by
  exact puT.finrank_le_two j.toRingHom hj (by decide:136864<2130706433)
   (u:=atSeed (algebraMap k E ∘ u z) P) (v:=atSeed (algebraMap k E ∘ u z) Q)
   (Or.inr (Or.inr (hn z hz))) (W z) (hdeg z hz)
   (fun p hp=>LinearMap.mem_ker.mp hp.2)
 let akt:=fun z=>univ.filter fun i=>(f z).eval (aSW i)=word i
 obtain⟨i,l,s,sub,cnt,hhl,hu⟩:=a6D.pve aSW hinj hc T akt hh W hfin hdeg
 let c:=fun w:Bool=>if w then aSW i else aSW l
 let r:=fun w:Bool=>if w then word i else word l
 have di (F:Bi E) (h:degreeOf 0 F≤a∧degreeOf 1 F≤b):
   ∀v,degreeOf v F≤ ![a,b] v:=by
  intro v
  fin_cases v
  · exact h.1
  · exact h.2
 obtain⟨D,A,hD,hA,hne,hsum⟩:=pva (n:=136865) s u j P Q R S c r f ![a,b]
  (di _ hp) (di _ hq) (di _ hr) (di _ hs)
  (fun z hz=>Polynomial.mem_degreeLT.mpr
   (Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_of_le (hd _ (sub hz))))))
  law (fun _ _=>rfl) (fun z hz=>hl z (sub hz))
  (by
   intro z hz w
   cases w
   · exact(mem_filter.mp (hhl z hz).2).2
   · exact(mem_filter.mp (hhl z hz).1).2)
  (fun z hz p hp hv hm=>
   hu z hz p ⟨hp,LinearMap.mem_ker.mpr hv⟩ (hm true) (hm false))
 have hsp:=sparse s u f aSW word D A hinj hc
  (fun _ hz _ hw=>hU (sub hz) (sub hw))
  (fun _ hz _ hw=>hf (sub hz) (sub hw))
  (fun _ hz=>hd _ (sub hz)) (fun _ hz=>hh _ (sub hz))
  a b hab hD hA hne hsum
 omega
theorem bound[Infinite k][CharP k 2130706433]
  (aSW word:I→k)(hinj:Function.Injective aSW)(hc:Fintype.card I=262144)
  (T:Finset ι)(u:ι→Fin 2→k)(f:ι→ Polynomial k)
  (hU:Set.InjOn (fun z=>u z 0) (↑T:Set ι))
  (hFrob:∀z∈T,u z 1=(u z 0)^2130706433)
  (hf:Set.InjOn f (↑T:Set ι))
  (hd:∀z∈T,(f z).natDegree≤136864)
  (hh:∀z∈T,178180≤(univ.filter fun i=>(f z).eval (aSW i)=word i).card)
  (j:Polynomial k →ₐ[k] E)(hj:Function.Injective j)
  (F:MvPolynomial (Fin 5) E)
  (hx:∀m∈F.support,m 0+m 1+m 2≤1)
  (hab:degreeOf 3 F+11*degreeOf 4 F≤42)
  (hw:∃m∈F.support,1< m 1+2*m 2)
  (hv:∀z∈T,MvPolynomial.eval
   ![j (f z),j (Polynomial.derivative (f z)),j (Polynomial.hasseDeriv 2 (f z)),
    algebraMap k E (u z 0),algebraMap k E (u z 1)] F=0):
  T.card≤617000000000000:=by
 obtain⟨P,Q,R,S,hp,hq,hr,hs,hn,he⟩:=a6D.Decode.linearize F hx le_rfl le_rfl hw
 let e:=fun z=>algebraMap k E ∘ u z
 have he₀:Set.InjOn (fun z=>e z 0) (↑T:Set ι):=
  fun _ hz _ hw eq=>hU hz hw ((algebraMap k E).injective eq)
 have he₁ (z) (hz:z∈T):e z 1=(e z 0)^2130706433:=by
  simp only[e,Function.comp_apply,hFrob z hz,map_pow]
 have bad:=a6D.Decode.rVu T e he₀ he₁ R hn hr.1 hr.2 hab
 let U:=T.filter fun z=>atSeed (e z) R≠0
 have sub:U⊆T:=filter_subset _ _
 have good:=amB aSW word hinj hc U u f
  (fun _ hz _ hw=>hU (sub hz) (sub hw))
  (fun _ hz _ hw=>hf (sub hz) (sub hw))
  (fun _ hz=>hd _ (sub hz)) (fun _ hz=>hh _ (sub hz))
  j hj P Q R S _ _ hab hp hq hr hs (fun _ hz=>(mem_filter.mp hz).2) (by
   intro z hz
   have hg: ![algebraMap k E (u z 0),algebraMap k E (u z 1)]=algebraMap k E ∘ u z:=by
    funext i
    fin_cases i<;>rfl
   have hvz:=hv z (sub hz)
   rw[he] at hvz
   let v:= ![algebraMap k E (u z 0),algebraMap k E (u z 1)]
   change op j (atSeed v P) (atSeed v Q) (atSeed v R) (f z)+atSeed v S=0 at hvz
   dsimp only[v] at hvz
   rw[hg] at hvz
   exact eq_neg_of_add_eq_zero_left hvz)
 have heq:(T.filter fun z=>atSeed (e z) R=0).card+U.card=T.card:=
  card_filter_add_card_filter_not (s:=T) (fun z=>atSeed (e z) R=0)
 omega
end a6D.puU
end
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
section
namespace ahk.Geo.baE.gip.pvv
open abk.Geometry MvPolynomial Finset Flow
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open a6C (L a7X)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) dVZ
open baw baw.baA
open scoped Classical
variable{M N:Raw}{i:ℕ}{x:Fin 5→dVZ}{y:Polynomial L}
variable{Γ Δ:Finset K}{g:a5j}{s z:K}{h:ℕ}
open a6I (Law jetDegree a6y Input)
open af1 (short)
variable{G:Law}{j:Fin 4}
variable{r:I→K}{B₁ V₁:Polynomial K}{J:a5j}{a:ℕ}
/-- Any nonconstant slope occupies at least one unit of the total degree. -/
theorem nrI(H:Law):degreeOf 1 H≤jetDegree H:=
 degreeOf_le_iff.mpr fun e he=>(Nat.le_add_left _ _).trans (a6I.geM he)
theorem rVq(q:Input r g Γ B₁ V₁ J a s)
  (pk:Agreement g s Γ h)(hh:h≤5588)(hs:Δ⊆Γ)(hn:G≠0)
  (hx₅:jetDegree G≤5)(hz₀:4<jetDegree G→degreeOf 3 G=0)
  (hv:degreeOf 1 G≤1)(ha:degreeOf 2 G≤325)(hb:degreeOf 3 G≤7)
  (hc:a6y g Δ G)(b:ℕ)(hb₀:4≤b)(hd:degreeOf 3 G≤b):
  Δ.card≤392000*(a6J.a6M.p*b+30100)+296000000000:=by
 by_cases hl:degreeOf 1 G=0
 · have hu:=scalar q hs hn ((a6I.h5p G).trans hx₅) hl ha hb hc
   exact hu.trans (le_trans (b:=392000*(a6J.a6M.p*4+30100)+296000000000)
    (by norm_num[a6J.a6M.p]) (by gcongr))
 by_cases hg0:degreeOf 3 G=0
 · have hu:=active q pk hh hs ((a6I.h5p G).trans hx₅)
    (show degreeOf 1 G=1 by omega) ha hg0 hc
   exact hu.trans (le_trans (b:=392000*(a6J.a6M.p*4+30100)+296000000000)
    (by norm_num[a6J.a6M.p]) (by gcongr))
 have hx:jetDegree G≤4:=le_of_not_gt (fun h=>hg0 (hz₀ h))
 obtain⟨H,⟨W,rfl⟩,hi,hv'⟩:=igi (show degreeOf 1 G=1 by omega)
 have hw:=right_ne_zero_of_mul hn
 have he:jetDegree (H*W)=jetDegree H+jetDegree W:=
  weightedTotalDegree_mul _ H W hi.ne_zero hw
 rw[he] at hx
 rw[degreeOf_mul_eq hi.ne_zero hw] at hv ha hb hd
 let A:=Δ.filter (fun z=>eval (a6I.point g z) W=0)
 let U:=Δ.filter (fun z=> ¬ eval (a6I.point g z) W=0)
 have hA:A.card≤296000000000:=by
  have h₃:=nrI H
  have hE:a6I.a8L W≤14914945356:=by
   unfold a6I.a8L a6J.a6M.p
   omega
  have h₀:=q.h5F ((filter_subset ..).trans hs) hw
   ((a6I.h5p W).trans (show jetDegree W≤3 by omega))
   (by omega) (by unfold a6J.a6M.p;omega) hE Dp Dp
   (fun _ hz=>(mem_filter.mp hz).2) (Γ:=A)
  omega
 have hc':a6y g U H:=by
  intro z hz
  have hz':=hc z (mem_filter.mp hz).1
  rw[map_mul] at hz'
  exact(mul_eq_zero.mp hz').resolve_right (mem_filter.mp hz).2
 have hT:U.card≤392000*(a6J.a6M.p*b+30100):=by
  have hsub:U⊆Γ:=(filter_subset ..).trans hs
  by_cases hg:degreeOf 3 H=0
  · refine(active q pk hh hsub ((a6I.h5p H).trans (by omega))
     hv' (by omega) hg hc').trans ?_
    unfold a6J.a6M.p
    omega
  exact q.quartic hsub hi (by omega) hv' (by omega) (Nat.pos_of_ne_zero hg) (by omega) hc'
 have hsum:A.card+U.card=Δ.card:=card_filter_add_card_filter_not _
 omega
end ahk.Geo.baE.gip.pvv
end
section
namespace ahk.Geo
open baw baw.baA baw.avW abk.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open ahk.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:aeP μ}
variable{k l:ℕ}
local notation "unitC" => baw.avW.factor
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
namespace f2k
variable{u v α β m:ℕ}
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open dZX.dZY (dZ1)
variable{g:a5j}{w₀:K}{Γ:Finset K}{h:ℕ}{U₁:Submodule a6C.L dZ1}
variable{w a₀ b₀:ℕ}
variable{D:ℕ}{t:ℚ}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}
variable{V₀:Finset K}
open a6J.a6M (σ)
open MvPolynomial (eval aeval degreeOf_le_iff)
open a6C (a7X)
open dRo.dTh (bdH)
variable{Δ:Finset K}{z₀:K}
open Slope Flow
open a6I (Law jetDegree a6y)
theorem rVb(hn:F≠0)(hs:reh F)
  (hy₀:wt (fsP slots) F≤1)
  (hz:∀z∈Δ,aeval (point g w₀ z) F=0):
  ∃G:Law,G≠0∧jetDegree G≤wt (fsQ slots) F ∧
   degreeOf 1 G≤wt (fsP slots) F∧degreeOf 2 G≤wt (fsT slots 0) F ∧
   degreeOf 3 G≤wt (fsT slots 1) F∧a6y g Δ G:=by
 obtain⟨H,l⟩:=h5o hn
 have hd (i:Fin 5):degreeOf i (bb4 H)≤degreeOf i F:=
  degreeOf_le_iff.mpr fun m hm=>degreeOf_le_iff.mp le_rfl m (l.small hm)
 have hv:degreeOf 1 F≤wt (fsP slots) F:=by
  apply degreeOf_le_iff.mpr
  intro m hm
  exact(Nat.le_add_right _ (2*m 2)).trans (Finset.le_sup (f:=fsP slots) hm)
 have hw:degreeOf 2 H=0:=by
  rw[←bca]
  apply Nat.eq_zero_of_le_zero
  apply(hd 2).trans
  apply degreeOf_le_iff.mpr
  intro m hm
  have he:m 1+2*m 2≤1:=(Finset.le_sup (f:=fsP slots) hm).trans hy₀
  omega
 obtain⟨G,hG⟩:=pu6 hw
 have hg:G≠0:=by
  intro hh
  exact l.ne (by rw[←hG,hh,map_zero])
 refine⟨offset (pu2 w₀) G,(map_ne_zero_iff _ (translate (pu2 w₀)).injective).mpr hg,
  ?_,?_,?_,?_,?_⟩
 · change ghP.jetDegree (offset (pu2 w₀) G)≤_
   rw[pu4,←puZ,hG]
   exact Finset.sup_mono l.small
 · rw[pu3,←puY,hG]
   exact(hd 1).trans hv
 · rw[pu3,←puY,hG,fy9]
   exact hd 3
 · rw[pu3,←puY,hG,fy9]
   exact hd 4
 intro z hz'
 change eval (ghP.point g z) (offset (pu2 w₀) G)=0
 apply puX.injective
 rw[←a7s,hG,h5A,l.zeros _ _ _ (hz z hz'),map_zero,map_zero]
end f2k
end ahk.Geo
end
end
end
noncomputable section
namespace ahk.Geo.f2k
set_option backward.isDefEq.respectTransparency false
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open MvPolynomial (degreeOf aeval)
open scoped Classical
def rS7(F:R):ℚ:=
 444/100*owe slots F+635/10000*wt (fsT slots 1) F
theorem rVf(F:R):0≤rS7 F:=
 add_nonneg (mul_nonneg (by norm_num) (pvx _ _)) (by positivity)
def rS6(b:ℕ):=392000*(a6J.a6M.p*b+30100)+296000000000
structure ceY(F:R) (pay ajE:ℚ):Prop where
 nonneg:0≤pay
 tiny:617000000000000≤ajE
 aum:(rS6 4:ℚ)≤pay*(2055/1000)+ajE
 m0p:(rS6 5:ℚ)≤pay*(2373/1000)+ajE
 rVw:4≤wt (fsQ slots) F→1≤wt (fsP slots) F→6≤wt (fsT slots 1) F→(rS6 6:ℚ)≤pay*(2435/1000)+ajE
 rVv:4≤wt (fsQ slots) F→1≤wt (fsP slots) F→7≤wt (fsT slots 1) F→(rS6 7:ℚ)≤pay*(2499/1000)+ajE
private theorem rVm{k T E:Type} [Field k][Field T][Field E]
  (b:Polynomial k →+* T)(c:T →+* E)(x:k)(p:ℕ)(f:Polynomial k):
  ![c (b f),c (b (Polynomial.derivative f)),c (b (Polynomial.hasseDeriv 2 f)),
   c (b (Polynomial.C x)),c (b (Polynomial.C (x^p)))] =
   fun i=>c (![b f,b (Polynomial.derivative f),b (Polynomial.hasseDeriv 2 f),
    b (Polynomial.C x),b (Polynomial.C x)^p] i):=by
 funext i
 fin_cases i
 · rfl
 · rfl
 · rfl
 · rfl
 · change c (b (Polynomial.C (x^p)))=c (b (Polynomial.C x)^p)
   rw[map_pow,map_pow]
set_option maxRecDepth 120000 in
open a6C (L a7X) in
theorem rVs{g J:a5j}{w:K}{Γ Δ:Finset K}{r:I→K}
  {B V:Polynomial K}{a:ℕ}{F:R}
  (u:a6I.Input r g Γ B V J a w)(hs:Δ⊆Γ)
  (ht:reh F)(hy:1<wt (fsP slots) F)
  (hz:∀z∈Δ,aeval (point g w z) F=0):
  Δ.card≤617000000000000:=by
 have hxy:=ht.second hy
 have bounded:degreeOf 3 F+11*degreeOf 4 F≤42:=by
  have h₂:=hxy.2
  rw[fy9,fy9] at h₂
  exact h₂
 have support:∀m∈F.support,m 0+m 1+m 2≤1:=
  fun m hm=>(Finset.le_sup (f:=fsQ slots) hm).trans hxy.1
 have witness:∃m∈F.support,1< m 1+2*m 2:=by
  by_contra! h
  exact hy.not_ge (Finset.sup_le (f:=fsP slots) h)
 let aSW:I→ L:=fun i=>algebraMap K L (P1.node i)
 let word:I→ L:=fun i=>algebraMap K L (r i)
 let f:=fun z=>a7X (g z)
 let seed:K→Fin 2→ L:=fun z=>
  ![algebraMap K L (z-w),(algebraMap K L (z-w))^bb9]
 have hseed:Set.InjOn (fun z=>seed z 0) (↑Δ:Set K):=by
  intro z hz y hy he
  exact sub_left_inj.mp ((algebraMap K L).injective he)
 have hinj:Set.InjOn f (↑Δ:Set K):=fun z hz y hy he=>
  u.inj (hs hz) (hs hy)
   (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective he)
 have deg (z) (hz:z∈Δ):(f z).natDegree≤136864:=by
  rw[show f z=a7X (g z) from rfl,a7X,Polynomial.natDegree_map]
  exact(u.nuT (hs hz)).trans Dp
 have akt (z) (hz:z∈Δ):
   178180≤(univ.filter (fun i=>(f z).eval (aSW i)=word i)).card:=by
  refine le_trans (le_trans Dp (u.akt z (hs hz))) (card_le_card ?_)
  intro i hi
  have hi':=(mem_filter.mp hi).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  dsimp only[f,a7X,aSW,word]
  rw[Polynomial.eval_map_apply,hi']
 let j₀:=algebraMap (Polynomial L) dVZ
 let j₁:=algebraMap dVZ Ω
 let v:=(j₁.comp j₀).comp Polynomial.C
 letI:Algebra L Ω:=v.toAlgebra
 let j:Polynomial L →ₐ[L] Ω:={ j₁.comp j₀ with commutes':=fun x=>rfl }
 have ij:Function.Injective j:=
  j₁.injective.comp (IsFractionRing.injective (Polynomial L) dVZ)
 letI:CharP L 2130706433:=charP_of_injective_ringHom (algebraMap K L).injective K1.p
 refine a6D.puU.bound aSW word
  ((algebraMap K L).injective.comp P1.node.injective)
  (Fintype.card_fin _) Δ seed f hseed (fun _ _=>rfl) hinj deg akt j ij F
  support bounded witness ?_
 intro z h
 have h₀:=hz z h
 rw[MvPolynomial.aeval_eq_eval] at h₀
 have he: ![j (f z),j (Polynomial.derivative (f z)),j (Polynomial.hasseDeriv 2 (f z)),
    algebraMap L Ω (seed z 0),algebraMap L Ω (seed z 1)]=point g w z:=by
  exact rVm j₀ j₁ (algebraMap K L (z-w)) bb9 (f z)
 rw[he]
 exact h₀
theorem ceY.bound{g J:a5j}{w:K}{Γ Δ:Finset K}{r:I→K}
  {B V:Polynomial K}{a:ℕ}{F:R}{pay ajE:ℚ}(h:ceY F pay ajE)
  (u:a6I.Input r g Γ B V J a w)(hs:Δ⊆Γ)(hn:F≠0)
  (ht:reh F)(hz:∀z∈Δ,aeval (point g w z) F=0):
  (Δ.card:ℚ)≤pay*rS7 F+ajE:=by
 have small:Δ.card≤617000000000000→(Δ.card:ℚ)≤pay*rS7 F+ajE:=by
  intro h₁
  have h₂:(Δ.card:ℚ)≤617000000000000:=by exact_mod_cast h₁
  exact h₂.trans (h.tiny.trans (le_add_of_nonneg_left (mul_nonneg h.nonneg (rVf F))))
 by_cases hy₀:wt (fsP slots) F≤1
 case neg=>
  exact small (rVs u hs ht (lt_of_not_ge hy₀) hz)
 obtain⟨q,hq,hx,hy,ha,hb,hc⟩:=rVb hn ht hy₀ hz
 have hu:=ha.trans ht.a
 have hv:=hb.trans ht.b
 by_cases h₀:wt (fsP slots) F=0
 · have hE:a6I.a8L q≤72500000000:=by unfold a6I.a8L a6J.a6M.p;omega
   have h₁:=u.h5F hs hq ((a6I.h5p q).trans (hx.trans ht.x))
    (Nat.eq_zero_of_le_zero (hy.trans h₀.le)) (hu.trans_lt Dp) hE
    Dp Dp hc
   apply small
   omega
 by_cases h3:wt (fsQ slots) F≤3
 · apply small
   refine(u.h5w hs (E:=63921230000) Dp hq
    (hu.trans_lt Dp) (hx.trans h3) (hy.trans hy₀) ?_ hc).trans Dp
   unfold a6I.a8L a6J.a6M.p
   omega
 obtain⟨hx',hb',ha',hz'⟩:=(ht.rate (Nat.pos_of_ne_zero h₀)).resolve_left h3
 have hx₁:(4:ℚ)≤wt (fsQ slots) F:=by exact_mod_cast (show 4≤wt (fsQ slots) F by omega)
 have hx₂:(1:ℚ)≤wt (fsP slots) F:=by exact_mod_cast (show 1≤wt (fsP slots) F by omega)
 have pk:baE.gip.Agreement g w Γ (B.natDegree-a):=
  ⟨r,B,V,J,a,u.toChord,u.akt,by have:=u.lower;omega⟩
 have t:=baE.gip.pvv.rVq u pk (by have:=u.upper;omega) hs hq (hx.trans hx')
  (fun h=>Nat.eq_zero_of_le_zero (hb.trans (hz' (h.trans_le hx)).le))
  (hy.trans hy₀) (ha.trans ha') (hb.trans hb') hc
 have f0m (b:ℕ) (s:ℚ) (hl:4≤b) (hd:degreeOf 3 q≤b)
   (hp:(rS6 b:ℚ)≤pay*s+ajE)(hf:s≤rS7 F):
   (Δ.card:ℚ)≤pay*rS7 F+ajE:=by
  have ht:Δ.card≤rS6 b:=t b hl hd
  exact(Nat.cast_le.mpr ht).trans (hp.trans
   (add_le_add (mul_le_mul_of_nonneg_left hf h.nonneg) le_rfl))
 by_cases h₇:7≤wt (fsT slots 1) F
 · apply f0m 7 _ Dp (by omega) (h.rVv (by omega) (by omega) h₇)
   have hi:(7:ℚ)≤wt (fsT slots 1) F:=by exact_mod_cast h₇
   rw[rS7,owe,pvw]
   linarith only[hx₁,hx₂,hi]
 by_cases h₆:6≤wt (fsT slots 1) F
 · apply f0m 6 _ Dp (by omega) (h.rVw (by omega) (by omega) h₆)
   have hi:(6:ℚ)≤wt (fsT slots 1) F:=by exact_mod_cast h₆
   rw[rS7,owe,pvw]
   linarith only[hx₁,hx₂,hi]
 by_cases h₅:5≤wt (fsT slots 1) F
 · apply f0m 5 _ Dp (by omega) h.m0p
   have hi:(5:ℚ)≤wt (fsT slots 1) F:=by exact_mod_cast h₅
   rw[rS7,owe,pvw]
   linarith only[hx₁,hx₂,hi]
 apply f0m 4 _ Dp (by omega) h.aum
 rw[rS7,owe,pvw]
 linarith only[hx₁,hx₂,Nat.cast_nonneg (α:=ℚ) (wt (fsT slots 1) F)]
end ahk.Geo.f2k
end
end
