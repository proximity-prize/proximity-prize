import ProximityPrize.SubmissionLower.Sky096
import ProximityPrize.SubmissionLower.CramerUnique
import ProximityPrize.SubmissionLower.CramerMinor
import ProximityPrize.SubmissionLower.CramerRowsOde
import ProximityPrize.SubmissionLower.CramerForm
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 32000000
set_option maxRecDepth 90000
set_option synthInstance.maxHeartbeats 100000
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
noncomputable section
namespace ghP
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
section
open MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical Polynomial
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{H J:Law}{i:Fin 4}{d:nqc}{x y u v s q D E:ℕ}
theorem nrg(hd:d∈(pderiv i H).support):
  d+Finsupp.single i 1∈H.support:=by
 rw[mem_support_iff,coeff_pderiv] at hd
 exact mem_support_iff.mpr (left_ne_zero_of_mul hd)
theorem jetDegree_le(hd:∀d∈H.support,d 0+d 1≤x):
  jetDegree H≤x:=by
 apply Finset.sup_le_iff.mpr
 intro d h
 change Finsupp.weight ![1,1,0,0] d≤x
 rw[Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_four]
 simpa using hd d h
end
end ghP
end
end
section
end
section
end
section
end
section
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
noncomputable section
namespace ahk.Geo.Slope
set_option backward.isDefEq.respectTransparency false
section
open MvPolynomial
open ghP (Law a6N jetDegree nqc)
open Submodule
local notation "v" => MvPolynomial.X
variable{G:Law}{u:Fin 4→a6N}{m:nqc}
def offset (u : Fin 4 → a6N) : Law →ₐ[a6N] Law := aeval (fun i => v i-C (u i))
theorem dI1(u:Fin 4→a6N)(i:Fin 4):offset u (v i)=v i-C (u i):=aeval_X ..
theorem uy0(u:Fin 4→a6N):
  (offset (-u)).comp (offset u)=AlgHom.id _ _:=by
 ext i:1
 rw[AlgHom.comp_apply,dI1,map_sub,dI1]
 change v i-C (-u i)-offset (-u) (C (u i))=v i
 rw[show offset (-u) (C (u i))=C (u i) from aeval_C ..,map_neg]
 ring
def translate(u:Fin 4→a6N):Law ≃ₐ[a6N] Law:=
 AlgEquiv.ofAlgHom (offset u) (offset (-u)) (by simpa using uy0 (-u)) (uy0 u)
theorem uy2(u:Fin 4→a6N)(a:nqc)(i:Fin 4):
  degreeOf i (offset u (monomial a 1))≤a i:=by
 have he:monomial a (1:a6N)=v 0^(a 0)*v 1^(a 1)*v 2^(a 2)*v 3^(a 3):=by
  simp only[MvPolynomial.X_pow_eq_monomial,monomial_mul_monomial,one_mul]
  apply congrArg (fun m=>monomial m (1:a6N))
  ext j
  fin_cases j<;>simp
 have hk (j:Fin 4):degreeOf i (offset u (v j)^a j) ≤
   a j*(if i=j then 1 else 0):=by
  apply(degreeOf_pow_le ..).trans
  apply Nat.mul_le_mul_left
  rw[dI1]
  apply(degreeOf_sub_le ..).trans
  rw[degreeOf_X,degreeOf_C]
  exact max_le le_rfl (Nat.zero_le _)
 rw[he]
 simp only[map_mul,map_pow]
 refine(degreeOf_mul_le ..).trans ((Nat.add_le_add
  ((degreeOf_mul_le ..).trans (Nat.add_le_add
   ((degreeOf_mul_le ..).trans (Nat.add_le_add (hk 0) (hk 1)))
   (hk 2))) (hk 3)).trans ?_)
 fin_cases i<;>simp
theorem uy1(h:m∈(offset u G).support):
  ∃a∈G.support, ∀i,m i≤a i:=by
 let T:=restrictSupport a6N {d:nqc | ∃a∈G.support, ∀i,d i≤a i}
 have he:restrictSupport a6N (G.support:Set nqc)≤T.comap (offset u).toLinearMap:=by
  rw[restrictSupport_eq_span]
  apply span_le.mpr
  rintro _ ⟨a,ha,rfl⟩
  change offset u (monomial a 1)∈T
  apply(mem_restrictSupport_iff a6N).mpr
  intro b hb
  exact⟨a,ha,fun i=>degreeOf_le_iff.mp (uy2 _ _ i) _ hb⟩
 have hx:offset u G∈T:=he ((mem_restrictSupport_iff a6N).mpr (fun _ hx=>hx))
 exact(mem_restrictSupport_iff a6N).mp hx h
theorem pu3(u:Fin 4→a6N)(G:Law)(i:Fin 4):
  degreeOf i (offset u G)=degreeOf i G:=by
 have h (u:Fin 4→a6N) (G:Law):degreeOf i (offset u G)≤degreeOf i G:=by
  apply degreeOf_le_iff.mpr
  intro m hm
  obtain⟨a,ha,hb⟩:=uy1 hm
  exact(hb i).trans (degreeOf_le_iff.mp le_rfl _ ha)
 exact(h _ _).antisymm ((congrArg (degreeOf i)
  ((translate u).symm_apply_apply G)).ge.trans (h (-u) (offset u G)))
theorem pu4(u:Fin 4→a6N)(G:Law):
  jetDegree (offset u G)=jetDegree G:=by
 have h (u:Fin 4→a6N) (G:Law):jetDegree (offset u G)≤jetDegree G:=by
  apply ghP.jetDegree_le
  intro m hm
  obtain⟨a,ha,hb⟩:=uy1 hm
  exact(Nat.add_le_add (hb 0) (hb 1)).trans (ghP.geM ha)
 exact(h _ _).antisymm ((congrArg jetDegree
  ((translate u).symm_apply_apply G)).ge.trans (h (-u) (offset u G)))
theorem uy3(u y:Fin 4→a6N)(G:Law):
  eval y (offset u G)=eval (y-u) G:=by
 have he:(aeval y).comp (offset u)=aeval (y-u):=by
  ext i
  rw[AlgHom.comp_apply,dI1,map_sub,aeval_X,aeval_X,aeval_C];rfl
 rw[←aeval_eq_eval,←aeval_eq_eval]
 exact DFunLike.congr_fun he G
end
section
open MvPolynomial Flow baw baw.baA abk.Geometry
open ghP (Law a6N jetDegree nqc)
open a6C (L a7X)
variable{G:Law}{F:R}{H:Raw}
def coeffEquiv:a6N ≃+* dVZ:=RatFunc.toFractionRingRingEquiv L
def puX:a6N →+* Ω:=(algebraMap dVZ Ω).comp coeffEquiv.toRingHom
def embed:Law →+* R:=
 (rename rRx:MvPolynomial (Fin 4) Ω →ₐ[Ω] R).toRingHom.comp (MvPolynomial.map puX)
theorem rRm(G:Law):embed G=rename rRx (MvPolynomial.map puX G):=rfl
theorem pu6(hw:degreeOf 2 H=0):∃G:Law,embed G=bb4 H:=by
 obtain⟨f,hf⟩:=exists_rename_eq_of_vars_subset_range H rRx rRy
  (by
   intro i hi
   exact Fin.exists_succAbove_eq (by rintro rfl;exact(mem_vars_iff_degreeOf_ne_zero.mp hi) hw))
 obtain⟨G,hG⟩:=(MvPolynomial.mapEquiv (Fin 4) coeffEquiv).surjective f
 change MvPolynomial.map coeffEquiv.toRingHom G=f at hG
 refine⟨G,?_⟩
 rw[rRm,bb4,←hf,map_rename,←hG,map_map]
 rfl
theorem puY(G:Law)(i:Fin 4):
  degreeOf (rRx i) (embed G)=degreeOf i G:=by
 rw[rRm,degreeOf_rename_of_injective rRy,degreeOf_eq_sup,
  support_map_of_injective _ puX.injective,←degreeOf_eq_sup]
theorem puZ(G:Law):bbh (embed G)=jetDegree G:=by
 rw[rRm,ups]
 unfold baw.baA.uow baw.baA.wt
 rw[support_map_of_injective _ puX.injective]
 apply le_antisymm
 · apply Finset.sup_le
   intro m hm
   simpa[baw.baA.uoE] using ghP.geM hm
 apply ghP.jetDegree_le
 intro m hm
 simpa[baw.baA.uoE] using
  (Finset.le_sup (f:=baw.baA.uoE 0) hm)
theorem uyY(hu:IsUnit (embed G)):IsUnit G:=by
 have hn:G≠0:=fun h=>hu.ne_zero (by rw[h,map_zero])
 obtain⟨u,_,he⟩:=isUnit_iff_eq_C_of_isReduced.mp hu
 have hh:G.vars= ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  apply mem_vars_iff_degreeOf_ne_zero.mp hi
  rw[←puY,he,degreeOf_C]
 have hG:=vars_eq_empty_iff_eq_C.mp hh
 rw[hG]
 exact IsUnit.map C (isUnit_iff_ne_zero.mpr (fun h=>hn (hG.trans (by rw[h,map_zero]))))
theorem uyX(hi:Irreducible (embed G)):Irreducible G:=by
 refine⟨fun hu=>hi.not_isUnit (hu.map embed),?_⟩
 intro a b he
 exact(hi.isUnit_or_isUnit (by rw[he,map_mul])).imp uyY uyY
theorem lA1(h:Lift F H)(hw:degreeOf 2 F=0)(hi:Irreducible F)
  (hd:F∣bb4 H):∃G:Law,Irreducible G∧embed G=bb4 H ∧
   jetDegree G=bbh F∧degreeOf 1 G=bbi F ∧
   degreeOf 2 G=bbf F∧degreeOf 3 G=bbg F:=by
 have hm (i:Fin 5):degreeOf i (bb4 H)=degreeOf i F:=
  le_antisymm (degreeOf_le_iff.mpr fun _ ht=>degreeOf_le_iff.mp le_rfl _ (h.small ht))
   (syc i hd h.ne)
 obtain⟨G,hG⟩:=pu6 ((bca 2 H).symm.trans ((hm 2).trans hw))
 obtain⟨a,ha,he⟩:=h.dS9 hd
 have hu:IsUnit (C a:R):=(isUnit_iff_ne_zero.mpr ha).map C
 have hh:Associated F (embed G):=⟨hu.unit,by rw[hG,he,hu.unit_spec,mul_comm]⟩
 refine⟨G,uyX (hh.irreducible_iff.mp hi),hG,?_,?_,?_,?_⟩
 · rw[←puZ,hG]
   exact le_antisymm (Finset.sup_mono h.small) (rGK hd h.ne)
 · rw[←puY,hG];exact hm 1
 · rw[←puY,hG];exact hm 3
 · rw[←puY,hG];exact hm 4
end
section
open MvPolynomial Flow
open ghP (Law a6N jetDegree nqc a6y)
open a6C (L a7X)
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open a6J.a6M (σ)
variable{G:Law}{F:R}{H:Raw}
variable{P:Ideal R}{c:Dual.Phase}{d h:ℕ}{g:a5j}{s:K}{Γ t:Finset K}
def pu2(s:K):Fin 4→a6N:= ![0,0,ghP.seed s,ghP.seed (σ s)]
theorem uyV(q:Polynomial L):
  puX (algebraMap (Polynomial L) a6N q) =
   algebraMap dVZ Ω (algebraMap (Polynomial L) dVZ q):=
 congrArg (algebraMap dVZ Ω)
  ((RatFunc.toFractionRingAlgEquiv L (Polynomial L)).commutes q)
theorem uyW(z:K):puX (ghP.seed z)=label z:=by
 rw[ghP.seed,←RatFunc.algebraMap_C,uyV]
 rfl
theorem rRn(g:a5j)(s z:K):
  point g s z ∘ rRx=puX ∘ (ghP.point g z-pu2 s):=by
 funext i
 fin_cases i
 · change point g s z 0=puX (ghP.awu (g z)-0)
   rw[sub_zero,ghP.awu,uyV]
   rfl
 · change point g s z 1=puX (ghP.awu (Polynomial.derivative (g z))-0)
   have he:a7X (Polynomial.derivative (g z))=Polynomial.derivative (a7X (g z)):=
    (Polynomial.derivative_map ..).symm
   rw[sub_zero,ghP.awu,he,uyV]
   rfl
 · change point g s z 3=puX (ghP.seed z-ghP.seed s)
   rw[map_sub,uyW,uyW,arP]
 change point g s z 4=puX (ghP.seed (σ z)-ghP.seed (σ s))
 rw[map_sub,uyW,uyW,aum]
theorem a7s(g:a5j)(s z:K)(G:Law):
  aeval (point g s z) (embed G) =
   puX (eval (ghP.point g z) (offset (pu2 s) G)):=by
 rw[uy3,rRm,aeval_rename,rRn,aeval_eq_eval,eval_map,eval₂_comp]
structure uyU(F:R) (G:Law) (g:a5j) (Γ:Finset K):Prop where
 dZ7:Irreducible G
 width:jetDegree G=bbh F
 slope:degreeOf 1 G=bbi F
 first:degreeOf 2 G=bbf F
 second:degreeOf 3 G=bbg F
 afs:a6y g Γ G
theorem h5B(l:Lift F H)(hd:F∣bb4 H)
  (q:baC P F d)(hf:On g s P Γ):∃G,uyU F G g Γ:=by
 obtain⟨G,hi,he,hx,hy,ha,hb⟩:=lA1 l q.free q.irreducible hd
 refine⟨offset (pu2 s) G,(MulEquiv.irreducible_iff (translate _)).mpr hi,
   (pu4 _ _).trans hx,(pu3 _ _ _).trans hy,
   (pu3 _ _ _).trans ha,(pu3 _ _ _).trans hb,?_⟩
 intro z hz
 apply puX.injective
 rw[←a7s,he,h5A,l.zeros _ _ _ (hf z hz _ q.mem),map_zero,map_zero]
theorem uyZ(r:ahm.uyr)(p:Packet g s t h)(hh:ujQ c h)(ht:Γ⊆t)
  (q:baC P F d)(hy:bbi F=1)(hx:bbh F≤6)
  (ha:bbf F≤450000)(hb:bbg F≤30)(hf:On g s P Γ):
  Γ.card≤15000000000000∨ ∃G,uyU F G g Γ:=by
 obtain⟨H,l⟩:=h5o q.prime.ne_zero
 by_cases hd:F∣bb4 H
 · exact .inr (h5B l hd q hf)
 exact .inl (aJx r p hh ht q hy hx ha hb hf l hd)
end
end ahk.Geo.Slope
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
section
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
section
namespace ahk.Geo.Slope
open MvPolynomial Flow
open ghP (Law a6N jetDegree nqc a6y Input a8L)
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{G:Law}{F:R}{H:Raw}
variable{P:Ideal R}{c:Dual.Phase}{d h b:ℕ}{g:a5j}{s:K}{Γ t:Finset K}
def uy4:Prop:=
 ∀{r:I→K} {g:a5j} {t:Finset K} {B V:Polynomial K} {F:a5j}
  {a:ℕ}{w:K}{Γ:Finset K}{H:Law}{b:ℕ},
 Input r g t B V F a w→Γ⊆t→Irreducible H→jetDegree H=4 →
 degreeOf 1 H=1→degreeOf 2 H≤450000→0<degreeOf 3 H→degreeOf 3 H≤b →
 b≤30→a6y g Γ H→Γ.card≤342500*(bb9*b+(degreeOf 2 H+100))
theorem h5G(r:ahm.uyr)(v:uy4)(p:Packet g s t h)
  (hh:ujQ c h)(ht:Γ⊆t)(q:baC P F d)
  (hy:bbi F=1)(hx:bbh F=4)(ha:bbf F≤450000)
  (hl:1≤bbg F)(hb:bbg F≤b)(hu:b≤30)(hf:On g s P Γ):
  Γ.card≤342500*(bb9*b+(bbf F+100)):=by
 rcases uyZ r p hh ht q hy (hx.trans_le Dp) (ha.trans Dp)
   (hb.trans hu) hf with h|⟨G,l⟩
 · unfold bb9
   omega
 obtain⟨_,_,_,_,_,u,_⟩:=p.input hh.low hh.high
 rw[←l.first]
 exact v u ht l.dZ7 (l.width.trans hx) (l.slope.trans hy) (l.first.trans_le ha)
  (l.second.symm ▸ hl) (l.second.trans_le hb) hu l.afs
theorem quartic(r:ahm.uyr)(v:uy4)(p:Packet g s t h)
  (hh:ujQ c h)(ht:Γ⊆t)(q:baC P F d)
  (hy:bbi F=1)(hx:bbh F=4)(ha:bbf F≤30000)
  (hl:1≤bbg F)(hb:bbg F≤b)(hu:b≤30)(hf:On g s P Γ):
  Γ.card≤342500*(bb9*b+30100):=by
 have hh:=h5G r v p hh ht q hy hx (ha.trans Dp) hl hb hu hf
 exact hh.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (by omega) _))
end ahk.Geo.Slope
end
namespace ahk.Geo
open baw baw.baA abk.Geometry ahk.Height ahk.Dual Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:a5j}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:dQA}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→avX}{cv:κ→ Curve}
variable{axis:Bool}
section
theorem baC.nkV(p:baC P F d)(hp:Parent P false):
  (bbf F:ℚ)*hDJ P=bbg F*ggq P:=by
 obtain⟨f,i,j,q⟩:=m7s hp
 let U:=ba8 baw.avW.fzd Ω 1 1 (fun _=>0)
 have hu:amg U:=fyC ..
 have h₁:=q.first _ _ hu hu
 have h₂:=q.second _ _ hu hu
 have hc:suI U=frame 1 1:=uu1 ..
 rw[hc,p.first] at h₁
 rw[hc,p.second] at h₂
 have hd:(d:ℚ)≠0:=Nat.cast_ne_zero.mpr p.pos.ne'
 apply mul_left_cancel₀ hd
 rw[←mul_assoc,←mul_assoc (d:ℚ) (bbg F:ℚ),h₁,h₂,q.uu3,q.ssY]
 ring
theorem Host.uy8(q:Host c E P false z g s t Γ h I D sh cv)
  (hv:dim (ggH P)=3)(p:baC P F d):bbf F≤450000:=by
 have h₁:=(q.uyM le_rfl hv p).2.1
 exact_mod_cast (h₁.trans (mul_le_mul_of_nonneg_left q.uw8.J (by norm_num))).trans
  (show(300:ℚ)*1500≤450000 by norm_num)
end
section
end
end ahk.Geo
namespace ahk.Geo.af1
section
open abk.Geometry MvPolynomial Finset Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open a6C (L a7X)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) dVZ
variable{H:Raw}{i:ℕ}{x:Fin 5→dVZ}{y:Polynomial L}
def den(H:Raw):=pderiv 0 H^2
def force(H:Raw):=pderiv 0 H*kff H
def ajE(H:Raw):=2*(pderiv 0 H*kff (pderiv 0 H) -
 kff H*pderiv 0 (pderiv 0 H))
def aNz(H F:Raw):=den H*kff F-force H*pderiv 0 F
def num(H:Raw):ℕ→Raw
 | 0=>v 0
 | i+1=>C (↑(i+1:ℕ):dVZ)⁻¹ *
   (aNz H (num H i)-(i:Raw)*ajE H*num H i)
theorem regular(H:Raw):aNz H (den H)=den H*ajE H:=by
 simp only[aNz,den,sq,force,ajE,mDu,Derivation.leibniz,smul_eq_mul]
 ring
theorem chain(hx:∀i:Fin 5,i≠0→dX (x i)=0)(F:Raw):
  dX (eval x F)=eval x (kff F)+eval x (pderiv 0 F)*dX (x 0):=by
 rw[mCt,Fin.sum_univ_succ,Fin.sum_univ_four]
 simp[hx 1 Dp,hx 2 Dp,hx 3 Dp,hx 4 Dp]
theorem rRo(hx:∀i:Fin 5,i≠0→dX (x i)=0)(hz:eval x H=0)(F:Raw):
  eval x (aNz H F)=eval x (den H)*dX (eval x F):=by
 have he:=chain hx H
 rw[hz,mCD] at he
 rw[chain hx F]
 simp only[aNz,den,force,map_sub,map_mul,map_pow]
 linear_combination eval x (pderiv 0 H)*eval x (pderiv 0 F)*he
theorem aLB(hx:∀i:Fin 5,i≠0→dX (x i)=0)(hz:eval x H=0)
  (hy:x 0=ι y)(hb:eval x (den H)≠0)(hi:i≤136504):
  eval x (num H i)=eval x (den H)^i*ι (Polynomial.hasseDeriv i y):=by
 have hL:eval x (ajE H)=dX (eval x (den H)):=by
  apply mul_left_cancel₀ hb
  rw[←map_mul,←regular,rRo hx hz]
 induction i with
 | zero=>rw[num,eval_X,hy,pow_zero,one_mul,Polynomial.hasseDeriv_zero];rfl
 | succ i ih=>
  rw[num,map_mul,eval_C,map_sub,rRo hx hz,map_mul,map_mul,map_natCast,hL,ih (by omega),
   mCx,mCC,bbU.rRq]
  apply mul_left_cancel₀ (bbU.succ_ne hi)
  rw[←mul_assoc,mul_inv_cancel₀ (bbU.succ_ne hi),one_mul]
  cases i with
  | zero=>simp
  | succ i=>
   simp only[Nat.add_sub_cancel,Nat.cast_succ,pow_succ]
   ring
end
section
open abk.Geometry MvPolynomial Finset Flow baE baw
open baw.baA (rqz)
local notation "v" => MvPolynomial.X
variable{F H:Raw}{d w i m:ℕ}{a b:Fin 2→ℕ}
theorem rRG(h:Bound F d w a):Bound (kff F) d w a:=
 rRa.mpr fun _ he=>rRa.mp h _ (kgD F he)
theorem rRE(h:Bound F d w a):Bound (pderiv 0 F) d w a:=by
 apply rRa.mpr
 intro e he
 have hh:=rRa.mp h _ (rqz he)
 simp at hh
 omega
theorem rRs(h:Bound F d 0 a)(g:Bound H d 0 a):
  Bound (F*H) (2*d) 0 (fun i=>2*a i):=
 (h.mul g).mono (by omega) le_rfl (fun i=>by omega)
theorem d4q(h:Bound H d 0 a):
  Bound (den H) (2*d) 0 (fun i=>2*a i):=by
 rw[den,pow_two]
 exact rRs (rRE h) (rRE h)
theorem d01(h:Bound H d 0 a):
  Bound (ajE H) (2*d) 0 (fun i=>2*a i):=
 ((rRs (rRE h) (rRG (rRE h))).sub
  (rRs (rRG h) (rRE (rRE h)))).two_mul
theorem d4w(h:Bound H d 0 a)(hd:1≤d)(n:ℕ):
  Bound (num H n) ((5+n)*(2*d)) 0 (fun j=>(5+n)*(2*a j)):=by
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
  have hh:Bound (force H) (2*d) 0 (fun i=>2*a i):=
   rRs (rRE h) (rRG h)
  rw[num,aNz,←add_assoc]
  simp only[Nat.add_mul (5+i) 1,one_mul]
  apply Bound.const_mul
  apply Bound.sub
  · apply Bound.sub
    · exact((d4q h).mul (rRG ih)).mono (by omega) le_rfl (fun i=>by omega)
    exact(hh.mul (rRE ih)).mono (by omega) le_rfl (fun i=>by omega)
  exact(((d01 h).nat_mul i).mul ih).mono (by omega) le_rfl (fun i=>by omega)
theorem rRk(h:Bound H d 0 a):
  bb4 (den H)∈afH slots (2*d) 0 (fun i=>2*a i) 1:=by
 simp only[afH,one_mul]
 exact qse.mp (d4q h)
theorem rRr(h:Bound H d 0 a)(hd:1≤d)(n:ℕ):
  bb4 (num H n)∈afH slots (2*d) 0 (fun i=>2*a i) (5+n):=by
 simp only[afH,mul_zero]
 exact qse.mp (d4w h hd n)
end
section
open abk.Geometry MvPolynomial Finset Flow baE baw baw.baA
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
local notation "v" => MvPolynomial.X
variable{F H:Raw}{d a:ℕ}{U B:R}{G:ℕ→R}
def down:R →ₐ[Ω] rQ7:=aeval ![v 1,0,0,v 0,0]
def up:rQ7 →ₐ[Ω] R:=rename ahm.uyG
theorem uy7(i:Fin 5):down (v i)= ![v 1,0,0,v 0,0] i:=aeval_X ..
theorem down_up(p:rQ7):down (up p)=p:=by
 have he:down.comp up=AlgHom.id _ _:=by
  ext i
  rw[AlgHom.comp_apply,up,rename_X,uy7];fin_cases i<;>rfl
 exact DFunLike.congr_fun he p
def ak5(d a:ℕ):Submodule Ω rQ7:=
 carry down (afH slots (2*d) 0 (fun i=>2* (![a,0]:Fin 2→ℕ) i) 2)
theorem rRv(d a:ℕ):amg (ak5 d a):=rOX _ (fyC ..)
theorem rRl(q:baE.ajh (afH slots (2*d) 0
  (fun i=>2* (![a,0]:Fin 2→ℕ) i) 2) U B G):
  baE.ajh (ak5 d a) (down U) (down B) (fun i=>down (G i)):=by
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
theorem rRt(hd:1≤d)(ha:1≤a)(i:Fin 2):
  ∃U:R,down U=v i∧U∈afH slots (2*d) 0
   (fun j=>2* (![a,0]:Fin 2→ℕ) j) 2:=by
 refine⟨v (ahm.uyG i),?_,?_⟩
 · rw[uy7];fin_cases i<;>rfl
 rw[afH,ba8,mem_restrictSupport_iff]
 intro m hm
 rw[support_X,Finset.mem_coe,Finset.mem_singleton] at hm
 subst m
 change (_:ℕ)+_+_≤_∧_+2*_≤_∧ ∀j:Fin 2,_≤_
 fin_cases i<;>simp[ahm.uyG,rqG,rqv,slots,
  show(finSumFinEquiv:(Fin 3 ⊕ Fin 2) ≃ Fin 5) (Sum.inl (0:Fin 3))=(0:Fin 5) from rfl,
  show(finSumFinEquiv:(Fin 3 ⊕ Fin 2) ≃ Fin 5) (Sum.inl (1:Fin 3))=(1:Fin 5) from rfl,
  show(finSumFinEquiv:(Fin 3 ⊕ Fin 2) ≃ Fin 5) (Sum.inl (2:Fin 3))=(2:Fin 5) from rfl,
  show(finSumFinEquiv:(Fin 3 ⊕ Fin 2) ≃ Fin 5) (Sum.inr (0:Fin 2))=(3:Fin 5) from rfl,
  show(finSumFinEquiv:(Fin 3 ⊕ Fin 2) ≃ Fin 5) (Sum.inr (1:Fin 2))=(4:Fin 5) from rfl]<;>omega
theorem rRj{J:Ideal rQ7}(hd:0<dim J):
  ∃i:Fin 2, ∀y:Ω,v i-C y∉J:=by
 by_contra! h
 choose b hb using h
 have hf:zeroLocus Ω J⊆{b}:=by
  intro y hy
  apply Set.mem_singleton_iff.mpr
  ext i
  have hu:=hy _ (hb i)
  rw[map_sub,aeval_X,aeval_C] at hu
  exact sub_eq_zero.mp hu
 exact hd.ne' ((finite_zeroLocus_iff_natDegree_affineHilbertPolynomial_eq_zero J).mp
  ((Set.finite_singleton _).subset hf))
theorem akA(h:Bound H d 0 ![a,0])(hd:1≤d)(ha:1≤a):
  rQ6 ⊥ (ak5 d a) (down (bb4 (den H)))
   (fun i=>down (bb4 (num H i))):=by
 refine⟨rRv ..,?_⟩
 intro J _ _ hj
 obtain⟨i,hi⟩:=rRj hj
 obtain⟨U,he,hU⟩:=rRt hd ha i
 refine⟨down U,by rw[he];exact hi,?_⟩
 exact rRl (rRp (Nat.zero_le _) hU (rRk h) (fun i _=>rRr h hd i))
end
end ahk.Geo.af1
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm
open baw baw.baA abk.Geometry Finset Module
open scoped Classical Pointwise
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open MvPolynomial (aeval pderiv degreeOf eval)
local notation "W₂" => MvPolynomial (Fin 2) Ω
local notation "S₂" => Submodule Ω W₂
variable{f q:MvPolynomial (Fin 2) Ω}
variable{m i j k n h d e:ℕ}{Δ Γ:Finset K}
variable{X₀:K→Fin 2→Ω}{z:K}{x:Fin 2→Ω}
variable{g:a5j}{w:K}
section
def uzc:G (Fin 2):=fun _=>1
theorem uzb:ifa (aqf Ω uzc):=by
 apply ifg (kcL Ω _).1
 intro i
 apply(MvPolynomial.mem_restrictSupport_iff _).mpr
 intro m hm
 simp only[MvPolynomial.support_X,Finset.mem_coe,mem_singleton] at hm
 rw[hm]
 intro j
 simp[Finsupp.single_apply,uzc]
 split<;>decide
theorem aAH(d:G (Fin 2))(m:ℕ):(aqf Ω d)^m=aqf Ω (m•d):=by
 induction m with
 | zero=>rw[pow_zero,zero_smul,aAJ]
 | succ m ih=>rw[pow_succ,succ_nsmul,ih,ugY]
theorem uzd(d:G (Fin 2)):
  col ⊥ (aqf Ω d)=(d 0+1:ℤ)*(d 1+1:ℤ):=by
 have:=(kcL Ω d).2
 rw[ifo,ug1,Fin.prod_univ_two]
 push_cast
 rfl
theorem kez(u v:G (Fin 2)):
  mixed ⊥ [aqf Ω u,aqf Ω v]=(u 0:ℚ)*v 1+(u 1:ℚ)*v 0:=by
 let A:Fin 3→ S₂:= ![aqf Ω uzc,aqf Ω u,aqf Ω v]
 have h (i:Fin 3):amg (A i):=by fin_cases i<;>exact kcL Ω _
 have hv:Valid A:=
  ⟨h,uzb.inc (ud1 (V:=A) (fun i=>(h i).1) 0)⟩
 have hs:∀Z₀∈[aqf Ω u,aqf Ω v], ∃i,A i=Z₀:=by
  intro Z₀ hz
  simp only[List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact⟨1,rfl⟩
  exact⟨2,rfl⟩
 obtain⟨l,hl⟩:=sxv hv hs (I:=⊥) (by simp[pwB])
 have he:d4m A l=aqf Ω (l 0•uzc+l 1•u+l 2•v):=by
  rw[d4m,Fin.prod_univ_three]
  change (aqf Ω uzc)^(l 0)*(aqf Ω u)^(l 1)*(aqf Ω v)^(l 2)=_
  simp only[ugY,aAH]
 have ha:=hl l le_rfl
 dsimp only at ha
 rw[he,udP,udP,udP] at ha
 simp only[aIu,←ugY,uzd,Pi.add_apply] at ha
 unfold mixed
 rw[←ha]
 push_cast
 ring
end
section
open baE (fAl kfv kfw r5s)
variable{S:List (Ideal (MvPolynomial (Fin 2) Ω))}
variable{u v:G (Fin 2)}{r s:K→ℕ}
theorem kfj(x:Fin 2→Ω):(fAl x).mass 2 ⊥ = 1:=by
 rw[kfv,Ideal.map_bot]
 exact un1 (σ:=Fin 2) (K:=Ω) (n:=2) (Fintype.card_fin 2)
theorem uza(hi:Set.InjOn X₀ (Δ:Set K))
  (hh:∀J∈S,J.IsPrime∧dim J=0):
  ∑z∈Δ,(S.map ((fAl (X₀ z)).mass 0)).sum≤(S.map (fun J=>mixed J [])).sum:=by
 induction S with
 | nil=>simp
 | cons J S ih=>
  obtain⟨hp,hd⟩:=hh J (List.mem_cons_self ..)
  simp only[List.map_cons,List.sum_cons,sum_add_distrib]
  exact add_le_add (r5s hp hd hi) (ih (fun _ hj=>hh _ (List.mem_cons_of_mem _ hj)))
theorem uy6(hi:Set.InjOn X₀ (Δ:Set K))
  (hf:f≠0)(hq:IsRelPrime f q)(hu:f∈aqf Ω u)(hv:q∈aqf Ω v)
  (hr:∀z∈Δ,f∈afE (X₀ z) (r z))(hs:∀z∈Δ,q∈afE (X₀ z) (s z)):
  ∑z∈Δ,(r z:ℚ)*s z≤(u 0:ℚ)*v 1+(u 1:ℚ)*v 0:=by
 have hn:NZ (Ideal.span {f}) q:=by
  intro y hy
  rw[Ideal.mem_span_singleton] at hy ⊢
  exact hq.dvd_of_dvd_mul_left hy
 have hd:dim (⊥ : Ideal W₂)≤1+1:=by simp
 have hd₁:=(NZ.bot hf).aFO hd
 rw[bot_sup_eq] at hd₁
 have hd₂:=hn.aFO (n:=0) hd₁
 obtain⟨S,hh⟩:=khy _ hd₂
 have hi':=uza (S:=S) hi (fun J hj=>⟨(hh.has J hj).1,(hh.has J hj).2.2⟩)
 rw[←kez]
 refine le_trans ?_ (hi'.trans ?_)
 · refine sum_le_sum fun z hz=> ?_
   have hx:=(fAl (X₀ z)).kcM (kfw (hr z hz)) hd ((NZ.bot hf).aFO hd)
   rw[kfj,mul_one,bot_sup_eq] at hx
   rw[mul_comm]
   exact(mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)).trans
    (((fAl (X₀ z)).kcM (kfw (hs z hz)) hd₁ hd₂).trans (hh.kdA _))
 have hl:hEW ([]:List S₂):=by simp[hEW]
 rw[keB]
 refine(Int.cast_le.mpr (hh.budget [] hl rfl)).trans ?_
 refine(hn.keA hl hd₁ (kcL Ω v) hv).trans ?_
 have hm:=(NZ.bot hf).keA (hl.cons (kcL Ω v)) hd (kcL Ω u) hu
 rwa[bot_sup_eq] at hm
end
end ahk.Geo.ahm
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
section
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.af1
open abk.Geometry MvPolynomial Finset Flow baE baw baw.baA
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
section
open scoped Classical
local notation "v" => MvPolynomial.X
variable{F H:Raw}{d a:ℕ}{f g:rQ7}{Γ:Finset K}{x:K→Fin 2→Ω}
theorem rRw(d a:ℕ):ak5 d a≤aqf Ω ![4*a,4*d]:=by
 let D:=afH slots (2*d) 0 (fun i=>2* (![a,0]:Fin 2→ℕ) i) 2
 have he:D≤(aqf Ω ![4*a,4*d]).comap down.toLinearMap:=by
  unfold D afH ba8
  rw[restrictSupport_eq_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨m,hm,rfl⟩
  have h₀:m 0+m 1+m 2≤2*(2*d):=hm.1
  have h₁:m 1+2*m 2≤0:=hm.2.1
  have h₃:m 3≤2*(2*a):=hm.2.2 0
  have h₄:m 4≤2*(2*0):=hm.2.2 1
  change down (monomial m 1)∈aqf Ω ![4*a,4*d]
  rw[upZ,show m 1=0 by omega,show m 2=0 by omega,show m 4=0 by omega]
  simp only[pow_zero,mul_one,map_mul,map_pow,uy7]
  change (v 1:rQ7)^(m 0)*v 0^(m 3)∈_
  rw[MvPolynomial.X_pow_eq_monomial,MvPolynomial.X_pow_eq_monomial,
   monomial_mul_monomial,one_mul]
  apply(mem_restrictSupport_iff Ω).mpr
  intro n hn i
  rw[Finset.mem_coe,support_monomial,if_neg one_ne_zero,mem_singleton] at hn
  subst n
  fin_cases i<;>simp<;>omega
 exact Submodule.map_le_iff_le_comap.mpr he
theorem uzr(ha:degreeOf 0 f≤a)(hd:degreeOf 1 f≤d):
  f∈aqf Ω ![a,d]:=by
 apply(mem_restrictSupport_iff Ω).mpr
 intro m hm i
 fin_cases i
 · exact degreeOf_le_iff.mp ha _ hm
 exact degreeOf_le_iff.mp hd _ hm
theorem svX(hf:f≠0)(ha:degreeOf 0 f≤a)(hd:degreeOf 1 f≤d):
  mixed (Ideal.span {f}) [ak5 d a]≤8*(a:ℚ)*d:=by
 have hh:dim (⊥ : Ideal rQ7)≤1+1:=by simp
 have hl:hEW ([]:List (Submodule Ω rQ7)):=by simp[hEW]
 have hu:=(NZ.bot hf).keA (hl.cons (rRv d a)) hh (kcL Ω _)
  (uzr ha hd)
 rw[bot_sup_eq] at hu
 have hv:=hJu (hl.cons (kcL Ω ![a,d])) hh (rRv d a)
  (kcL Ω _) (rRw d a)
 have hs:=ptn (I:=(⊥ : Ideal rQ7))
  ((hl.cons (rRv d a)).cons (kcL Ω ![a,d])) hh
  (List.Perm.swap (ak5 d a) (aqf Ω ![a,d]) [])
 rw[hs] at hu
 apply(hu.trans hv).trans
 rw[ahm.kez]
 simp
 linarith
theorem intersection(hi:Set.InjOn x (Γ:Set K))(hf:Prime f)(hg:¬ f∣g)
  (ha:degreeOf 0 f≤a)(hd:degreeOf 1 f≤d)
  (ha':degreeOf 0 g≤a)(hd':degreeOf 1 g≤d)
  (hz:∀z∈Γ,aeval (x z) f=0)(hu:∀z∈Γ,aeval (x z) g=0):
  (Γ.card:ℚ)≤2*(a:ℚ)*d:=by
 have h:=ahm.uy6 hi hf.ne_zero (hf.irreducible.isRelPrime_iff_not_dvd.mpr hg) (uzr ha hd) (uzr ha' hd')
  (r:=fun _=>1) (s:=fun _=>1) (fun z hm=>afF.mpr (hz z hm))
  (fun z hm=>afF.mpr (hu z hm))
 simp at h
 linarith only[h]
end
section
open a6C (L a7X)
open scoped Classical
local notation "v" => MvPolynomial.X
variable{F H:Raw}{d a:ℕ}{f:rQ7}{Γ:Finset K}{g:a5j}{s z:K}
def pair(g:a5j)(s z:K):Fin 2→Ω:=point g s z ∘ ahm.uyG
def short(g:a5j)(s z:K):Fin 5→dVZ:=
 ![kfg g s z 0,0,0,kfg g s z 3,0]
theorem pair_inj(g:a5j)(s:K):Function.Injective (pair g s):=by
 intro x y he
 have hv:point g s x 3=point g s y 3:=congrFun he 0
 rw[arP,arP] at hv
 exact uhR (sub_left_inj.mp hv)
theorem rRB(g:a5j)(s z:K):
  ∀i:Fin 5,i≠0→dX (short g s z i)=0:=by
 intro i hi
 fin_cases i
 · exact(hi rfl).elim
 · exact mCD
 · exact mCD
 · exact mCq (algebraMap K L (z-s))
 exact mCD
theorem dUT(g:a5j)(s z:K)(f:rQ7):
  aeval (point g s z) (up f)=aeval (pair g s z) f:=
 aeval_rename _ _ _
theorem uzm(x:Fin 5→dVZ)(H:Raw):
  eval (((algebraMap dVZ Ω) ∘ x) ∘ ahm.uyG) (down (bb4 H)) =
   algebraMap dVZ Ω (eval ![x 0,0,0,x 3,0] H):=by
 have he:(aeval (((algebraMap dVZ Ω) ∘ x) ∘ ahm.uyG)).comp down =
   aeval (R:=Ω) ((algebraMap dVZ Ω) ∘ ![x 0,0,0,x 3,0]):=by
  ext i:1
  rw[AlgHom.comp_apply,uy7,aeval_X,Function.comp_apply]
  fin_cases i<;>simp[ahm.uyG]
 rw[←aeval_eq_eval,←AlgHom.comp_apply,he,aeval_eq_eval,bb4,eval_map,eval₂_comp]
theorem rRA(g:a5j)(s z:K)(H:Raw):
  eval (pair g s z) (down (bb4 H)) =
   algebraMap dVZ Ω (eval (short g s z) H):=
 uzm (kfg g s z) H
theorem rRz(hz:∀z∈Γ,eval (pair g s z) (down (bb4 H))=0)
  (hb:∀z∈Γ,eval (pair g s z) (down (bb4 (den H)))≠0):
  hFF (pair g s) g Γ (down (bb4 (den H))) (fun i=>down (bb4 (num H i))) 136504:=by
 intro z hm i hi
 have he:=hz z hm
 have hn:=hb z hm
 rw[rRA,map_eq_zero_iff _ (algebraMap dVZ Ω).injective] at he
 rw[rRA,map_ne_zero_iff _ (algebraMap dVZ Ω).injective] at hn
 rw[rRA,rRA,aLB (rRB g s z) he (y:=a7X (g z)) rfl hn hi,map_mul,map_pow,
  a7X,Polynomial.hasseDeriv_map]
 rfl
end
end ahk.Geo.af1
namespace ahk.Geo.pvv
open abk.Geometry MvPolynomial Finset Flow baE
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
theorem aLB(hx:∀i:Fin 5,i≠0→dX (x i)=0)(hz:eval x N+eval x M*dX (x 0)=0)
  (hy:x 0=ι y)(hb:eval x (den M)≠0)(hi:i≤136504):
  eval x (num M N i)=eval x (den M)^i*ι (Polynomial.hasseDeriv i y):=by
 have hL:eval x (ajE M N)=dX (eval x (den M)):=by
  apply mul_left_cancel₀ hb
  rw[←map_mul,←regular,rRo hx hz]
 induction i with
 | zero=>rw[num,eval_X,hy,pow_zero,one_mul,Polynomial.hasseDeriv_zero];rfl
 | succ i ih=>
  rw[num,map_mul,eval_C,map_sub,rRo hx hz,map_mul,map_mul,map_natCast,hL,ih (by omega),
   mCx,mCC,bbU.rRq]
  apply mul_left_cancel₀ (bbU.succ_ne hi)
  rw[←mul_assoc,mul_inv_cancel₀ (bbU.succ_ne hi),one_mul]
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
open af1 (down ak5 rRv rRj rRt rRl pair short rRB rRA)
variable{d a:ℕ}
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
  hFF (af1.pair g s) g Γ (down (bb4 (den M))) (fun i=>down (bb4 (num M N i))) 136504:=by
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
theorem cost(pk:Geo.Packet g s Γ h)(hh:h≤5433)(hs:Δ⊆Γ)
  (hm:Bound M 5 0 ![325,0])(hn:Bound N 5 0 ![325,0])
  (hz:∀z∈Δ,eval (short g 0 z) N+eval (short g 0 z) M*dX (short g 0 z 0)=0)
  (hb:∀z∈Δ,eval (short g 0 z) M≠0):
  Δ.card≤224100000000000:=by
 have hd:∀z∈Δ,eval (af1.pair g 0 z) (down (bb4 (den M)))≠0:=by
  intro z he
  rw[rRA,map_ne_zero_iff _ (algebraMap dVZ Ω).injective,den,map_pow]
  exact pow_ne_zero _ (hb z he)
 have h₁:=(akA hm hn Dp Dp).total pk hh hs (rRz hz hd)
  hd (af1.pair_inj g 0).injOn (J:=⊥) (by infer_instance) le_rfl (n:=2)
  (by simp) (fun z _=>by simp)
 change (Δ.card:ℚ)≤65611^2*mixed ⊥ [ak5 5 325,ak5 5 325] at h₁
 have hu:(Δ.card:ℚ)≤224100000000000:=by linarith only[h₁,rRu]
 exact_mod_cast hu
end
section
open ghP (Law jetDegree a6y Input)
open af1 (short)
variable{G:Law}{j:Fin 4}
section
def rRb(G:Law):Raw:=
 rename rRx (MvPolynomial.map Slope.coeffEquiv.toRingHom G)
theorem rRh(G:Law):bb4 (rRb G)=Slope.embed G:=by
 rw[rRb,bb4,map_rename,MvPolynomial.map_map]
 rfl
theorem rRf(g:a5j)(z:K)(G:Law):
  eval (kfg g 0 z) (rRb G)=Slope.coeffEquiv (eval (ghP.point g z) G):=by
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
  eval (short g 0 z) (rRb G)=Slope.coeffEquiv (eval (ghP.point g z) G):=by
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
  dX (short g 0 z 0)=Slope.coeffEquiv (ghP.point g z 1):=by
 apply(algebraMap dVZ Ω).injective
 have h₁:=congrFun (Slope.rRn g 0 z) 1
 change point g 0 z 1=Slope.puX (ghP.point g z 1-0) at h₁
 rw[sub_zero] at h₁
 change algebraMap dVZ Ω (dX (ι (a7X (g z))))=Slope.puX (ghP.point g z 1)
 rw[mCs]
 exact h₁
theorem solve(hv:degreeOf 1 G=1)(hb:degreeOf 3 G=0)
  (hz:eval (ghP.point g z) G=0):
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
 have he:ghP.a8L G≤14914945356:=by
  unfold ghP.a8L a6J.a6M.p
  omega
 have ht:=q.h5F hs hn hu hv (ha.trans_lt Dp) he Dp Dp hc
 omega
theorem active(q:Input r g Γ B₁ V₁ J a s)(pk:Geo.Packet g s Γ h)(hh:h≤5433)
  (hs:Δ⊆Γ)(hu:degreeOf 0 G≤5)(hv:degreeOf 1 G=1)
  (ha:degreeOf 2 G≤325)(hb:degreeOf 3 G=0)(hc:a6y g Δ G):
  Δ.card≤225000000000000:=by
 let A:=Δ.filter (fun z=>eval (ghP.point g z) (rRC G)=0)
 let U:=Δ.filter (fun z=> ¬ eval (ghP.point g z) (rRC G)=0)
 have hm:degreeOf 3 (rRC G)=0:=Nat.eq_zero_of_le_zero ((rRD 3 G).trans hb.le)
 have ht:A.card≤550000000000:=
  scalar q ((filter_subset ..).trans hs) (nuc hv) ((rRD 0 G).trans hu) (nub hv.le)
   ((rRD 2 G).trans ha) (hm.le.trans Dp) (fun _ hz=>(mem_filter.mp hz).2)
 have hU:U.card≤224100000000000:=by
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
end ahk.Geo.pvv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace baw.baA
open Finset Module MvPolynomial
open scoped Classical
variable{σ ι K:Type} [Field K][Fintype σ][Fintype ι](E:(Fin 3 ⊕ ι) ≃ σ)
variable{D w m:ℕ}{A:ι→ℕ}
def uzn(x y z:ℕ)(a:ι→ℕ):=
 if z≤x then (true,nqe E x y z a) else (false,nqe E z y x a)
def foldMap(e:box E D w A):
  Bool × ↥(box E (D+1) (2*((D+1)/2)) A):=by
 let a:=fun i=>e.val (rqv E i)
 let x:=e.val (rqG E 0)
 let y:=e.val (rqG E 1)
 let z:=e.val (rqG E 2)
 have hh:x+y+z≤D:=e.property.1
 have hs:∀i,a i≤A i:=e.property.2.2
 by_cases h:z≤x
 · exact⟨true,nqe E x y z a,by
    simp only[box,Set.mem_ofPred_eq,ufF,ufG]
    change x+y+z≤D+1∧y+2*z≤_∧ ∀i,a i≤A i
    exact⟨by omega,by omega,hs⟩⟩
 exact⟨false,nqe E z y x a,by
  simp only[box,Set.mem_ofPred_eq,ufF,ufG]
  change z+y+x≤D+1∧y+2*x≤_∧ ∀i,a i≤A i
  exact⟨by omega,by omega,hs⟩⟩
def uzR(b:Bool × ↥(box E (D+1) (2*((D+1)/2)) A)):σ →₀ ℕ:=
 let v:=b.2.val
 if b.1 then v else nqe E (v (rqG E 2)) (v (rqG E 1)) (v (rqG E 0))
  (fun i=>v (rqv E i))
theorem uzS(e:box E D w A):uzR E (foldMap E e)=e.val:=by
 apply ufz E
 · intro i
   unfold foldMap
   dsimp only
   split<;>fin_cases i<;>simp[uzR]
 intro i
 unfold foldMap
 dsimp only
 split<;>simp[uzR]
def uzp(D w:ℕ):ℕ:=
 let j:=(w+1)/2
 let k:=(D+1)/2
 if 2*j≤D then (j+1)^2*(D-j+1) else 2*(k+1)^2*(D+1-k+1)
theorem pvs(K:Type)[Field K](D w:ℕ)(A:ι→ℕ):
  finrank K (ba8 E K D w A)≤uzp D w * ∏i,(A i+1):=by
 let j:=(w+1)/2
 let k:=(D+1)/2
 change _≤(if 2*j≤D then (j+1)^2*(D-j+1) else 2*(k+1)^2*(D+1-k+1))*_
 split
 next h=>
  rw[←unO (K:=K) E h]
  have:=ufA E K h A
  apply Submodule.finrank_mono
  apply restrictSupport_mono
  exact fun e he=>⟨he.1,he.2.1.trans (by unfold j;omega),he.2.2⟩
 next=>
  have hk:2*k≤D+1:=by unfold k;omega
  letI:=Fintype.ofEquiv _ (kuk E hk A).symm
  have hinj:Function.Injective (foldMap E (D:=D) (w:=w) (A:=A)):=by
   intro a b hab
   have hh:=congrArg (uzR E) hab
   rw[uzS,uzS] at hh
   exact Subtype.ext hh
  letI:=Fintype.ofInjective _ hinj
  have hh:=Fintype.card_le_of_injective _ hinj
  rw[Fintype.card_prod,Fintype.card_bool,ufk E hk] at hh
  unfold ba8
  rw[finrank_eq_card_basis (basisRestrictSupport K _)]
  simpa only[mul_assoc] using hh
end baw.baA
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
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
section
def afQ(H:R)(u v α β:ℕ):Prop:=
 u≤wt (fsQ slots) H∧v≤wt (fsP slots) H ∧
 α≤wt (fsT slots 0) H∧β≤wt (fsT slots 1) H
def fits(u v α β n:ℕ):=
 n*u≤88021∧n*v≤28892∧n*α≤3611999∧n*β≤277199
instance (u v α β n:ℕ):Decidable (fits u v α β n):=by unfold fits;infer_instance
def agE(u v α β n:ℕ):ℕ:=
 uzp (88021-n*u) (28892-n*v)*((3611999-n*α+1)*(277199-n*β+1))
theorem afQ.lower(hh:afQ H u v α β)(hn:H≠0)(n:ℕ):
  n*u≤wt (fsQ slots) (H^n)∧n*v≤wt (fsP slots) (H^n) ∧
  ∀i,n*(![α,β] i)≤wt (fsT slots i) (H^n):=by
 rw[f2E (bcs slots) hn,f2E (bcr slots) hn]
 refine⟨Nat.mul_le_mul_left _ hh.1,Nat.mul_le_mul_left _ hh.2.1,?_⟩
 intro i
 rw[f2E (fy8 slots i) hn]
 apply Nat.mul_le_mul_left
 fin_cases i
 · exact hh.2.2.1
 exact hh.2.2.2
theorem afQ.hEN(hh:afQ H u v α β)(hn:H≠0)
  (hs:V≤ba8 slots Ω 88021 28892 aEO)
  (hd:∀f∈V,H^n∣f)(hv:V≠ ⊥):
  fits u v α β n∧finrank Ω V≤agE u v α β n:=by
 obtain⟨f,hf,hf0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hv
 obtain⟨hx,hy,hz⟩:=(ba9 slots).mp (bb1 (hd _ hf) hf0 (hs hf))
 obtain⟨hd₁,hd₂,hd₃⟩:=hh.lower hn n
 refine⟨⟨hd₁.trans hx,hd₂.trans hy,(hd₃ 0).trans (hz 0),(hd₃ 1).trans (hz 1)⟩,?_⟩
 let A₀:=fun i=>aEO i-n*(![α,β] i)
 let W:=ba8 slots Ω (88021-n*u) (28892-n*v) A₀
 have hw:Module.Finite Ω W:=(fyC slots Ω _ _ A₀).2
 have le:V≤W.map (LinearMap.mulLeft Ω (H^n)):=by
  intro p hp
  obtain⟨q,rfl⟩:=hd p hp
  have hq:=(shrink slots (pow_ne_zero _ hn) hx hy hz).mp (hs hp)
  exact⟨q,hJf slots (Nat.sub_le_sub_left hd₁ _) (Nat.sub_le_sub_left hd₂ _)
   (fun i=>Nat.sub_le_sub_left (hd₃ i) _) hq,rfl⟩
 refine(Submodule.finrank_mono le).trans ((Submodule.finrank_map_le _ _).trans ?_)
 have ht:=pvs slots Ω (88021-n*u) (28892-n*v) A₀
 rw[Fin.prod_univ_two] at ht
 exact ht
end
section
open ahk.Certificate (bbK)
def uzl(a x:ℕ):=min (a*denominator) (6144*x)
def ticket(a b w v:ℕ):Prop:=
 100000000*w*v<1024*b*3*88024*denominator
instance (a b w v:ℕ):Decidable (ticket a b w v):=by unfold ticket;infer_instance
def af2(a b:ℕ):=(a=1024∧b=6283000)∨(a=776∧b=6171249)∨(a=638∧b=5782479)
def uze(w u v α β:ℕ):Prop:=
 ∃m:ℕ, ¬ fits u v α β (m+1)∧ ∀a b:ℕ,af2 a b →
  ticket a b w (bbK m (fun i=>uzl a (agE u v α β (i+1))))
/-- A rectangular bound for all the jet dimensions with first argument
in [d₀,d₁] and second argument in [v₀,v₁].  At a transition of the
folded formula we take the larger of the two endpoint bounds. -/
def uzo(d₀ d₁ v₀ v₁:ℕ):ℕ:=
 let j₀:=(v₀+1)/2
 let j₁:=(v₁+1)/2
 let k₀:=(d₀+1)/2
 let k₁:=(d₁+1)/2
 let a:=(j₁+1)^2*(d₁-j₀+1)
 let b:=2*(k₁+1)^2*(d₁+1-k₀+1)
 if 2*j₁≤d₀ then a else if d₁<2*j₀ then b else max a b
theorem uzq{d₀ d₁ v₀ v₁ D V:ℕ}
  (h₀:d₀≤D)(h₁:D≤d₁)(h₂:v₀≤V)(h₃:V≤v₁):
  uzp D V≤uzo d₀ d₁ v₀ v₁:=by
 simp only[uzp,uzo]
 split
 · have ha:((V+1)/2+1)^2*(D-(V+1)/2+1)≤((v₁+1)/2+1)^2*(d₁-(v₀+1)/2+1):=
    Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega)
   split
   · exact ha
   split
   · omega
   · exact ha.trans (le_max_left _ _)
 · have hb:2*((D+1)/2+1)^2*(D+1-(D+1)/2+1) ≤
     2*((d₁+1)/2+1)^2*(d₁+1-(d₀+1)/2+1):=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) (by omega)
   split
   · omega
   split
   · exact hb
   · exact hb.trans (le_max_right _ _)
def uzQ(u v α β l r:ℕ):=
 uzo (88021-r*u) (88021-l*u) (28892-r*v) (28892-l*v) *
  ((3611999-l*α+1)*(277199-l*β+1))
theorem t9A{l r n:ℕ}(hl:l≤n)(hr:n≤r):
  agE u v α β n≤uzQ u v α β l r:=by
 apply Nat.mul_le_mul
 · exact uzq
    (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hr) _)
    (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hl) _)
    (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hr) _)
    (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hl) _)
 exact Nat.mul_le_mul
  (Nat.succ_le_succ (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hl) _))
  (Nat.succ_le_succ (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hl) _))
theorem uzj(a n k:ℕ):
  bbK (n*k) (fun i=>uzl a (agE u v α β (i+1))) ≤
  bbK n (fun i=>k*uzl a (uzQ u v α β (i*k+1) (i*k+k))):=by
 rw[ahk.Certificate.bbL,ahk.Certificate.bbL]
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[Nat.succ_mul,sum_range_add,sum_range_succ]
  apply Nat.add_le_add ih
  exact(sum_le_sum (g:=fun _=>uzl a (uzQ u v α β (n*k+1) (n*k+k)))
   (s:=range k) fun i hi=>min_le_min le_rfl (Nat.mul_le_mul_left _ (t9A (by omega)
    (by have:=mem_range.mp hi;omega)))).trans (by simp)
def uzi(a u v α β n k:ℕ):=
 bbK n (fun i=>k*uzl a (uzQ u v α β (i*k+1) (i*k+k)))
theorem uze.batch{w:ℕ}(n k:ℕ)(he:¬ fits u v α β (n*k+1))
  (hs:ticket 1024 6283000 w (uzi 1024 u v α β n k) ∧
     ticket 776 6171249 w (uzi 776 u v α β n k) ∧
     ticket 638 5782479 w (uzi 638 u v α β n k)):uze w u v α β:=by
 refine⟨n*k,he,fun a b hab=> ?_⟩
 have h:ticket a b w (uzi a u v α β n k):=by
  rcases hab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hs.1
  · exact hs.2.1
  exact hs.2.2
 exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (uzj a n k)) h
theorem uzA:uze 51 120 0 0 0:=by
 exact uze.batch 74 10 Kq Kq
theorem uzB:uze 51 99 12 0 0:=by
 exact uze.batch 99 9 Kq Kq
theorem uzG:uze 51 88 17 0 0:=by
 exact uze.batch 84 12 Kq Kq
theorem uzH:uze 51 82 19 0 0:=by
 exact uze.batch 98 11 Kq Kq
theorem uzI:uze 51 79 20 0 0:=by
 exact uze.batch 93 12 Kq Kq
theorem uzJ:uze 51 76 21 0 0:=by
 exact uze.batch 90 13 Kq Kq
theorem uzK:uze 51 72 22 0 0:=by
 exact uze.batch 94 13 Kq Kq
theorem uzL:uze 51 67 23 0 0:=by
 exact uze.batch 105 12 Kq Kq
theorem uzM:uze 51 62 24 0 0:=by
 exact uze.batch 101 12 Kq Kq
theorem uzN:uze 51 56 25 0 0:=by
 exact uze.batch 97 12 Kq Kq
theorem uzC:uze 51 49 26 0 0:=by
 exact uze.batch 101 11 Kq Kq
theorem uzD:uze 51 34 28 0 0:=by
 exact uze.batch 94 11 Kq Kq
theorem uzE:uze 51 6 31 0 0:=by
 exact uze.batch 85 11 Kq Kq
theorem uzF:uze 51 0 32 0 0:=by
 exact uze.batch 51 18 Kq Kq
theorem uzs:uze 3 6 1 0 0:=by
 exact uze.batch 18 832 Kq Kq
theorem uzt:uze 3 4 1 0 8:=by
 exact uze.batch 116 191 Kq Kq
theorem uzu:uze 3 0 2 0 0:=by
 exact uze.batch 18 844 Kq Kq
theorem uzv:uze 3 7 0 0 0:=by
 exact uze.batch 130 97 Kq Kq
theorem uzw:uze 3 0 0 0 31:=by
 exact uze.batch 5 2011 Kq Kq
theorem uzx:uze 3 0 0 35001 0:=by
 exact uze.batch 1 103 Kq Kq
theorem uzy:uze 3 5 1 0 1:=by
 exact uze.batch 140 126 Kq Kq
theorem uzz:uze 3 4 1 326 0:=by
 exact uze.batch 4 3319 Kq Kq
end
section
variable{w h:ℕ}
open ahk.Certificate (bbK bbL)
theorem pvp(rows:aeP μ)(a:ℕ)(m L₀ W:ℕ)(cap:ℕ→ℚ)
  (hc:∀i,0≤cap i)
  (ha:∀i<rows.n,L₀+m*W≤ i→ rows.R i≤0)
  (hb:∀j< m, ∀i<rows.n,L₀+j*W≤ i→min (a:ℚ) (1024*rows.R i)≤cap j):
  (∑i∈range rows.n,min (a:ℚ) (1024*rows.R i))≤a*(L₀:ℚ)+(W:ℚ)*∑j∈range m,cap j:=by
 let f:=fun i=>if i<rows.n then min (a:ℚ) (1024*rows.R i) else 0
 have first: ∑i∈range rows.n,min (a:ℚ) (1024*rows.R i)≤ ∑i∈range (L₀+m*W),f i:=by
  rw[show(∑i∈range rows.n,min (a:ℚ) (1024*rows.R i))= ∑i∈range rows.n,f i from
   sum_congr rfl (fun i hi=>(if_pos (mem_range.mp hi)).symm)]
  rcases le_total rows.n (L₀+m*W) with h|h
  · apply sum_le_sum_of_subset_of_nonneg (range_mono h)
    intro i _ hi
    simp[f,mt mem_range.mpr hi]
  have hs:=sum_le_sum_of_subset_of_nonneg (f:=fun i=> -f i) (range_mono h) (by
   intro i hi hi'
   rw[neg_nonneg,show f i=min (a:ℚ) (1024*rows.R i) from if_pos (mem_range.mp hi)]
   exact(min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (ha _ (mem_range.mp hi) (le_of_not_gt (mt mem_range.mpr hi')))))
  simpa only[sum_neg_distrib,neg_le_neg_iff] using hs
 have aux (k:ℕ) (hk:k≤ m):
   ∑i∈range (L₀+k*W),f i≤a*(L₀:ℚ)+(W:ℚ)*∑j∈range k,cap j:=by
  induction k with
  | zero=>
   simp only[zero_mul,add_zero,sum_range_zero,mul_zero]
   calc
    _≤ ∑_∈range L₀,(a:ℚ):=by
     apply sum_le_sum
     intro i _
     unfold f
     split
     · exact min_le_left _ _
     exact Nat.cast_nonneg _
    _=_:=by simp[mul_comm]
  | succ k ih=>
   rw[Nat.succ_mul,←Nat.add_assoc,sum_range_add,sum_range_succ,mul_add,←add_assoc]
   refine add_le_add (ih (by omega)) ?_
   calc
    _≤ ∑_∈range W,cap k:=by
     apply sum_le_sum
     intro i _
     unfold f
     split
     · exact hb k hk _ ‹_› (Nat.le_add_right _ _)
     exact hc _
    _=_:=by simp
 exact first.trans (aux m le_rfl)
def uzg(x:ℕ):ℚ:=6*(x:ℚ)/denominator
def asc(rows:aeP μ)(z:ℚ):Prop:=
 z<μ∧ ∃a b,af2 a b ∧
  ((a:ℚ)*z+1024*((b:ℚ)/100000000))*rows.scale ≤
  ∑i∈range rows.n,min (a:ℚ) (1024*rows.R i)
theorem uzP(rows:aeP μ)(hm:z+6283/100000≤μ):asc rows z:=by
 refine⟨by linarith only[hm],1024,6283000,Or.inl ⟨rfl,rfl⟩,?_⟩
 have he (i:ℕ) (hi:i∈range rows.n):min ((1024:ℕ):ℚ) (1024*rows.R i)=1024*rows.R i:=
  min_eq_right (by push_cast;linarith only[rows.upper i (mem_range.mp hi)])
 rw[sum_congr rfl he,←mul_sum]
 push_cast
 linarith only[rows.total,mul_le_mul_of_nonneg_right hm rows.pos.le]
theorem uze.contra(ht:uze w u v α β)(hh:0<h)
  (hs:rows.scale=(3*h*88024:ℕ))(hz:0≤z)(hm:asc rows z)
  (hb:∀i<rows.n,0<rows.R i→ ∀j:ℕ,
   z*rows.scale+(j:ℚ)*(w*h:ℕ)<(i:ℚ)+1 →
   fits u v α β (j+1)∧rows.R i≤uzg (agE u v α β (j+1))):False:=by
 obtain⟨m,hf,hc⟩:=ht
 let L₀:= ⌊z*rows.scale⌋₊
 have hl:(L₀:ℚ)≤z*rows.scale:=Nat.floor_le (mul_nonneg hz rows.pos.le)
 have hu:z*rows.scale<(L₀:ℚ)+1:=Nat.lt_floor_add_one _
 have step (j i:ℕ) (hi:i<rows.n) (hr:0<rows.R i) (hx:L₀+j*(w*h)≤ i):=
  hb i hi hr j (by
   have hy:(L₀:ℚ)+j*(w*h:ℕ)≤ i:=by exact_mod_cast hx
   linarith only[hy,hu])
 have hd:0<(denominator:ℚ):=by exact_mod_cast (show 0<denominator by decide)
 obtain⟨_,a,b,hab,ht⟩:=hm
 let cost:=fun j=>uzl a (agE u v α β (j+1))
 have nn (j:ℕ):0≤(cost j:ℚ)/denominator:=by positivity
 have bound:=pvp rows a m L₀ (w*h) _ nn (by
  intro i hi hx
  exact le_of_not_gt fun hr=>hf (step m i hi hr hx).1) (by
  intro j _ i hi hx
  rcases le_or_gt (rows.R i) 0 with hr|hr
  · exact(min_le_right _ _).trans ((mul_nonpos_of_nonneg_of_nonpos (by norm_num) hr).trans (nn j))
  have h:=(step j i hi hr hx).2
  unfold uzg at h
  apply(le_div_iff₀ hd).mpr
  unfold cost uzl
  rw[Nat.cast_min,Nat.cast_mul,Nat.cast_mul,min_mul_of_nonneg _ _ hd.le]
  apply min_le_min le_rfl
  push_cast
  linarith only[(le_div_iff₀ hd).mp h])
 have he:=ht.trans bound
 rw[add_mul,mul_assoc] at he
 have hh₁:=le_of_add_le_add_left (he.trans
  (add_le_add_left (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg a)) _))
 rw[←sum_div,hs] at hh₁
 let S:=bbK m cost
 have hS: ∑j∈range m,(cost j:ℚ)=(S:ℚ):=by unfold S;rw[bbL,Nat.cast_sum]
 rw[hS,←mul_div_assoc _ (S:ℚ),le_div_iff₀ hd] at hh₁
 have good:100000000*(w:ℚ)*S<1024*(b:ℚ)*3*88024*denominator:=by
  exact_mod_cast (show 100000000*w*S<1024*b*3*88024*denominator from hc a b hab)
 push_cast at hh₁
 linarith only[hh₁,mul_lt_mul_of_pos_right good (show 0<(h:ℚ) by positivity)]
end
section
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open dZX.dZY (dZ1)
variable{g:a5j}{w₀:K}{Γ:Finset K}{h:ℕ}{U₁:Submodule a6C.L dZ1}
variable{w a₀ b₀:ℕ}
section
def f2l(N:Net Ω (Fin 5))(t:ℚ)(D:ℕ)(F:R):Prop:=
 F≠0∧ ∀i≤N.T, ∀j:ℕ,t+(j:ℚ)*D< i→ ∀f∈N.V i,F^(j+1)∣f
variable{D:ℕ}{t:ℚ}
theorem f2l.agl(hf:f2l N t D H)(hd:D≤b₀*(w*h))
  (s₀:aCO g w₀ Γ h U₁)(sc:abn h a₀ b₀)(sa:Pattern U₁ h rows)
  (sn:N=sc.net g w₀ Γ)
  (hz:0≤z)(hm:asc rows z)(hx:t≤z*unitC (3*h*b₀))
  (ht:uze w u v α β):¬afQ H u v α β:=by
 intro hh
 subst N
 refine ht.contra (show 0<h by have:=sc.low;omega) sa.weight hz hm ?_
 intro i hi hr j hj
 rw[sa.num] at hi
 have hd₁:(j:ℚ)*D≤j*(b₀*(w*h:ℕ):ℕ):=
  mul_le_mul_of_nonneg_left (by exact_mod_cast hd) (Nat.cast_nonneg _)
 have hd₂:t+(j:ℚ)*D<(↑(b₀*(i+1):ℕ):ℚ):=by
  refine(add_le_add hx hd₁).trans_lt ?_
  rw[sa.weight] at hj
  have hh':=mul_lt_mul_of_pos_left hj (show 0<(b₀:ℚ) by exact_mod_cast sc.pos)
  unfold baw.avW.factor
  push_cast at hh' ⊢
  linarith only[hh']
 have ht₁:b₀*(i+1)≤(sc.net g w₀ Γ).T:=Nat.mul_le_mul_left b₀ hi
 have hrank:=s₀.ptX sc hi
 rw[sa.rank,rrt] at hr ⊢
 have hn:(sc.net g w₀ Γ).V (b₀*(i+1))≠ ⊥ := by
  intro he
  rw[he,finrank_bot] at hrank
  rw[Nat.eq_zero_of_le_zero hrank,Nat.cast_zero,mul_zero,zero_div] at hr
  exact lt_irrefl _ hr
 obtain⟨he,hb⟩:=hh.hEN hf.1 (sc.box _ _ _ _) (hf.2 _ ht₁ j hd₂) hn
 exact⟨he,div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
  (Nat.cast_le.mpr (hrank.trans hb)) (by norm_num)) (Nat.cast_nonneg _)⟩
end
section
variable{D:ℕ}{t:ℚ}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}
section
theorem uzO(hp:P.IsPrime)(hF:Prime F)(he:P=Ideal.span {F})
  (ho:van N P F≤D)(hH:H≠0)
  (hn:n*D<van N P H):F^(n+1)∣H:=by
 induction n generalizing H with
 | zero=>
  rw[zero_mul] at hn
  rw[pow_one,←Ideal.mem_span_singleton,←he]
  exact(bcj N hp hH).mp hn
 | succ n ih=>
  have hi:=(bcj N hp hH).mp (Nat.zero_lt_of_lt hn)
  rw[he,Ideal.mem_span_singleton] at hi
  obtain⟨q,rfl⟩:=hi
  have hq:=right_ne_zero_of_mul hH
  rw[Nat.succ_mul,bci N P hF.ne_zero hq] at hn
  rw[pow_succ']
  exact mul_dvd_mul_left F (ih hq (by omega))
theorem pqR(hv:N.Valid bb9)(hp:P.IsPrime)(hF:Prime F)
  (he:P=Ideal.span {F})(hb:(N.top P:ℚ)≤t)
  (hd:∃i,pderiv i F≠0∧N.w i≤D):f2l N t D F:=by
 obtain⟨i,hi,hw⟩:=hd
 have ho:van N P F≤D:=by
  by_contra! hn
  have hm:=(bcj N hp hi).mp
   ((Nat.sub_pos_of_lt (hw.trans_lt hn)).trans_le (rqB N hp hF.ne_zero hi))
  rw[he,Ideal.mem_span_singleton] at hm
  exact(kfc hi).not_ge (MvPolynomial.totalDegree_le_of_dvd_of_isDomain hm hi)
 refine⟨hF.ne_zero,?_⟩
 intro j hj n hn f hf
 by_cases h₀:f=0
 · rw[h₀];exact dvd_zero _
 apply uzO hp hF he ho h₀
 have hc:N.top P+n*D<j:=by
  exact_mod_cast (add_le_add_left hb _).trans_lt hn
 have hd':j-N.top P≤van N P f:=by
  letI:=hp
  letI:=bcd Ω (FractionRing (R ⧸ P)) bb9
  rw[bch N hp,bb8 h₀]
  have hh:=N.order (bb3 P) hv hj hf
  rwa[bb6] at hh
 exact Nat.lt_of_lt_of_le (by omega) hd'
structure Roots(A₀:Finset (Ideal R)) (φ:Ideal R→R):Prop where
 prime:∀P∈A₀,Prime (φ P)
 span:∀P∈A₀,P=Ideal.span {φ P}
theorem Roots.pq7(hs:Roots A₀ φ):(∏P∈A₀,φ P)≠0:=
 prod_ne_zero_iff.mpr fun P hP=>(hs.prime P hP).ne_zero
theorem Roots.force(hs:Roots A₀ φ)(hh:∀P∈A₀,f2l N t D (φ P)):
  f2l N t D (∏P∈A₀,φ P):=by
 refine⟨hs.pq7,?_⟩
 intro i hi j hj f hf
 rw[←prod_pow]
 refine prod_dvd_of_isRelPrime ?_ fun P hP=>(hh _ hP).2 _ hi _ hj f hf
 intro P hP Q hQ hn
 apply IsRelPrime.pow
 apply(hs.prime P hP).irreducible.isRelPrime_iff_not_dvd.mpr
 intro hd
 have ha:=((hs.prime Q hQ).irreducible.dvd_iff.mp hd).resolve_left (hs.prime P hP).not_isUnit
 exact hn ((hs.span P hP).trans ((Ideal.span_singleton_eq_span_singleton.mpr ha.symm).trans
  (hs.span Q hQ).symm))
end
section
variable{V₀:Finset K}
section
structure Tight(N:Net Ω (Fin 5)) (t:ℚ) (G C:ℕ):Prop where
 weights:bbV N G C
 apE:∃i≤N.T,t<(i:ℚ)∧ ∃f∈N.V i,f≠0∧baF f
 c6I:∀{H u v α β},f2l N t C H→uze 3 u v α β→ ¬ afQ H u v α β
 aK5:∀{H u v α β},f2l N t G H→uze 51 u v α β→ ¬ afQ H u v α β
theorem anE (s₀ : aCO g w₀ Γ h U₁) (sc : abn h a₀ b₀) (sa : Pattern U₁ h rows)
    (hz : 0 ≤ z) (hm : asc rows z) (hw : 3*a₀ ≤ b₀*51) :
    Tight (sc.net g w₀ Γ) (z*unitC (3*h*b₀)) (3*h*a₀) (3*h*b₀) := by
  let L := sc.net g w₀ Γ
  have hh : 0 < h := by have := sc.low;omega
  refine ⟨sc.m2I _ _ _,?_,?_,?_⟩
  · have hl : rows.hHt (aha 1 0) (L.top ⊥/unitC (3*h*b₀)) := by
      refine ⟨div_nonneg (Nat.cast_nonneg _) sc.ptP.le,?_⟩
      intro i hi hr
      rw [aha,Nat.cast_zero,zero_div,sa.rank,rrt] at hr
      rw [← sc.level sa i]
      apply div_le_div_of_nonneg_right _ sc.ptP.le
      apply Nat.cast_le.mpr
      by_contra! hsmall
      rw [sa.num] at hi
      have he : L.V (b₀*(i+1)) = ⊥ :=
        bot_unique fun _ hf => by
          have hh := L.acv (Nat.mul_le_mul_left b₀ hi) hsmall hf
          rw [Submodule.mem_bot];exact hh
      have hb : drop U₁ h i ≤ finrank Ω (L.V (b₀*(i+1))) := s₀.ptX sc hi
      rw [he,finrank_bot] at hb
      rw [Nat.eq_zero_of_le_zero hb,Nat.cast_zero,mul_zero,zero_div] at hr
      exact lt_irrefl _ hr
    have bound : μ ≤ L.top ⊥/unitC (3*h*b₀) := by
      simpa using rows.integrate (N:=1) Dp (x:=fun _ => L.top ⊥/unitC (3*h*b₀))
        (fun i hi => by have : i=0 := by omega
                        subst i;exact hl)
    obtain ⟨f,hf,hn⟩ := L.umO (show (⊥ : Ideal R) ≠ ⊤ from bot_ne_top)
    exact ⟨L.top ⊥,L.top_le _,(lt_div_iff₀ sc.ptP).mp (by linarith only [bound,hm.1]),
      f,hf,by simpa using hn,sc.box _ _ _ _ hf⟩
  · intro H u v α β hf hc
    exact hf.agl (by rw [mul_comm (3*h)]) s₀ sc sa rfl hz hm le_rfl hc
  intro H u v α β hf hc
  exact hf.agl (by nlinarith only [Nat.mul_le_mul_right h hw]) s₀ sc sa rfl hz hm le_rfl hc
theorem Tight.uzk(th:Tight N t G C)(hf:f2l N t G F):
  owe slots F<93/10:=by
 have ouv:=th.aK5 hf uzA
 have ouw:=th.aK5 hf uzB
 have ouG:=th.aK5 hf uzG
 have ouO:=th.aK5 hf uzH
 have ouP:=th.aK5 hf uzI
 have ouQ:=th.aK5 hf uzJ
 have ouR:=th.aK5 hf uzK
 have ouS:=th.aK5 hf uzL
 have ouT:=th.aK5 hf uzM
 have ouU:=th.aK5 hf uzN
 have oux:=th.aK5 hf uzC
 have ouy:=th.aK5 hf uzD
 have ouz:=th.aK5 hf uzE
 have ouA:=th.aK5 hf uzF
 rw[owe,ou2,div_lt_iff₀ (by norm_num)]
 suffices 10*ou3 (wt (fsQ slots) F) (wt (fsP slots) F)<93*88024^2 by
  rw[div_mul_eq_mul_div,lt_div_iff₀ (by norm_num),mul_comm]
  exact_mod_cast this
 unfold ou3
 unfold afQ at *
 norm_num
 omega
structure reh(F:R):Prop where
 x:wt (fsQ slots) F≤8
 y:wt (fsP slots) F≤2
 second:1<wt (fsP slots) F→wt (fsQ slots) F≤1 ∧
  wt (fsT slots 0) F+11*wt (fsT slots 1) F≤42
 a:wt (fsT slots 0) F≤35000
 b:wt (fsT slots 1) F≤30
 rate:0<wt (fsP slots) F→wt (fsQ slots) F≤3 ∨
  (wt (fsQ slots) F≤5∧wt (fsT slots 1) F≤7∧wt (fsT slots 0) F≤325 ∧
   (4<wt (fsQ slots) F→wt (fsT slots 1) F=0))
theorem Tight.agu(th:Tight N t G C)(hf:f2l N t C F):reh F:=by
 have h₀:=th.c6I hf uzs
 have h₁:=th.c6I hf uzt
 have h₂:=th.c6I hf uzu
 have h₃:=th.c6I hf uzv
 have h₄:=th.c6I hf uzw
 have h₅:=th.c6I hf uzx
 have h₆:=th.c6I hf uzy
 have h₇:=th.c6I hf uzz
 unfold afQ at *
 constructor<;>omega
end
section
def lGN(N:Net Ω (Fin 5))(t:ℚ)(P:Ideal R):=
 P.IsPrime∧dim P=4∧(N.top P:ℚ)≤t
theorem lGN.obtain(he:lGN N t P):∃F:R,Prime F∧P=Ideal.span {F}:=by
 have hh:P≠ ⊥ := by
  intro h
  have hd:=he.2.1
  rw[h,pwB,Fintype.card_fin] at hd
  contradiction
 obtain⟨x,hx,hx'⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hh
 obtain⟨f,hf,hp,_⟩:=upv he.1 hx' hx
 refine⟨f,hp,(hJX (Ideal.isPrime_span_singleton_of_prime hp) he.1.ne_top
  (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf)) ?_).symm⟩
 have ht:=(NZ.bot hp.ne_zero).aFO (n:=4) (by rw[pwB,Fintype.card_fin])
 rw[bot_sup_eq] at ht
 rw[he.2.1]
 exact ht
theorem pxK(he:∀P∈A₀,lGN N t P):∃φ,Roots A₀ φ:=by
 have ht (P:Ideal R):∃F:R,P∈A₀→ Prime F∧P=Ideal.span {F}:=by
  by_cases hp:P∈A₀
  · obtain⟨F,hF,h⟩:=(he P hp).obtain
    exact⟨F,fun _=>⟨hF,h⟩⟩
  exact⟨0,fun h=>(hp h).elim⟩
 choose φ hp using ht
 exact⟨φ,fun P hP=>(hp P hP).1,fun P hP=>(hp P hP).2⟩
theorem lGN.small(he:lGN N t P)(th:Tight N t G C)
  (h:P=Ideal.span {F}):baF F:=by
 obtain⟨i,hi,hb,f,hf,hn,hs⟩:=th.apE
 have hm:=N.acv (I:=P) hi (Nat.cast_lt.mp (he.2.2.trans_lt hb)) hf
 rw[h,Ideal.mem_span_singleton] at hm
 exact bb1 hm hn hs
theorem Roots.sub{A₁:Finset (Ideal R)}(hs:Roots A₀ φ)(h:A₁⊆A₀):Roots A₁ φ:=
 ⟨fun P hP=>hs.prime P (h hP),fun P hP=>hs.span P (h hP)⟩
theorem Roots.stationary(hs:Roots A₀ φ)(he:∀P∈A₀,lGN N t P)(th:Tight N t G C):
  owe slots (∏P∈A₀,φ P)<93/10:=by
 apply th.uzk
 apply hs.force
 intro P hP
 have hp:=hs.prime P hP
 have hx:=hs.span P hP
 have hl:=he P hP
 obtain⟨i,hi⟩:=bb2 (hl.small th hx) hp
 exact pqR th.weights.valid hl.1 hp hx hl.2.2 ⟨i,hi,th.weights.high i⟩
theorem Roots.lMr(hs:Roots A₀ φ)(he:∀P∈A₀,lGN N t P)(th:Tight N t G C)
  (hm:∀P∈A₀, ¬ Fixed (φ P)):reh (∏P∈A₀,φ P):=by
 apply th.agu
 apply hs.force
 intro P hP
 have hx:=hs.span P hP
 have hl:=he P hP
 obtain⟨i,hi,hw⟩:=rqf th.weights (hl.small th hx) (hm _ hP)
 exact pqR th.weights.valid hl.1 (hs.prime P hP) hx hl.2.2 ⟨i,hi,hw.le⟩
theorem Roots.total(hs:Roots A₀ φ):
  owe slots (∏P∈A₀,φ P)= ∑P∈A₀,owe slots (φ P):=by
 induction A₀ using Finset.induction_on with
 | empty=>
  simp[owe,pvw,wt,MvPolynomial.support_one,fsQ,fsP]
 | @insert a s ha ih=>
  have hr:=hs.sub (subset_insert a s)
  have hn:=(hs.prime a (mem_insert_self _ _)).ne_zero
  rw[prod_insert ha,sum_insert ha,←ih hr]
  simp only[owe,pvw,wt,
   bcA _ (bcs slots) hn hr.pq7,
   bcA _ (bcr slots) hn hr.pq7,Nat.cast_add]
  ring
end
end
end
end
end f2k
section
open ahk.Dual (Entry Family Phase dQA val)
open ahk.Certificate (Parameters)
variable{p:Parameters}{c:Phase}{D₁:dQA}
variable{ρ:Entry}
variable{tab:aeP (val p.mass)}
variable{κ:Type}{U₀:Finset κ}{M:κ→Ideal R}{ax:κ→Bool}
variable{w t count:κ→ℚ}{u:κ→Entry}{B₀:Finset κ}
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Certificate.Data
open dZX.dZY (dZ1)
variable{g:a5j}{w₀:K}{Γ:Finset K}{h:ℕ}{U₁:Submodule a6C.L dZ1}
variable{J₁:Ideal R}{Γ':Finset K}{τ:ℚ}
open ahk.Dual (ps8 Active Frame ps7 avX Curve θ)
def dWr(x y:ℚ):=588000000000*x+56000000000*y
theorem uzh{y:ℚ}(hx:0≤x)(hy:0≤y):
  0≤dWr x y:=by unfold dWr;positivity
theorem dWs(ha:(∑i∈U₀,w i)≤1496)(hb:(∑i∈U₀,t i)≤1496):
  (∑i∈U₀,dWr (w i) (t i))≤964/1000*aae.scale:=by
 simp only[dWr,sum_add_distrib,←mul_sum,aae.scale]
 linarith only[ha,hb]
theorem uw5(q:ps8 c ρ)(hh:ρ.H≤1500)(hj:ρ.J≤1500):
  aDc ρ≤dWr ρ.H ρ.J:=by
 have hn:=q.degree
 have hi:0≤ρ.I:=mul_nonneg (mul_pos (by norm_num) Dual.hEi).le (sub_nonneg.mpr q.front)
 have hr:0≤ρ.R:=mul_nonneg (mul_pos (by norm_num) Dual.ulD).le (sub_nonneg.mpr q.sww)
 have hg:ρ.G≤3000:=by linarith only[hh,q.front]
 have hi':ρ.I≤4*Dual.B*1500:=
  mul_le_mul_of_nonneg_left (by linarith only[hh,hn]) (mul_pos (by norm_num) Dual.hEi).le
 have hr':ρ.R≤4*Dual.A*1500:=
  mul_le_mul_of_nonneg_left (by linarith only[hj,hn]) (mul_pos (by norm_num) Dual.ulD).le
 have hx:=mul_le_mul_of_nonneg_right hg hn
 have hy:=mul_le_mul_of_nonneg_right hi' hi
 have hz:=mul_le_mul_of_nonneg_right hr' hr
  -- The same degree contributes to the quadratic term and decreases I.
 have hI:ρ.I=4*Dual.B*(ρ.H-ρ.G/2):=rfl
 have hJ:ρ.R≤4*Dual.A*ρ.J:=
  mul_le_mul_of_nonneg_left (sub_le_self _ (div_nonneg hn (by norm_num))) (mul_pos (by norm_num) Dual.ulD).le
 norm_num[aDc,dWr,gc6.c,Plane.a,θ,aae.p,Dual.A,Dual.B] at hx hy hz hI hJ ⊢
 linarith only[hx,hy,hz,hI,hJ,q.front,q.height,q.reverse,hn]
def uzf(c:Phase)(D₁:dQA)(E:ℚ)
  (g:a5j)(w₀:K)(Γ:Finset K)(h:ℕ):Prop:=
 ∀{P axis ρ Γ'} {ι κ:Type} {I:Finset ι} {D:Finset κ} {sh:ι→avX} {cv:κ→ Curve},
  Host c E P axis ρ g w₀ Γ Γ' h I D sh cv →
  ρ.N*aae.scale+aDc ρ≤Γ'.card→uw1 c D₁ P ρ
end
end ahk.Geo
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
noncomputable section
namespace baw.baA
open Finset abk.Geometry
open scoped Classical
variable{σ K τ F ι:Type} [Field K][Field F][Algebra K F][Fintype σ][Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable{J P:Ideal (MvPolynomial τ F)}
variable{D E:Submodule F (MvPolynomial τ F)}
variable{n m r j t:ℕ}
variable{U:Finset ι}{T:ι→hJd τ F}
variable{v:ℕ→ι→ℚ}{c b:ℕ→ℚ}{d:ℕ→ℕ}
variable{Λ W:ℚ}{N:Net K σ}{π:MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable{z:ι→ℚ}{low:ι→ℕ→ℚ}
variable{q:ι→ℚ}{k:ι→ℕ}{a x:ℚ}{y:ℕ→ℚ}{l:ℕ}
variable{L:ι→Ideal (MvPolynomial τ F)}
variable {u S s «Z» B₀ R : ℚ} {κ : Type} [Fintype κ] {e : (Fin 3 ⊕ κ) ≃ τ}
variable{lim:κ→ℕ}{ℓ:ι→ℚ}
variable[Infinite F]
variable{μ:ℚ}{rows:ahk.aeP μ}
variable{v₀ b₀ x₀:ℚ}
section
omit [Infinite F] in
theorem fyv.after(p:fyv e lim D n R d)(he:0<v₀)
  (hl:j+1≤n)(h:ratio d (j+1)<v₀*ratio d j):
  ∀k,j≤k→k+1≤n→ ratio d (k+1)<v₀*ratio d k:=by
 intro k hk
 induction k,hk using Nat.le_induction with
 | base=>exact fun _=>h
 | succ k hk ih=>
  intro hk'
  have h₁:0<ratio d k:=div_pos (Nat.cast_pos.mpr (p.d3a.positive _ (by omega)))
   (Nat.cast_pos.mpr (p.d3a.positive 0 (Nat.zero_le _)))
  have h₂:0<ratio d (k+1):=div_pos (Nat.cast_pos.mpr (p.d3a.positive _ (by omega)))
   (Nat.cast_pos.mpr (p.d3a.positive 0 (Nat.zero_le _)))
  apply lt_of_mul_lt_mul_left _ h₁.le
  exact lt_of_le_of_lt (p.kCz k hk') (by
   linarith only[mul_lt_mul_of_pos_right (ih (by omega)) h₂])
omit [Infinite F] in
theorem fyv.interpolate(p:fyv e lim D n R d)(he:0≤v₀)(hv:v₀^n≤R)
  (i:ℕ)(hi:i≤n):v₀^i≤ratio d i:=by
 induction i with
 | zero=>rw[pow_zero,p.unit]
 | succ j ih=>
  by_contra! hc
  have he':0<v₀:=by
   rcases he.eq_or_lt with h|h
   · rw[←h,zero_pow (by omega:j+1≠0)] at hc
     exact False.elim (hc.not_ge (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
   exact h
  have hj:=ih (by omega)
  have ht:=p.after he' hi (lt_of_lt_of_le hc (by rw[pow_succ'];gcongr))
  have h:∀l,j+1≤l→l≤n→ ratio d l<v₀^l:=by
   intro l hl
   induction l,hl using Nat.le_induction with
   | base=>exact fun _=>hc
   | succ l hl ih=>
    intro hn
    rw[pow_succ']
    exact(ht l (by omega) hn).trans (mul_lt_mul_of_pos_left (ih (by omega)) he')
  exact(h n hi le_rfl).not_ge (hv.trans p.bound)
def rT8(y:ℚ)(j:ℕ):=y^(4-j)
theorem Factors.drop(hy:0≤x):Factors 5 (rT8 x) (rT8 x):=
 ⟨by simp[rT8],fun _ _=>pow_nonneg hy _,fun _ _=>pow_nonneg hy _⟩
theorem Balance.drop(ha:x₀<a)(hb:x₀≤b₀)
  (hq:∀j<5,l≤j→j<4→y (j+1)≤b₀):
  Balance 5 a x₀ y l (rT8 ((b₀-x₀)/(a-x₀))) (rT8 ((b₀-x₀)/(a-x₀))):=by
 refine⟨ha,?_,fun _ _ _ _=>le_rfl⟩
 intro j hj hl
 rcases (show j≤4 by omega).eq_or_lt with hh|hh
 · subst j
   simp[rT8]
 rw[rT8,rT8,show 4-j=4-(j+1)+1 by omega,pow_succ,mul_assoc,
  div_mul_cancel₀ _ (sub_pos.mpr ha).ne']
 exact mul_le_mul_of_nonneg_left (sub_le_sub ((min_le_right _ _).trans (hq j hj hl hh)) le_rfl)
  (pow_nonneg (div_nonneg (sub_nonneg.mpr hb) (sub_pos.mpr ha).le) _)
end
section
def uAq(s:ℚ):=1+s+s^2+s^3+s^4
theorem uAr(hx:0≤x)(hu:x≤1)
  (hv:0≤v₀)(hw:v₀≤1):
  (1-x*v₀)*((1-v₀)*uAq (x*v₀))≤1-v₀:=by
 rw[mul_left_comm]
 apply mul_le_of_le_one_right (sub_nonneg.mpr hw)
 rw[uAq,show(1-x*v₀)*(1+x*v₀+(x*v₀)^2+(x*v₀)^3+(x*v₀)^4)=1-(x*v₀)^5 by ring]
 exact sub_le_self _ (by positivity)
omit [Infinite F] in
theorem fyv.rUa(p:fyv e lim D 5 R d)(hx:0≤x)(hu:x≤1)
  (hv:0≤v₀)(hw:v₀≤1)(hr:v₀^5≤R):
  (1-x*v₀)*stream (rT8 x) 5 (ratio d)≤1-v₀:=by
 have h:=p.interpolate hv hr
 have h₀:=sub_nonneg.mpr hu
 apply le_trans _ (uAr hx hu hv hw)
 apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ((mul_le_of_le_one_right hx hw).trans hu))
 norm_num[stream,rT8,uAq,p.unit]
 have h₁:=h 1 Dp
 have h₂:=h 2 Dp
 have h₃:=h 3 Dp
 have h₄:=h 4 Dp
 have h₅:=h 5 Dp
 linarith only[mul_le_mul_of_nonneg_left h₁ h₀,
  mul_le_mul_of_nonneg_left h₂ (show 0≤x*(1-x) by positivity),
  mul_le_mul_of_nonneg_left h₃ (show 0≤x^2*(1-x) by positivity),
  mul_le_mul_of_nonneg_left h₄ (show 0≤x^3*(1-x) by positivity),
  mul_le_mul_of_nonneg_left h₅ (show 0≤x^4 by positivity)]
theorem uz7(H:hJH N π D Λ)(ht:t≤N.T)
  (p:fyv e lim (fyZ F π (N.V t)) 5 R d)
  (he:(t:ℚ)/Λ=a)(hD:D=fy4 e F lim)
  (hn:∀i∈U, ∀j∈U,L i≤L j→i=j)
  (hh:∀i∈U,boa N π D Λ (fzb 5 lim) 5 (L i) x₀ (q i) (k i) (low i))
  (hd:∀i∈U, ∀j<5,k i≤j→x₀≤low i (j+1))
  (hy:∀i∈U,low i 5≤a)
  (hq:∀i∈U, ∀j<5,k i≤j→j<4→low i (j+1)≤b₀)
  (ha:x₀≤b₀)(hb:b₀<a)
  (hv:0≤v₀)(hw:v₀≤1)(hr:v₀^5≤R):
  (1-(b₀-x₀)/(a-x₀)*v₀)*(∑i∈U,arh a x₀ (low i) (q i) (k i) 5)≤1-v₀:=by
 subst D
 have hp:=sub_pos.mpr (ha.trans_lt hb)
 have hu:=div_nonneg (sub_nonneg.mpr ha) hp.le
 have hl:(b₀-x₀)/(a-x₀)≤1:=(div_le_one hp).mpr (sub_le_sub hb.le le_rfl)
 have heq:d 0=fzb 5 lim:=p.volume
 have hc:=H.sum (z:=fun _=>x₀) (q:=q) (k:=k) (low:=low) ht p.d3a he hn
  (by rw[heq];exact hh) hd hy (Factors.drop hu)
  (fun i hi=>Balance.drop (ha.trans_lt hb) ha (hq i hi))
 exact(mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr ((mul_le_of_le_one_right hu hw).trans hl))).trans (p.rUa hu hl hv hw hr)
end
end baw.baA
end
noncomputable section
namespace baw.baA
open Finset ahk ahk.Certificate
open scoped Classical
variable{μ z x:ℚ}{rows:aeP μ}
def uAa:ℕ→ℕ:=entry 14 0x9c3a70c9c2a7089c1a7049c0a7009bfa6fc9bea6f89bda6f49bca6f09bba6ec9baa6e89b9a6e49b8a6e09b7a6dc9b6a6d89b5a6d49b4a6d09b3a6cc9b2a6c89b1a6c49b0a6c09afa6bc9aea6b89ada6b49aca6b09aba6ac9aaa6a89a9a6a49a8a6a09a7a69c9a6a6979a566939a4668f9a3668b9a266879a166839a0667f99f667b99e667699d267299c266e99b266a99a26669992662997e65d996e659995e655994e651993e64d992a648991a644990a64098fa63c98e663798d663398c662f98b662a98a26269892622988261e986e619985e615984e611983a60c982a608981a60498065ff97f65fb97e65f797d25f297c25ee97b25e9979e5e5978e5e1977a5dc976a5d897565d397465cf97365ca97225c697125c196fe5bd96ee5b896da5b496ca5af96b65ab96a65a696925a2968259d966e599965e594964a590963658b96265879612582960257d95ee57995da57495ca56f95b656b95a65669592562957e55d956e558955a554954654f953654a9522545950e54194fa53c94ea53794d653394c252e94ae529949e524948a51f947651b9462516944e511943e50c942a507941650394024fe93ee4f993da4f493ca4ef93b64ea93a24e5938e4e0937a4db93664d793524d2933e4cd932a4c893164c393024be92ee4b992da4b492c64af92b24aa929e4a5928a4a0927649b9262495924e490923a48b9226486921248191fa47c91e647791d247291be46c91aa4679196462918245d916a4589156452914244d912e4489116443910243e90ee43890da43390c242e90ae428909a423908241e906e418905a413904240e902e408901640390023fd8fee3f88fd63f28fc23ed8faa3e88f963e28f7e3dd8f6a3d78f523d28f3e3cc8f263c78f123c18efa3bb8ee63b68ece3b08eb63ab8ea23a58e8a39f8e7239a8e5e3948e4638e8e2e3898e1a3838e0237d8dea3778dd63728dbe36c8da63668d8e3608d7635b8d623558d4a34f8d323498d1a3438d0233d8cea3378cd23318cba32b8ca63268c8e3208c7631a8c5e3148c4630e8c2e3088c163018bfa2fb8be22f58bca2ef8bb22e98b9a2e38b822dd8b6a2d78b522d18b362ca8b1e2c48b062be8aee2b88ad22b18aba2ab8aa22a58a8a29e8a6e2988a562928a3e28b8a222858a0a27f89ee27889d627289ba26b89a2265898625e896e2588952251893a24b891e244890623d88ea23788ce23088b6229889a223887e21c8866215884a20f882e208881220187fa1fa87de1f387c21ed87a61e6878a1df876e1d887521d187361ca871a1c386fe1bc86e21b586c61ae86aa1a7868e1a086721998656191863a18a861e18385fe17c85e217585c616d85aa166858a15f856e15785521508532149851614184f613a84da13284ba12b849e123847e11c8462114844210c842610584060fd83e60f583ca0ee83aa0e6838a0de836a0d6834a0cf832e0c7830e0bf82ee0b782ce0af82ae0a7828e09f826e097824e08f822e087820e07f81ea07681ca06e81aa066818a05e8166055814604d8126045810203c80e203480c202b809e023807e01a805a012803600980160007ff1ff87fcdfef7fadfe67f89fdd7f65fd57f41fcc7f1dfc37ef9fba7ed5fb17eb1fa87e8df9f7e69f967e45f8c7e21f837dfdf7a7dd5f717db1f677d8df5e7d65f557d41f4b7d19f427cf5f387ccdf2f7ca9f257c81f1b7c59f117c35f087c0defe7be5ef47bbdeea7b95ee07b6ded67b45ecc7b1dec27af5eb87acdead7aa1ea37a79e997a51e8e7a25e8479fde7979d1e6f79a5e64797de597951e4f7925e4478f9e3978d1e2e78a5e237879e18784de0d781de0277f1df777c5deb7799de07769dd4773ddc9770ddbd76dddb276b1da67681d9a7651d8e7621d8275f1d7675c1d6a7591d5e7561d527531d4574fdd3974cdd2c7499d207465d137435d067401cf973cdced7399cdf7365cd27331cc572f9cb872c5caa7291c9d7259c8f7221c8271edc7471b5c66717dc587145c4a710dc3b70d1c2d7099c1f705dc107025c016fe9bf26fadbe36f71bd46f35bc56ef5bb66eb9ba66e79b976e3db876dfdb776dbdb676d7db576d39b466cf9b366cb5b256c75b146c31b036bedaf26ba9ae16b61acf6b19abe6ad5aac6a8da9a6a45a8769f9a7569b1a626965a4f6919a3c68cda29687da166831a0267e19ee67919da673d9c566ed9b0669999b664598665ed970659995b654194464e592e648d917643190063d18e963758d163158b962b18a0625188761ed86e6185854611d83a60b581f60498045fdd7e95f6d7cd5ef97b05e897935e117755d997575d1d7385ca17185c216f85b9d6d75b196b55a916925a0566f597564b58e162558495ff57ad5d857115af566958555c155a551152e545d50053a14d052e149f521946c5145436506d3ff4f893c44e993884da13474c993044b812bc4a5d270492121f47d11c7466116844d5100432108e413d00d3f18f7a3c9cecd39a4df935e4ce230a8b37270c000
def uAk(j:ℕ):=(uAa j:ℚ)/10000
theorem uAb:hJ8 1024 (fun j=>decide
  (uAa j^5*1024≤10000^5*j∧uAa j≤10000))=true:=by decide+kernel
theorem uAc:8526957≤bbK 1024 uAa:=by decide+kernel
theorem uAl(j:ℕ)(hj:j<1024):(uAk j)^5≤aha 1024 j∧uAk j≤1:=by
 have h:=of_decide_eq_true (hJ9.mp uAb _ hj)
 rw[uAk,div_pow,aha]
 constructor
 · rw[div_le_div_iff₀ (by norm_num) (by norm_num),mul_comm (j:ℚ)]
   exact_mod_cast h.1
 rw[div_le_one (by norm_num)]
 exact_mod_cast h.2
theorem uzW(f:ℕ→ℚ)(x:ℚ):
  (∑j∈range 1024,f j/x)=(∑j∈range 1024,f j)/x:=by
 simp only[div_eq_mul_inv,sum_mul]
theorem uAm: ∑j∈range 1024,(1-uAk j)≤1024*(1673/10000:ℚ):=by
 have hh:(8526957:ℚ)≤ ∑j∈range 1024,(uAa j:ℚ):=by
  have h:=uAc
  rw[bbL] at h
  exact_mod_cast h
 simp only[sum_sub_distrib,uAk,uzW,sum_const,card_range,nsmul_eq_mul]
 push_cast
 linarith only[hh]
theorem rT9{y:ℚ}(hz:0≤z)(hx:0≤x)(hy:0≤y)
  (h:∀i<rows.n,z<rows.level i→ ∀v:ℚ,0≤v→v≤1→v^5<rows.R i →
   (rows.level i-z)*x≤(1-v)*y):(μ-z)*x≤1673/10000*y:=by
 rcases hx.eq_or_lt with h₀|h₀
 · rw[←h₀,mul_zero];positivity
 let width:=fun j=>z+(1-uAk j)*y/x
 have hh:∀j<1024,rows.hHt (aha 1024 j) (width j):=by
  intro j hj
  have hv:=uAl j hj
  have hp:=div_nonneg (mul_nonneg (sub_nonneg.mpr hv.2) hy) hx
  refine⟨add_nonneg hz hp,?_⟩
  intro i hi hR
  rcases le_or_gt (rows.level i) z with he|he
  · exact he.trans (le_add_of_nonneg_right hp)
  exact sub_le_iff_le_add'.mp ((le_div_iff₀ h₀).mpr (h i hi he _ (by unfold uAk;positivity)
   hv.2 (hv.1.trans_lt hR)))
 have he:=rows.integrate (by decide:0<1024) hh
 simp only[width,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,uzW] at he
 push_cast at he
 have hh':=(le_div_iff₀ h₀).mp (sub_le_iff_le_add'.mpr he)
 rw[←sum_mul] at hh'
 linarith only[hh',mul_le_mul_of_nonneg_right uAm hy]
end baw.baA
end
section
section
noncomputable section
namespace baw.baA
open Finset abk.Geometry
open scoped Classical
variable{σ K τ F ι:Type} [Field K][Field F][Algebra K F][Fintype σ][Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable{J P:Ideal (MvPolynomial τ F)}
variable{D E:Submodule F (MvPolynomial τ F)}
variable{n m r j t:ℕ}
variable{U:Finset ι}{T:ι→hJd τ F}
variable{v:ℕ→ι→ℚ}{c b:ℕ→ℚ}{d:ℕ→ℕ}
variable{Λ W:ℚ}{N:Net K σ}{π:MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable{z:ι→ℚ}{low:ι→ℕ→ℚ}
variable{q:ι→ℚ}{k:ι→ℕ}{a x:ℚ}{y:ℕ→ℚ}{l:ℕ}
variable{L:ι→Ideal (MvPolynomial τ F)}
variable {u S s «Z» B₀ R : ℚ} {κ : Type} [Fintype κ] {e : (Fin 3 ⊕ κ) ≃ τ}
variable{lim:κ→ℕ}{ℓ:ι→ℚ}
variable[Infinite F]
variable{μ:ℚ}{rows:ahk.aeP μ}
variable{v₀ b₀ x₀:ℚ}
variable{y₀:ι→ℚ→ℕ→ℚ}
theorem Focus.m0p(h:Focus N π e lim Λ 5 rows)
  (hn:∀i∈U, ∀j∈U,L i≤L j→i=j)
  (hh:∀a>b₀, ∀i∈U,boa N π (fy4 e F lim) Λ (fzb 5 lim) 5
   (L i) x₀ (q i) (k i) (y₀ i a))
  (hd:∀a>b₀, ∀i∈U, ∀j<5,k i≤j→x₀≤y₀ i a (j+1))
  (hy:∀a>b₀, ∀i∈U,y₀ i a 5≤a)
  (hq:∀a>b₀, ∀i∈U, ∀j<5,k i≤j→j<4→y₀ i a (j+1)≤b₀)
  (ha:x₀≤b₀)(hb:0≤b₀)
  (ho:∀i∈U,0≤ℓ i)
  (hg:∀a>b₀, ∀i∈U,(a-x₀)*ℓ i≤arh a x₀ (y₀ i a) (q i) (k i) 5):
  (μ-b₀) * ∑i∈U,ℓ i≤1673/10000*max 0 (1-(b₀-x₀)*∑i∈U,ℓ i):=by
 apply rT9 (rows:=rows) hb (sum_nonneg ho) (le_max_left _ _)
 intro i hi h₀ v hv hw hr
 obtain⟨t,d,ht,he,hs⟩:=h.axa _ hi ((pow_nonneg hv 5).trans_lt hr)
 have hp:=uz7 h.hE4 ht hs he rfl hn (hh _ h₀) (hd _ h₀) (hy _ h₀)
  (hq _ h₀) ha h₀ hv hw hr.le
 have h₁:=sub_pos.mpr (ha.trans_lt h₀)
 have hq₀:=div_nonneg (sub_nonneg.mpr ha) h₁.le
 have hq₁:=(div_le_one h₁).mpr (sub_le_sub h₀.le (le_refl x₀))
 have h₂:=sub_nonneg.mpr ((mul_le_of_le_one_right hq₀ hw).trans hq₁)
 have hc:=(mul_le_mul_of_nonneg_left (sum_le_sum (hg _ h₀)) h₂).trans hp
 rw[←mul_sum,←mul_assoc] at hc
 have heq:(1-(b₀-x₀)/(rows.level i-x₀)*v)*(rows.level i-x₀) =
   rows.level i-x₀-(b₀-x₀)*v:=by
  rw[sub_mul,one_mul,mul_right_comm,div_mul_cancel₀ _ h₁.ne']
 rw[heq] at hc
 refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right 0 _) (sub_nonneg.mpr hw))
 linarith only[hc]
end baw.baA
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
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
open ahk.Dual (Entry Family Phase dQA val)
open ahk.Certificate (Parameters)
variable{p:Parameters}{c:Phase}{D₁:dQA}
variable{ρ:Entry}
variable{tab:aeP (val p.mass)}
variable{κ:Type}{U₀:Finset κ}{M:κ→Ideal R}{ax:κ→Bool}
variable{w t count:κ→ℚ}{u:κ→Entry}{B₀:Finset κ}
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Certificate.Data
open dZX.dZY (dZ1)
variable{g:a5j}{w₀:K}{Γ:Finset K}{h:ℕ}{U₁:Submodule a6C.L dZ1}
variable{J₁:Ideal R}{Γ':Finset K}{τ:ℚ}
section
variable{b₁ m:ℕ}
local notation "whole" => AlgHom.id Ω R
section
def house:ℚ:=20*Dual.A*Dual.B*Dual.V
def rON(P:Ideal R)(d:ℕ):=deg P utV/88024^d
def puv(b₁ G C d:ℕ):=C^b₁*G^(5-d-b₁)
def rSr(b₁:ℕ)(E:ℚ)(P:Ideal R)(d:ℕ):=
 rON P d/(house*E^(5-d-b₁))
theorem rPY:0<house:=by norm_num[house,Dual.A,Dual.B,Dual.V]
theorem rYj(P:Ideal R)(d:ℕ):0≤rON P d:=
 div_nonneg (rO6 (hFj ..) _) (by positivity)
theorem rUS(he:0<E):0≤rSr b₁ E P d:=
 div_nonneg (rYj ..) (mul_pos rPY (pow_pos he _)).le
theorem rYV:(fzb 5 aEO:ℚ)=house*88024^5:=by
 norm_num[fzb,Nat.factorial,Fin.prod_univ_two,house,Dual.A,Dual.B,Dual.V,aEO]
theorem rYT(hs:kCp G C E)(hd:d+b₁≤5):
  rSr b₁ E P d*(fzb 5 aEO:ℚ)/(unitC C)^(5-d)*puv b₁ G C d =
   deg P utV:=by
 rw[rSr,rON,puv,rYV,baw.avW.factor]
 push_cast
 rw[hs.ratio,mul_pow,mul_pow]
 have hc:=hs.pos
 have he:=hs.aaS
 have hm:=rPY
 have he₁:(C:ℚ)^(5-d)=C^b₁*C^(5-d-b₁):=
  by rw[←pow_add,show b₁+(5-d-b₁)=5-d by omega]
 have he₂:(88024:ℚ)^5=88024^d*88024^(5-d):=
  by rw[←pow_add,show d+(5-d)=5 by omega]
 rw[he₁,he₂]
 field_simp
def aS6(τ a:ℚ):ℕ→ℚ
| 1=>hGU
| 2=>start
| 3=>τ
| 4=>uwQ
| _=>a
def fRZ:ℕ→ℚ
| 0=>0
| 1=>hGU
| _=>start
structure pua(N:Net Ω (Fin 5)) (C:ℕ) (P:Ideal R) (d:ℕ) (τ:ℚ):Prop where
 prime:P.IsPrime
 psC:dim P=d
 lower:middle≤τ
 upper:τ≤uwQ
 top:age N C P≤fRZ d
 above:∀J:Ideal R,J.IsPrime→J<P→dim J<5→aS6 τ 0 (dim J)≤age N C J
theorem pua.site(hl:pua N C P d τ)(hs:kCp G C E)(hd:d+b₁≤5)
  (hq:Nonempty (pud N whole P 5 (puv b₁ G C d)))(a:ℚ):
  boa N whole utV (unitC C) (fzb 5 aEO) 5 P (fRZ d) (rSr b₁ E P d) d
   (aS6 τ a):=by
 refine⟨hl.psC,rUS hs.aaS,⟨_,hq,(rYT hs hd).le⟩,hl.top,?_⟩
 intro J hj hJ hu
 have hv:=hl.above J hj hJ hu
 have hd':=hHz hj hJ hl.prime.ne_top
 have hv':1≤dim J:=by omega
 change aS6 τ a (dim J)≤age N C J
 have he:aS6 τ a (dim J)=aS6 τ 0 (dim J):=by interval_cases he:dim J<;>rfl
 rw[he];exact hv
theorem pua.raw(hl:pua N C P d τ)(q:bbV N G C)(hd:d≤5):
  Nonempty (pud N whole P 5 (puv 0 G C d)):=by
 letI:=hl.prime.comap whole
 refine pwD (u:=univ) (pwJ ..) hl.prime q.valid (pwM _ _) (fun i _=>q.high i)
  (by change dim P≤_;simp[hl.psC,hd]) (r:=0) rfl (Fintype.card_fin _) ?_
 change pwF N.w univ*G^((univ:Finset (Fin 5)).card-dim P)≤_
 simp[pwF,hl.psC,puv]
theorem pua.both(hl:pua N C P d τ)(q:bbV N G C)(hd:d≤3)
  (ht:dQI P):Nonempty (pud N whole P 5 (puv 2 G C d)):=by
 obtain⟨Q,_⟩:=q.two (pwJ ..) hl.prime ht (hl.psC.le.trans hd) (n:=5) (r:=0) rfl rfl
 change pud N whole P 5 (C*C*G^(3-dim P)) at Q
 rw[puv,pow_two,show 5-d-2=3-d by omega,←hl.psC]
 exact⟨Q⟩
end
section
theorem uAn(q:bbV N G C):pwF N.w ∅ = G^3*C*C:=by
 have h₀:N.w 0=G:=q.jet 0
 have h₁:N.w 1=G:=q.jet 1
 have h₂:N.w 2=G:=q.jet 2
 simp[pwF,Fin.prod_univ_succ,h₀,h₁,h₂,q.first,q.second]
 ring
theorem ne1(q:bbV N G C)(i:Fin 5):
  pwF N.w {i}≤puv 1 G C 1:=by
 have he:=rYQ N.w (show i∈({i}:Finset (Fin 5)) by simp)
 rw[erase_singleton,uAn q] at he
 apply le_of_mul_le_mul_right _ q.pos
 apply(Nat.mul_le_mul_left _ (q.low i)).trans
 rw[←he,puv,show 5-1-1=3 by decide,pow_one]
 exact le_of_eq (by ring)
theorem pua.pxS(hl:pua N C P 1 τ)(q:bbV N G C):
  Nonempty (pud N whole P 5 (puv 1 G C 1)):=by
 let:=hl.prime.comap whole
 obtain⟨v,hv,hsize,_⟩:=a6K.complete bb9
  (pwM (bb3 (P.comap whole)) N.w) N.bound (fun i _=>q.high i)
  (by rw[bb6];change dim P≤_;simp[hl.psC])
 rw[bb6] at hsize
 have hh:v.card=1:=hsize.trans hl.psC
 obtain⟨i,he⟩:=card_eq_one.mp hh
 refine pwD (pwJ ..) hl.prime q.valid hv (fun i _=>q.high i) hsize.ge
  (r:=0) rfl (Fintype.card_fin _) ?_
 rw[hsize,Nat.sub_self,pow_zero,mul_one,he]
 exact ne1 q i
end
section
def puz(d:ℕ)(τ:ℚ):=
 match d with
 | 0=>hGU*start*τ*uwQ
 | 1=>(start-hGU)*(τ-hGU)*(uwQ-hGU)
 | _=>(τ-start)*(uwQ-start)
theorem pus:0<hGU:=by norm_num[hGU]
theorem ajc:hGU<start:=by norm_num[hGU,start,Dual.val,Dual.unit,Certificate.rat]
theorem uAd:0<uwQ:=
 pus.trans (ajc.trans (uwV.trans (uwP.trans aiN)))
theorem puA(ht:middle≤τ)(d:ℕ):0<puz d τ:=by
 have h₁:=pus
 have h₂:=h₁.trans ajc
 have h₃:=h₂.trans (uwV.trans_le ht)
 have h₄:=uAd
 have hv:=sub_pos.mpr ajc
 have hw:=sub_pos.mpr (ajc.trans (uwV.trans_le ht))
 have hx:=sub_pos.mpr (ajc.trans (uwV.trans (uwP.trans aiN)))
 have hy:=sub_pos.mpr (uwV.trans_le ht)
 have hz:=sub_pos.mpr (uwV.trans (uwP.trans aiN))
 unfold puz;split<;>positivity
theorem puu(hd:d≤2):fRZ d≤uwQ:=by
 have h₀:=uAd.le
 have h₁:=(uwV.trans (uwP.trans aiN)).le
 have h₂:=ajc.le.trans h₁
 interval_cases d<;>assumption
theorem aL8(hd:d≤2)(ht:middle≤τ)(ha:uwQ<a)
  (j:ℕ)(hj:j<5)(hl:d≤j):fRZ d≤aS6 τ a (j+1):=by
 have h₀:=pus.le
 have h₁:=ajc.le
 have h₂:=uwV.le.trans ht
 have h₃:=uwV.le.trans (uwP.le.trans aiN.le)
 have h₄:=ha.le
 interval_cases d<;>interval_cases j<;>simp[fRZ,aS6]<;>linarith
theorem under(ht:τ≤uwQ)(j:ℕ)(hj:j<4):aS6 τ a (j+1)≤uwQ:=by
 have h₁:=(uwV.trans (uwP.trans aiN)).le
 have h₂:=ajc.le.trans h₁
 interval_cases j<;>first | exact ht | exact h₁ | exact h₂ | exact le_refl _
theorem puy(hd:d≤2)(ht:τ≤uwQ)(ha:uwQ<a)(x:ℚ):
  (a-fRZ d)*(x*puz d τ)=arh a (fRZ d) (aS6 τ a) x d 5:=by
 have h₁:=(uwV.trans (uwP.trans aiN)).le.trans ha.le
 have h₂:=ajc.le.trans h₁
 interval_cases d <;>
  simp[puz,fRZ,aS6,arh,min_eq_right h₁,min_eq_right h₂,
   min_eq_right (ht.trans ha.le),min_eq_right ha.le]<;>ring
end
section
theorem fAB.hGe(ss:fAB N G C E p tab)(sd:kDB p c E)
  (hd:d≤2)(hb:d+b₁≤5)(hn:Set.InjOn M U₀)
  (hl:∀i∈U₀,pua N C (M i) d (t i))
  (hp:∀i∈U₀,Nonempty (pud N whole (M i) 5 (puv b₁ G C d))):
  (∑i∈U₀,rON (M i) d*puz d (t i))≤2310/1000*(house*E^(5-d-b₁)):=by
 have hh (i) (hi:i∈U₀):=mul_nonneg (rUS (b₁:=b₁) (d:=d) (P:=M i) ss.scale.aaS)
  (puA (hl i hi).lower d).le
 have hk:=ss.five.m0p (L:=M) (U:=U₀) (b₀:=uwQ) (x₀:=fRZ d)
  (q:=fun i=>rSr b₁ E (M i) d) (k:=fun _=>d) (y₀:=fun i=>aS6 (t i))
  (ℓ:=fun i=>rSr b₁ E (M i) d*puz d (t i))
  (by
   intro i hi j hj h
   exact hn hi hj (hJX (hl i hi).prime (hl j hj).prime.ne_top h
    (by rw[(hl i hi).psC,(hl j hj).psC])))
  (fun a _ i hi=>(hl i hi).site ss.scale hb (hp i hi) a)
  (fun _ ha i hi=>aL8 hd (hl i hi).lower ha)
  (fun _ _ _ _=>le_rfl)
  (fun _ _ i hi j _ _=>under (hl i hi).upper j)
  (puu hd) uAd.le hh
  (fun _ ha i hi=>(puy hd (hl i hi).upper ha _).le)
 have hu:=(mul_le_mul_of_nonneg_right (sub_le_sub sd.minimum (le_refl uwQ))
  (sum_nonneg hh)).trans hk
 have hu':(∑i∈U₀,rSr b₁ E (M i) d*puz d (t i))≤2310/1000:=by
  have he:val 12238600-uwQ=6290140/100000000:=by
   norm_num[uwQ,start,Dual.val,Dual.unit,Certificate.rat]
  have hx:5698460/100000000≤uwQ-fRZ d:=by
   interval_cases d<;>norm_num[fRZ,uwQ,start,hGU,Dual.val,Dual.unit,Certificate.rat]
  rw[he] at hu
  rcases max_choice (0:ℚ) (1-(uwQ-fRZ d)*∑i∈U₀,rSr b₁ E (M i) d*puz d (t i)) with h|h <;>
   rw[h] at hu<;>linarith only[hu,mul_le_mul_of_nonneg_right hx (sum_nonneg hh)]
 simp only[rSr,div_mul_eq_mul_div,←sum_div] at hu'
 exact(div_le_iff₀ (mul_pos rPY (pow_pos ss.scale.aaS _))).mp hu'
theorem fAB.uz4(ss:fAB N G C E p tab)(sd:kDB p c E)
  (hd:d≤2)(hb:d+b₁≤5)(hn:Set.InjOn M U₀)
  (hl:∀i∈U₀,pua N C (M i) d middle)
  (hp:∀i∈U₀,Nonempty (pud N whole (M i) 5 (puv b₁ G C d))):
  (∑i∈U₀,rON (M i) d)≤2310/1000*(house*Dual.E₁^(5-d-b₁))/puz d middle:=by
 have h:=ss.hGe (t:=fun _=>middle) sd hd hb hn hl hp
 rw[←sum_mul] at h
 apply(le_div_iff₀ (puA le_rfl d)).mpr
 exact h.trans (mul_le_mul_of_nonneg_left
  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ss.scale.aaS.le sd.high _) rPY.le)
  (by norm_num))
end
section
open Algebra
open MvPolynomial (aeval)
variable{v v':K}
def bhv(g:a5j)(w v:K):Ideal R:=RingHom.ker (aeval (R:=Ω) (point g w v))
theorem ptB(g:a5j)(w v:K):(bhv g w v).IsPrime:=RingHom.ker_isPrime _
theorem rSk(g:a5j)(w v:K):dim (bhv g w v)=0:=by
 let φ:=(aeval (R:=Ω) (point g w v):R →ₐ[Ω] Ω)
 let J:=RingHom.ker φ
 let f:=Ideal.Quotient.liftₐ J φ (fun _ h=>h)
 have hg:Function.Injective f:=by
  apply(injective_iff_map_eq_zero f).mpr
  intro x hx
  obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
 have he:=trdeg_le_of_injective f hg
 rw[rPr (RingHom.ker_isPrime φ),show trdeg Ω Ω=0 from trdeg_eq_zero] at he
 exact Nat.eq_zero_of_le_zero (show dim J≤0 by exact_mod_cast he)
def ptx(i:Fin 5)(x:Fin 5→Ω):=MvPolynomial.X i-MvPolynomial.C (x i)
theorem pty(x:Fin 5→Ω)(i:Fin 5):
  ptx i x∈RingHom.ker (aeval (R:=Ω) x):=by
 simp[RingHom.mem_ker,ptx]
theorem bhw(g:a5j)(w:K):Function.Injective (bhv g w):=by
 intro v v' he
 have hv:ptx 3 (point g w v)∈bhv g w v':=by rw[←he];exact pty _ _
 apply npV g w
 simp only[bhv,RingHom.mem_ker,ptx,map_sub,MvPolynomial.aeval_X,MvPolynomial.aeval_C,
  Algebra.algebraMap_self_apply,sub_eq_zero] at hv
 exact hv.symm
theorem pw3(g:a5j)(w v:K):dQI (bhv g w v):=by
 refine⟨_,pty (point g w v) 3,_,pty (point g w v) 4,?_⟩
 norm_num[bhv,ptx,RingHom.mem_ker,MvPolynomial.pderiv_X_of_ne]
theorem r5I(hp:P.IsPrime):1≤deg P utV:=by
 have hh:0<deg P utV:=pta hp.ne_top (hFj ..) (pwH slots Ω aEO)
 unfold deg mixed at hh ⊢
 have hcast:(0:ℤ)<symbol P (List.replicate (dim P) utV):=by exact_mod_cast hh
 exact_mod_cast (show(1:ℤ)≤ symbol P (List.replicate (dim P) utV) by omega)
theorem fAB.points(ss:fAB N G C E p tab)(sd:kDB p c E)
  (hl:∀v∈Γ,pua N C (bhv g w₀ v) 0 middle):
  (Γ.card:ℚ)≤5802/1000*aae.scale:=by
 have hh:=ss.uz4 (M:=bhv g w₀) (d:=0) (b₁:=2) sd Dp Dp
  (bhw g w₀).injOn hl (fun v hv=>(hl v hv).both ss.weights Dp (pw3 ..))
 calc
  (Γ.card:ℚ)= ∑_∈Γ,(1:ℚ):=by simp
  _≤ ∑v∈Γ,rON (bhv g w₀ v) 0:=sum_le_sum fun i _=>by simpa[rON] using r5I (ptB g w₀ i)
  _≤_:=hh.trans (by norm_num[puz,house,Dual.A,Dual.B,Dual.E₁,Dual.V,uwQ,
   hGU,middle,start,Dual.val,Dual.unit,Certificate.rat,aae.scale])
end
section
theorem pua.of_child(hp:Child P k)
  (ht:hHr N C P k start (val p.gap) Dual.gap (τ-start))
  (sd:kDB p c E)(hn:middle≤τ)(hm:τ≤d3c):
  pua N C P (k+1) τ:=by
 refine⟨hp.prime,hp.size,hn,hm.trans aiN.le,?_,?_⟩
 · have hh:=ht.1
   have hk:=hp.small
   interval_cases k
   · have he:kCr start Dual.gap 0=fRZ 1:=by
      norm_num[kCr,start,Dual.gap,fRZ,hGU,Dual.val,Dual.unit,Certificate.rat]
     exact hh.trans he.le
   exact hh
 intro J hj hJ hd
 have hd':=hHz hj hJ hp.prime.ne_top
 rw[hp.size] at hd'
 have he:2≤dim J:=by omega
 interval_cases hj':dim J
 · exact ht.2.2.2 _ hj hJ hj'
 · apply le_trans _ (ht.2.2.1 _ hj hJ hj')
   change τ≤ start+(τ-start);linarith
 exact(add_le_add_right sd.first start).trans (ht.2.1 _ hj hJ hj')
theorem r5F(hp:dim P=1):
  rON P 1=hGH P+Dual.A*gdJ P+Dual.B*hGL P:=by
 have h₀:hEW ([]:List System):=by simp[hEW]
 rw[rON,deg,hp,List.replicate_succ,List.replicate_zero,rPc,
  pto h₀ hp.le (hDM.mul (geD.pow _)) hGD,
  pto h₀ hp.le hDM geD]
 unfold hGH gdJ hGL Dual.A Dual.B
 push_cast;ring
theorem r5G(hp:dim P=1)(hn:middle≤τ):
  urP P τ≤600000000/(uwQ-hGU)*(rON P 1*puz 1 τ):=by
 have h₁:0≤gdJ P:=ggN hp.le
 have h₂:0≤hGL P:=gdM (l:=[T]) (by simpa[hEW] using hGD) hp.le
 have he:=uwY hn
 have hu:=mul_le_mul_of_nonneg_right he h₁
 have hv:=mul_le_mul_of_nonneg_right he h₂
 unfold urP aae.error
 rw[r5F hp]
 change _≤_*(_*((start-hGU)*hG2 τ*(uwQ-hGU)))
 norm_num[uwQ,hGU,start,Dual.val,Dual.unit,Certificate.rat,Dual.A,Dual.B] at *
 linarith only[hu,hv,h₁,h₂]
theorem fAB.uz8(ss:fAB N G C E p tab)(sd:kDB p c E)
  (hn:Set.InjOn M U₀)
  (hl:∀i∈U₀,pua N C (M i) 1 (t i))
  (hp:∀i∈U₀,dQI (M i)):
  (∑i∈U₀,urP (M i) (t i))≤2048/1000*aae.scale:=by
 have h:=ss.hGe (d:=1) (b₁:=2) sd Dp Dp hn hl
  (fun i hi=>(hl i hi).both ss.weights Dp (hp i hi))
 have hh:=h.trans (mul_le_mul_of_nonneg_left
  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ss.scale.aaS.le sd.high _) rPY.le)
  (by norm_num))
 apply(sum_le_sum (s:=U₀) (fun i hi=>r5G (hl i hi).psC (hl i hi).lower)).trans
 rw[←mul_sum]
 have he:=ajc.trans (uwV.trans (uwP.trans aiN))
 exact(mul_le_mul_of_nonneg_left hh (div_nonneg (by norm_num) (sub_pos.mpr he).le)).trans
  (by norm_num[house,Dual.A,Dual.B,Dual.E₁,Dual.V,uwQ,hGU,start,
    Dual.val,Dual.unit,Certificate.rat,aae.scale])
end
section
theorem uAt(he:0<E)(hl:E≤Dual.E₁)(hp:hEX P)(hn:middle≤τ):
  hF4 P≤50000000000*kEI.cfa E Dual.gap (τ-start) P 1:=by
 change hFx P+800000*hF3 P≤50000000000*((τ-start)*
  ((hF3 P+Dual.A*hFx P)/(4*Dual.A*Dual.V*E)))
 rw[←mul_div_assoc,←mul_div_assoc]
 have h₀:=Dual.ulD
 have h₁:=Dual.hHe
 have h₂:=hF5 hp.size.le
 have h₃:=rQR hp.size.le
 apply(le_div_iff₀ (by positivity)).mpr
 apply le_trans (mul_le_mul_of_nonneg_left
  (mul_le_mul_of_nonneg_left hl (show 0≤4*Dual.A*Dual.V by positivity)) (by positivity))
 apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (uwW hn)
  (add_nonneg h₃ (mul_nonneg h₀.le h₂))) (by norm_num))
 norm_num[Dual.A,Dual.V,Dual.E₁]
 linarith only[h₂,h₃]
theorem fAB.uAu(ss:fAB N G C E p tab)(sd:kDB p c E)
  (hn:Set.InjOn M U₀)(hp:∀i∈U₀,hEX (M i))
  (hl:∀i∈U₀,hHr N C (M i) 1 start (val p.gap) Dual.gap (t i-start))
  (ho:∀i∈U₀,middle≤t i)(hm:∀i∈U₀,t i≤d3c):
  (∑i∈U₀,hF4 (M i))≤3/1000*aae.scale:=by
 have h:=kEI.kCH (d₀:=fun _=>1) (t:=fun i=>t i-start)
  (M:=M) (z:=start) (U₀:=U₀) ss.weights ss.scale ss.kEH.gap Dual.ulZ.le ss.right
  (by
   intro i hi j hj he
   exact hn hi hj (hJX (hp i hi).prime (hp j hj).prime.ne_top he
    (by rw[(hp i hi).size,(hp j hj).size])))
  (fun i hi=>Or.inr ⟨rfl,hp i hi⟩) hl
  (fun i hi=>le_trans (by norm_num) (uwW (ho i hi))) (fun i hi=>sd.upper (hm i hi))
 apply(sum_le_sum (s:=U₀) (fun i hi=>uAt ss.scale.aaS sd.high (hp i hi) (ho i hi))).trans
 rw[←mul_sum]
 exact(mul_le_mul_of_nonneg_left (sd.cap h) (by norm_num)).trans (by norm_num[aae.scale])
theorem fAB.uz5(ss:fAB N G C E p tab)(sd:kDB p c E)
  (hn:Set.InjOn M U₀)(hl:∀i∈U₀,pua N C (M i) 1 middle):
  (∑i∈U₀,rON (M i) 1)≤3394194809504:=
 (ss.uz4 (d:=1) (b₁:=1) sd Dp Dp hn hl
  (fun i hi=>(hl i hi).pxS ss.weights)).trans (by
   norm_num[puz,hGU,start,middle,uwQ,Dual.val,Dual.unit,Certificate.rat,house,
    Dual.A,Dual.B,Dual.V,Dual.E₁])
theorem fAB.uz6(ss:fAB N G C E p tab)(sd:kDB p c E)
  (hn:Set.InjOn M U₀)(hl:∀i∈U₀,pua N C (M i) 2 middle):
  (∑i∈U₀,rON (M i) 2)≤9800914346:=
 (ss.uz4 (d:=2) (b₁:=0) sd Dp Dp hn hl
  (fun i hi=>(hl i hi).raw ss.weights Dp)).trans (by
   norm_num[puz,hGU,start,middle,uwQ,Dual.val,Dual.unit,Certificate.rat,house,
    Dual.A,Dual.B,Dual.V,Dual.E₁])
end
end
section
open ahk.Dual (ps8 Active Frame ps7 avX Curve θ)
variable{J₀ I₀:Finset (Ideal R)}{f:Ideal R→Finset K}
section
def nX8(J:Ideal R):=dim J-1
def uAp(I₀:Finset (Ideal R)):=I₀.filter fun J=>nX8 J=1
def nXY(I₀:Finset (Ideal R)):=I₀.filter fun J=>nX8 J≠1
def uz3(E τ:ℚ)(J:Ideal R):=
 kEw.cfa E Dual.gap (τ-start) J (nX8 J)
def uz2(τ:ℚ)(J:Ideal R):=
 if nX8 J=1 then hF4 J else urP J τ
def uAo(f:Ideal R→Finset K)(J:Ideal R):avX:=
 if q:dim J≤2 then hF6 J q (f J).card else ⟨0,0,0,le_rfl,le_rfl,le_rfl⟩
def uzZ(f:Ideal R→Finset K)(τ:ℚ)(J:Ideal R):Curve:=
 if q:dim J≤1 then uwL J q τ (f J).card else ⟨0,0,le_rfl,le_rfl⟩
structure uzU(N:Net Ω (Fin 5)) (C:ℕ) (p:Parameters)
  (g:a5j)(w₀:K)(Γ:Finset K)(I₀:Finset (Ideal R))(f:Ideal R→Finset K)
  (t:Ideal R→ℚ):Prop where
 antichain:∀i∈I₀, ∀j∈I₀,i≤j→i=j
 child:∀i∈I₀,Child i (nX8 i)
 d5e:∀i∈I₀,hHr N C i (nX8 i) start (val p.gap) Dual.gap (t i-start)
 high:∀i∈I₀,t i≤d3c
 low:∀i∈I₀,middle<t i
 afs:∀i∈I₀,On g w₀ i (f i)
 sub:∀i∈I₀,f i⊆Γ
variable{t₀:Ideal R→ℚ}
theorem uzU.trim(q:uzU N C p g w₀ Γ I₀ f t₀)(hs:J₀⊆I₀)
  {u:Ideal R→ℚ}(he:∀i∈J₀,t₀ i=u i):
  uzU N C p g w₀ Γ J₀ f u:=by
 refine⟨fun i hi j hj=>q.antichain i (hs hi) j (hs hj),fun i hi=>q.child i (hs hi),?_,?_,?_,
  fun i hi=>q.afs i (hs hi),fun i hi=>q.sub i (hs hi)⟩
 · intro i hi;rw[←he i hi];exact q.d5e i (hs hi)
 · intro i hi;rw[←he i hi];exact q.high i (hs hi)
 intro i hi;rw[←he i hi];exact q.low i (hs hi)
theorem uzU.top(q:uzU N C p g w₀ Γ I₀ f t₀)(h:J∈uAp I₀):
  hEX J∧hHr N C J 1 start (val p.gap) Dual.gap (t₀ J-start):=by
 obtain⟨hi,hh⟩:=mem_filter.mp h
 have ht:=q.d5e J hi
 have hc:=q.child J hi
 rw[hh] at hc ht
 exact⟨(hc.resolve_left (by omega)).2,ht⟩
theorem uzU.aLs(q:uzU N C p g w₀ Γ I₀ f t₀)(h:J∈nXY I₀):
  Line J∧hHr N C J 0 start (val p.gap) Dual.gap (t₀ J-start):=by
 obtain⟨hi,hh⟩:=mem_filter.mp h
 have ht:=q.d5e J hi
 have hc:=q.child J hi
 have he:=(hc.resolve_right (fun h=>hh h.1))
 rw[he.1] at ht
 exact⟨he.2,ht⟩
theorem uzU.hFR(q:uzU N C p g w₀ Γ I₀ f t₀)(he:0<E)(h:J∈I₀):
  0≤uz3 E (t₀ J) J:=
 kEw.hFR he Dual.ulZ.le (sub_nonneg.mpr (uwV.trans (q.low J h)).le) (q.child J h)
theorem uzY(hd:dim J=1)(hn:middle≤τ):0≤urP J τ:=by
 have h₀:0≤hG2 τ:=le_trans (by norm_num) (uwY hn)
 have h₁:0≤hGL J:=gdM (l:=[T]) (by simpa[hEW] using hGD) hd.le
 have h₂:=ggN hd.le
 have h₃:=hGJ hd.le
 unfold urP aae.error
 positivity
theorem uzU.uz9(q:uzU N C p g w₀ Γ I₀ f t₀)(h:J∈I₀):
  0≤uz2 (t₀ J) J:=by
 unfold uz2
 split
 next he=>exact hG1 (q.top (h:=mem_filter.mpr ⟨h,he⟩)).1.size.le
 next he=>exact uzY (q.aLs (h:=mem_filter.mpr ⟨h,he⟩)).1.size (q.low J h).le
theorem uzU.ajE(q:uzU N C p g w₀ Γ I₀ f t₀)
  (ss:fAB N G C E p tab)(sd:kDB p c E):
  (∑i∈I₀,uz2 (t₀ i) i)≤2051/1000*aae.scale:=by
 have hl:=ss.uz8 (U₀:=nXY I₀) (M:=id) (t:=t₀) sd Function.injective_id.injOn
  (fun i hi=>pua.of_child (k:=0) (.inl ⟨rfl,(q.aLs hi).1⟩) (q.aLs hi).2 sd
   (q.low i (mem_filter.mp hi).1).le (q.high i (mem_filter.mp hi).1))
  (fun i hi=>(q.aLs hi).1.asH)
 have hs:=ss.uAu (U₀:=uAp I₀) (M:=id) (t:=t₀) sd Function.injective_id.injOn
  (fun i hi=>(q.top hi).1) (fun i hi=>(q.top hi).2)
  (fun i hi=>(q.low i (mem_filter.mp hi).1).le) (fun i hi=>q.high i (mem_filter.mp hi).1)
 rw[show(∑i∈I₀,uz2 (t₀ i) i) =
  (∑i∈uAp I₀,hF4 i) + ∑i∈nXY I₀,urP i (t₀ i) by
   simp only[uAp,nXY,uz2,Finset.sum_filter,←sum_add_distrib]
   exact sum_congr rfl (by intro i _;by_cases hi:nX8 i=1<;>simp[hi])]
 exact(add_le_add hs hl).trans (by norm_num[aae.scale])
theorem uzU.kCH(q:uzU N C p g w₀ Γ I₀ f t₀)
  (ss:fAB N G C E p tab)(sd:kDB p c E):
  a6H tab start (val p.gap) Dual.gap (∑i∈I₀,uz3 E (t₀ i) i):=
 kEw.kCH (M:=id) (d₀:=nX8) (t:=fun i=>t₀ i-start) ss.weights ss.scale
  ss.kEH.gap Dual.ulZ.le ss.left q.antichain q.child q.d5e
  (fun i hi=>sub_nonneg.mpr (uwV.trans (q.low i hi)).le)
  (fun i hi=>sd.upper (q.high i hi))
end
section
theorem uAs(I:Finset (Ideal R))(F:Ideal R→ℚ):
  (∑i∈uAp I,F i)+(∑i∈nXY I,F i)= ∑i∈I,F i:=
 sum_filter_add_sum_filter_not I (fun i=>nX8 i=1) F
theorem uzU.pay(q:uzU N C p g w₀ Γ I₀ f (fun _=>τ))(E:ℚ):
  ((∑J∈uAp I₀,(uAo f J).q E τ)+(∑J∈nXY I₀,(uzZ f τ J).q E τ)) =
  ∑J∈I₀,uz3 E τ J:=by
 rw[←uAs I₀ (uz3 E τ)]
 congr 1
 · refine sum_congr rfl fun J h=> ?_
   rw[uAo,dite_eq_left (q.top h).1.size.le,uz3,show nX8 J=1 from (mem_filter.mp h).2]
   change (τ-start)*(hFY J+Dual.B*hFx J)/(4*Dual.B*Dual.V*E) =
    (τ-start)*((hFY J+Dual.B*hFx J)/(4*Dual.B*Dual.V*E))
   rw[←mul_div_assoc]
 refine sum_congr rfl fun J h=> ?_
 have hp:=(q.aLs h).1.size
 rw[uzZ,dite_eq_left hp.le,uz3,show nX8 J=0 by rw[nX8,hp]]
 change hG2 τ*Dual.gap*gdJ J/(4*Dual.B*Dual.V*E*E) =
  (τ-start+Dual.gap)*Dual.gap*(gdJ J/(4*Dual.B*Dual.V*E^2))
 rw[uwX,←mul_div_assoc,pow_two,mul_assoc (4*Dual.B*Dual.V)]
theorem uzU.amu(q:uzU N C p g w₀ Γ I₀ f (fun _=>τ)):
  (∑J∈I₀,((f J).card:ℚ)) ≤
   ((∑J∈uAp I₀,(uAo f J).N)+(∑J∈nXY I₀,(uzZ f τ J).N))*aae.scale +
   ∑J∈I₀,uz2 τ J:=by
 rw[←uAs I₀ (uz2 τ),←uAs I₀ (fun i=>((f i).card:ℚ)),add_mul,
  add_add_add_comm ( _*aae.scale),sum_mul,sum_mul,←sum_add_distrib,←sum_add_distrib]
 apply add_le_add<;>apply sum_le_sum
 · intro J h
   have hp:=(q.top h).1.size.le
   rw[uAo,dite_eq_left hp,uz2,ite_eq_left (show nX8 J=1 from (mem_filter.mp h).2)]
   exact srC ..
 intro J h
 have hp:=(q.aLs h).1.size.le
 rw[uzZ,dite_eq_left hp,uz2,ite_eq_right (show nX8 J≠1 from (mem_filter.mp h).2)]
 exact npu ..
theorem uzU.alloc(q:uzU N C p g w₀ Γ I₀ f (fun _=>ρ.t))
  (ss:fAB N G C E p tab)(sd:kDB p c E)(pk:Packet g w₀ Γ h)(ht:ujQ c h)
  (hQ:ρ.Q= ∑J∈I₀,uz3 E ρ.t J)
  (hx:middle<ρ.t→ρ.N=0 ∨
   ρ.N*aae.scale+(∑J∈I₀,uz2 ρ.t J)≤ ∑J∈I₀,((f J).card:ℚ)):
  ps7 c E ρ (uAp I₀) (nXY I₀) (uAo f) (uzZ f ρ.t):=by
 refine⟨?_,?_,?_,fun _=>((q.pay E).trans hQ.symm).le⟩
 · intro J h ha
   have hi:J∈I₀:=(mem_filter.mp h).1
   obtain⟨hs,hl⟩:=q.top h
   have hm:=q.high J hi
   obtain⟨hj,hz⟩:=ss.sizes sd hs hl hm ha.le
   rw[uAo,dite_eq_left hs.size.le]
   exact hs.hFM (ss.uk9 sd hs hl hm ha) hj hz (q.afs J hi) pk ht (q.sub J hi) sd.agx sd.high ha
 · intro J h ha
   have hi:J∈I₀:=(mem_filter.mp h).1
   obtain⟨hs,hl⟩:=q.aLs h
   rw[uzZ,dite_eq_left hs.size.le]
   exact ss.curve sd hs hl (q.high J hi) ha.le (q.afs J hi) pk ht (q.sub J hi)
 intro ha
 rcases hx ha with h₀|hb
 · rw[h₀]
   exact add_nonneg (sum_nonneg fun i _=>(uAo f i).afs)
    (sum_nonneg fun i _=>(uzZ f ρ.t i).afs)
 exact le_of_mul_le_mul_right (le_of_add_le_add_right (hb.trans q.amu)) aae.gj8
end
section
variable{t₀:Ideal R→ℚ}
def uzV(N:Net Ω (Fin 5))(C:ℕ)(P:Ideal R):=
 if P= ⊥ then d3c else max start (age N C P)
def hGo(P:Ideal R):Bool:=decide (dim (psN P)=3)
def uAf(E:ℚ)(P:Ideal R):=
 if P= ⊥ then 0 else kEv.aav E (hGo P) P
def uAg(l:hEU)(E:ℚ)(P:Ideal R):=
 if P= ⊥ then 0 else l.a9j E (hGo P) P
def uz0(E:ℚ)(P:Ideal R):=
 dWr (uAg kEw E P) (uAg kEI E P)
def alf(n ajE:ℚ):=max 0 ((n-ajE)/aae.scale)
def uz1(P:Ideal R)(E τ:ℚ)(Γ':Finset K)(I₀:Finset (Ideal R)):Entry:=
 ⟨.base,τ,alf Γ'.card (uz0 E P+∑i∈I₀,uz2 τ i),
  ∑i∈I₀,uz3 E τ i,uAf E P,uAg kEw E P,uAg kEI E P⟩
structure uzT(N:Net Ω (Fin 5)) (C:ℕ) (p:Parameters) (g:a5j) (w₀:K)
  (Γ:Finset K)(P:Ideal R)(τ:ℚ)(Γ':Finset K)
  (I₀:Finset (Ideal R))(f:Ideal R→Finset K):Prop where
 regular:P≠ ⊥ → Parent P (hGo P)
 a4b:P≠ ⊥ → lGN N C P start (val p.gap) τ
 uzX:τ=uzV N C P
 high:τ≤d3c
 ground:On g w₀ P Γ'
 sub:Γ'⊆Γ
 all:uzU N C p g w₀ Γ I₀ f (fun _=>τ)
 aCG:∀i∈I₀,P≤ i
 covers:middle<τ→(Γ'.card:ℚ)≤ ∑i∈I₀,((f i).card:ℚ)
theorem Parent.pwW(hp:Parent P axis):hGo P=axis:=by
 cases axis<;>simp[hGo,hp.jets]
theorem Parent.uAe(hp:Parent P axis):P≠ ⊥ := by
 intro h
 have hx:=hp.size
 rw[h,pwB,Fintype.card_fin] at hx
 contradiction
theorem hEU.abu(l:hEU)(hs:0<E)(hp:Parent P axis):
  kEv.aav E axis P/2≤l.a9j E axis P:=by
 change akY axis E*a7k P/2≤akY axis E*(a7k P/2+l.I P/(4*l.β))
 rw[mul_div_assoc]
 apply mul_le_mul_of_nonneg_left _ (mult_pos hs _).le
 have hi:0≤l.I P:=div_nonneg
  (gdM ((hDS hDM l.gu).cons hDM) hp.size.le) (by norm_num)
 exact le_add_of_nonneg_right (div_nonneg hi (mul_pos (by norm_num) l.β_pos).le)
theorem uAi{x y:ℚ}(hx:0≤x)(hy:0≤y):
  alf x y*aae.scale≤x:=by
 apply(le_div_iff₀ aae.gj8).mp
 exact max_le (div_nonneg hx aae.gj8.le)
  (div_le_div_of_nonneg_right (sub_le_self _ hy) aae.gj8.le)
theorem uAj{x y:ℚ}(h:alf x y≠0):alf x y*aae.scale+y≤x:=by
 have he:0<alf x y:=lt_of_le_of_ne (le_max_left _ _) (Ne.symm h)
 have hp:0<(x-y)/aae.scale:=(lt_max_iff.mp he).resolve_left (lt_irrefl _)
 rw[alf,max_eq_right hp.le,div_mul_cancel₀ _ aae.gj8.ne',sub_add_cancel]
theorem uAh(x y:ℚ):x≤alf x y*aae.scale+y:=
 sub_le_iff_le_add.mp ((div_le_iff₀ aae.gj8).mp (le_max_right _ _))
end
end
end ahk.Geo
end
end
end
end
section
noncomputable section
namespace a6D.fsz
open Finset Polynomial
open scoped Classical
variable{F α κ ι:Type*} [Field F]{U:Finset α}{I:Finset ι}{e:ℕ}
/-- Evaluate an augmented row at the solution with last coordinate one. -/
def fsL(p:α→ Poly F)(z:α):Rows F →ₗ[F] F where
 toFun r:=r (p z,1)
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
theorem fsM(p:α→ Poly F)(z:α):fsL p z≠0:=by
 intro h
 have ha:=DFunLike.congr_fun h (LinearMap.snd F (Poly F) F)
 exact one_ne_zero (show(1:F)=0 from ha)
theorem fsH
  (original:α→κ→Rows F)(p:α→ Poly F)(pt:α→F)(pin msg:ι→F)
  (hpt:Set.InjOn pt ↑U)(hpin:Set.InjOn pin ↑I)
  (hdist:Set.InjOn (fun z=>(p z).val) ↑U)
  (hpol:∀ℓ:Rows F →ₗ[F] F, ∀w, ∃P:Polynomial F,P.natDegree≤e ∧
   ∀z∈U,ℓ (original z w)=P.eval (pt z))
  (horig:∀z∈U, ∀w,original z w (p z,1)=0):
  Rule (fun z i=>(p z).val.eval (pin i)=msg i) I e (Module.finrank F (Rows F))
   (rowRank F original (fsE pin msg)) U:=by
 apply fsJ original (fsE pin msg) (fsL p) (fun z _=>fsM p z) horig
 · intro z _ i _
   change ((p z).val.eval (pin i)=msg i)↔fsE pin msg i (p z,1)=0
   rw[fsF,one_mul,sub_eq_zero]
 · have hdeg (z:α) (_:z∈U):(p z).val.natDegree≤132407:=
    natDegree_le_iff_degree_le.mpr (mem_degreeLE.mp (p z).property)
   exact fsN (fun z=>(p z).val) pin msg hdeg hdist hpin (fun _ _ _ _ h=>h)
 · intro S hs hn z hz B hb hdrop
   have hi:Set.InjOn pin ↑S:=fun _ ha _ hb=>hpin (hs ha) (hs hb)
   have h:=fsI F original (fsE pin msg) pt U e hpt hpol S
    (fsG pin msg S hi hn) z hz B hb hdrop
   rw[fsK] at h
   exact h
end a6D.fsz
end
end
section
noncomputable section
namespace a6D.fsz
open Finset Polynomial
open scoped Classical
variable{F E α ι:Type*} [Field F][Field E][Algebra F E]
 [CharP F 2130706433]{I:Finset ι}{U:Finset α}{e:ℕ}
theorem fsS(φ:F[X] →ₐ[F] E)(hφ:Function.Injective φ)
  (A B C D:E[X])(f:α→F[X])(pt:α→F)(pin msg:ι→F)
  (hn:I.card=262144)(hpt:Set.InjOn pt ↑U)(hpin:Set.InjOn pin ↑I)
  (hdist:Set.InjOn f ↑U)(hd:∀z∈U,(f z).natDegree≤132407)
  (he:0<e)(ha:A.natDegree≤e)(hb:B.natDegree≤e)
  (hc:C.natDegree≤e)(hd':D.natDegree≤e)
  (hA:∀z∈U,A.eval (algebraMap F E (pt z))≠0)
  (hode:∀z∈U,
   A.eval (algebraMap F E (pt z))*φ (hasseDeriv 2 (f z)) +
   B.eval (algebraMap F E (pt z))*φ ((f z).derivative) +
   C.eval (algebraMap F E (pt z))*φ (f z)+D.eval (algebraMap F E (pt z))=0)
  (hm:∀z∈U,178276≤(I.filter fun i=>(f z).eval (pin i)=msg i).card):
  U.card≤432409*e:=by
 let p:α→ Poly F:=fun z=>
  if hz:z∈U then
   ⟨f z,mem_degreeLE.mpr (natDegree_le_iff_degree_le.mp (hd z hz))⟩ else 0
 have hp (z:α) (hz:z∈U):(p z).val=f z:=by simp only[p,dif_pos hz]
 have hinj:Set.InjOn (fun z=>(p z).val) ↑U:=by
  intro x hx y hy h
  exact hdist hx hy ((hp x hx).symm.trans (h.trans (hp y hy)))
 have hpol (ℓ:Rows F →ₗ[F] F) (w:Module.Dual F E):
   ∃P:F[X],P.natDegree≤e∧ ∀z∈U,
    ℓ (fsY φ A B C D pt z w)=P.eval (pt z):=by
  obtain⟨P,hP,hp'⟩:=fsZ φ A B C D pt ha hb hc hd' ℓ w
  exact⟨P,hP,fun z _=>hp' z⟩
 have horig (z:α) (hz:z∈U) (w:Module.Dual F E):
   fsY φ A B C D pt z w (p z,1)=0:=by
  change w (A.eval (algebraMap F E (pt z))*φ (hasseDeriv 2 (p z).val) +
   B.eval (algebraMap F E (pt z))*φ (p z).val.derivative +
   C.eval (algebraMap F E (pt z))*φ (p z).val +
   D.eval (algebraMap F E (pt z))*algebraMap F E 1)=0
  rw[map_one,mul_one,hp z hz,hode z hz,map_zero]
 have h:=fsH (fsY φ A B C D pt) p pt pin msg hpt hpin hinj hpol horig
 apply h.card hn he
 · intro z hz
   simpa only[hp z hz] using hm z hz
 intro z hz
 rw[fs0]
 exact fsX φ hφ (b:=B.eval (algebraMap F E (pt z)))
  (c:=C.eval (algebraMap F E (pt z))) (d:=D.eval (algebraMap F E (pt z))) (hA z hz)
end a6D.fsz
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo
open baw baw.baA abk.Geometry Finset
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open a6C (L a7X)
open scoped Classical
private theorem fsU(g:a5j)(w z:K):
  point g w z 4=(point g w z 3)^2130706433:=by
 rw[aum,arP,←map_sub,←map_sub,←map_sub]
 exact map_pow label (z-w) 2130706433
theorem fsR(Γ:Finset K)(r:I→K)(g:a5j)(w:K)(H:R)(a b:ℕ)
  (ha:wt (fsT slots 0) H≤a)(hb:wt (fsT slots 1) H≤b)
  (hap:a<2130706433)(he:0<a+2130706433*b)
  (hx:wt (fsQ slots) H≤1)(hy:wt (fsP slots) H=2)
  (hh:∀z∈Γ,MvPolynomial.aeval (point g w z) H=0)
  (hi:Set.InjOn g (Γ:Set K))(hd:∀z∈Γ,(g z).natDegree≤132407)
  (hm:∀z∈Γ,178276≤(marks r (g z)).card):
  Γ.card≤500000*a+1000000000000000*b:=by
 have hs (d:Fin 5 →₀ ℕ) (h:d∈H.support):
   d 0+d 1+d 2≤1∧d 3≤a∧d 4≤b:=
  ⟨(le_sup (f:=fsQ slots) h).trans hx,
   (le_sup (f:=fsT slots 0) h).trans ha,(le_sup (f:=fsT slots 1) h).trans hb⟩
 have hw:∃d∈H.support,d 2=1:=by
  by_contra! hv
  have hl:wt (fsP slots) H≤1:=by
   refine Finset.sup_le fun d h=> ?_
   change d 1+2*d 2≤1
   have:=(hs d h).1
   have:=hv d h
   omega
  omega
 obtain⟨A,B,C,D,hA,h₀,h₁,h₂,h₃,h₄⟩:=
  a6D.fsz.fsO H hap hs hw
 letI:Algebra K Ω:=label.toAlgebra
 let m:=(algebraMap dVZ Ω).comp ((algebraMap (Polynomial L) dVZ).comp
  (Polynomial.mapRingHom (algebraMap K L)))
 let φ:Polynomial K →ₐ[K] Ω:={
  m with
  commutes':=by
   intro x
   change algebraMap dVZ Ω (algebraMap (Polynomial L) dVZ
    ((Polynomial.C x).map (algebraMap K L)))=label x
   rw[Polynomial.map_C];rfl }
 have hφ:Function.Injective φ:=
  (algebraMap dVZ Ω).injective.comp
   ((IsFractionRing.injective (Polynomial L) dVZ).comp
    (Polynomial.map_injective _ (algebraMap K L).injective))
 let pt:K→K:=fun z=>z-w
 have hp:Function.Injective pt:=fun _ _ h=>sub_left_inj.mp h
 let U:=Γ.filter fun z=>A.eval (label (pt z))≠0
 have hu:U⊆Γ:=filter_subset _ _
 have hexc:(Γ \ U).card≤a+2130706433*b:=by
  have hn:=label.injective.comp hp
  rw[←card_image_of_injective (Γ \ U) hn]
  apply le_trans _ h₀
  apply Polynomial.card_le_degree_of_subset_roots
  intro y hy'
  obtain⟨z,hz,rfl⟩:=mem_image.mp hy'
  apply(Polynomial.mem_roots hA).mpr
  by_contra hn'
  exact(mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,hn'⟩)
 have hcar:(univ:Finset I).card=262144:=card_univ.trans IRSProfile.card_index
 have hgood:U.card≤432409*(a+2130706433*b):=by
  apply a6D.fsz.fsS φ hφ A B C D g pt P1.node r hcar hp.injOn
   P1.node.injective.injOn (hi.mono (show U⊆Γ from hu)) (fun z hz=>hd z (hu hz))
   he h₀ h₁ h₂ h₃
  · exact fun z hz=>(mem_filter.mp hz).2
  · intro z hz
    have hpower:point g w z 4=(point g w z 3)^2130706433:=
     fsU g w z
    have h:=hh z (hu hz)
    rw[h₄ _ hpower] at h
    have hW:point g w z 2=φ (Polynomial.hasseDeriv 2 (g z)):=by
     change algebraMap dVZ Ω (algebraMap (Polynomial L) dVZ
      (Polynomial.hasseDeriv 2 ((g z).map (algebraMap K L))))=_
     rw[Polynomial.hasseDeriv_map];rfl
    have hZ:point g w z 1=φ (g z).derivative:=by
     change algebraMap dVZ Ω (algebraMap (Polynomial L) dVZ
      (((g z).map (algebraMap K L)).derivative))=_
     rw[Polynomial.derivative_map];rfl
    rw[hW,hZ] at h
    exact h
  · intro z hz
    apply(hm z (hu hz)).trans
    apply Finset.card_le_card
    intro i hi'
    unfold marks at hi'
    exact(@Finset.mem_filter I _ (fun _=>Classical.propDecidable _) _ i).mpr
     ⟨Finset.mem_univ i,(Finset.mem_filter.mp hi').2⟩
 have hc:=card_sdiff_add_card_eq_card hu
 omega
end ahk.Geo
end
end
