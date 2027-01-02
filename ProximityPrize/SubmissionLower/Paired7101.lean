import ProximityPrize.SubmissionLower.LegacyPart214
import ProximityPrize.SubmissionLower.Query7108
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
set_option linter.all false
set_option Elab.async false
/- Moved unchanged from the Estuary series at 39db4b51 to shorten the import path. -/
set_option linter.unusedSectionVars false
/- Scale71 -/
section
set_option autoImplicit false
/- Two-pole bound at 178469 hits adapted from ScaleNum73 and ScaleTight73. -/
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
namespace pxU
def mFJ:=(2130706433:ℕ)^6
def mF1:=137259514797812246
def mF0(b:ℕ):=17*178469+50*b
def mFZ(b a:ℕ):=25*(262144+mF0 b)+25*mF0 b-625*(131071+b-a)
theorem mHd(n H:ℕ):abe 25 H n 17 0=153*n*(H+1):=by
 rw[mHe,mul_zero,add_zero,show(∑i:Fin 17,(17-i.val))=153 by decide+kernel]
theorem mHf(b H p:ℕ)(h:25*p≤H):mFI 25 H b 25 p=325*b*(H+1)+2925*b*p:=by
 exact mFE (t:=2600) h Kq Kq Kq
theorem mG7(E d H:ℕ):
  26*E*(H+1)≤abd 25 E d H+325*d*(H+1):=
 mG6 (M:=25) Kq E d H
theorem mGE(b a H:ℕ)
  (hh:25*2130706433≤H)
  (hc:153*262144*(H+1)+(325*b*(H+1)+2925*b*1+
    (325*b*(H+1)+2925*b*2130706433))+325*(131071+b-a)*(H+1)<26*mF0 b*(H+1)):
  mFC 25 (mF0 b) (131071+b-a) H 262144 17 b 25 1 b 2130706433:=by
 rw[mFC,mHd,mHf b H 1 (by omega),mHf b H _ hh]
 exact Nat.add_lt_add_iff_right.mp (hc.trans_le (mG7 ..))
def Covers(b a H:ℕ):=
  mFk 2130706433 mFJ mF1 262144 b 178469
   (131071+b-a) 17 25 25 (mF0 b) H (mFZ b a)
theorem upper{b a:ℕ}(hl:12246≤b+a)(hu:b+a≤15091):
  ∃H,Covers b a H:=by
 by_cases h12500:12500≤b+a
 · refine⟨400000000000,mGE _ _ _ (by decide) ?_,?_,?_,by decide,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only[mFJ,mF1,mF0,mFZ,mGk]<;>omega
 by_cases h12300:12300≤b+a
 · refine⟨460000000000,mGE _ _ _ (by decide) ?_,?_,?_,by decide,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only[mFJ,mF1,mF0,mFZ,mGk]<;>omega
 by_cases h12266:12266≤b+a
 · refine⟨480000000000,mGE _ _ _ (by decide) ?_,?_,?_,by decide,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only[mFJ,mF1,mF0,mFZ,mGk]<;>omega
 by_cases h12250:12250≤b+a
 · refine⟨485000000000,mGE _ _ _ (by decide) ?_,?_,?_,by decide,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only[mFJ,mF1,mF0,mFZ,mGk]<;>omega
 by_cases h12247:12247≤b+a
 · refine⟨485500000000,mGE _ _ _ (by decide) ?_,?_,?_,by decide,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only[mFJ,mF1,mF0,mFZ,mGk]<;>omega
 refine⟨485700000000,mGE _ _ _ (by decide) ?_,?_,?_,by decide,?_,?_,?_,?_,?_,?_⟩ <;>
   simp only[mFJ,mF1,mF0,mFZ,mGk]<;>omega
end pxU
end abk.Polar
end
noncomputable section
namespace abk.a5m.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark abk.Protocol
open a6J.a6M (p σ dN5)
open scoped Classical
open cfN abk.Polar
variable{g:a5j}{t:Finset K}{a b:ℕ}
variable{w:K}{B V:Polynomial K}{r:I→K}{F:a5j}
namespace Chord
theorem pJq(h:Chord r g t B V F a w)(hm:∀z∈t,178469≤(marks r (g z)).card){s:Finset K}(hs:s⊆t):∃u:Polynomial K,
  Instance mFp u g s 178469 (131071+B.natDegree-a):=by
 let u:=Lagrange.interpolate univ (P1.node:I→K) r
 refine⟨u,h.inj.mono hs,fun z hz=>h.degree z (hs hz),?_⟩
 intro z hz
 let T:=marks r (g z)
 refine⟨T.image (P1.node:I→K),image_mono _ (subset_univ T),?_,?_⟩
 · rw[card_image_of_injective _ P1.node.injective]
   exact hm z (hs hz)
 intro x hx
 obtain⟨j,hj,rfl⟩:=mem_image.mp hx
 exact(mem_filter.mp hj).2.trans
  (Lagrange.eval_interpolate_at_node r P1.node.injective.injOn (mem_univ _)).symm
theorem pJr(h:Chord r g t B V F a w)(hmass:∀z∈t,178469≤(marks r (g z)).card)(hl:137259514797812248≤t.card)
  {m s M E H e:ℕ}
  (hc:mFk 2130706433 pxU.mFJ 137259514797812246 262144
   B.natDegree 178469 (131071+B.natDegree-a) m s M E H e):False:=by
 obtain⟨u,hu,he⟩:=Finset.exists_subset_card_eq (show 137259514797812246≤t.card by omega)
 obtain⟨U,ht⟩:=h.pJq hmass hu
 have hv:Fintype.card K=pxU.mFJ:=ieN.C64.ieY
 have hm:(mGM B V F w).D.natDegree=(primary B V F w).D.natDegree:=
  aNB _
 have hq:mFk p (Fintype.card K) u.card mFp.card
   (primary B V F w).D.natDegree 178469 (131071+B.natDegree-a) m s M E H e:=by
  rw[mGU,hv,he]
  exact hc
 exact mGK ht (h.mGn hu) (h.mGO hu) h.sep
  h.mGm h.mGN hm hq
theorem pJv(h:Chord r g t B V F a w)(hl:137259514797812248≤t.card)
  (hm:∀z∈t,178469≤(marks r (g z)).card):B.natDegree+a≤12245:=by
 by_contra! hb
 obtain⟨H,hc⟩:=pxU.upper hb (h.mGL hl)
 exact h.pJr hm hl hc
end Chord
end abk.a5m.Orbit
end
end
section
set_option maxHeartbeats 950000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.Polar.pxZ
open Polynomial Finset
open scoped Polynomial Classical
/- ScaleBoardDet73 -/
section
variable{m t:ℕ}{R:Type*} [CommRing R]{π:R}{P Q:R[X]}
def cost(m t:ℕ)(j:Fin (m+m)):ℕ:=
 j.addCases (fun l:Fin m=>t-l.val) (fun l:Fin m=>t-l.val)
theorem pJh(ht:t≤ m): ∑j,cost m t j=t*(t+1):=by
 rw[Fin.sum_univ_add]
 simp only[cost,Fin.addCases_left,Fin.addCases_right,←mul_two]
 exact Tangent.triangle ht
def exponent(m t:ℕ)(σ:Equiv.Perm (Fin (m+m)))(j:Fin (m+m)):ℕ:=
 2*t-(σ j).val-cost m t j
theorem total(ht:t≤ m)(σ:Equiv.Perm (Fin (m+m))):
  t^2≤ ∑j,exponent m t σ j:=by
 have he: ∑j,(2*t-(σ j).val)≤ ∑j,(exponent m t σ j+cost m t j):=
  sum_le_sum fun _ _=>by unfold exponent;omega
 rw[Equiv.sum_comp σ (fun i=>2*t-i.val),sum_add_distrib,pJh ht] at he
 have hh:=Tangent.triangle (n:=m+m) (u:=2*t) (by omega)
 nlinarith
theorem entry(hp:∀i,π^(t-i)∣P.coeff i)(hq:∀i,π^(t-i)∣Q.coeff i)
  (σ:Equiv.Perm (Fin (m+m)))(j:Fin (m+m)):
  π^(exponent m t σ j)∣P.sylvester Q m m (σ j) j:=by
 induction j using Fin.addCases with
 | left l=>
  simp only[sylvester,Matrix.of_apply,Fin.addCases_left,Set.mem_Icc,
   exponent,cost]
  split
  · exact(pow_dvd_pow π (by omega)).trans (hq _)
  exact dvd_zero _
 | right l=>
  simp only[sylvester,Matrix.of_apply,Fin.addCases_right,Set.mem_Icc,
   exponent,cost]
  split
  · exact(pow_dvd_pow π (by omega)).trans (hp _)
  exact dvd_zero _
theorem square(ht:t≤ m)
  (hp:∀i,π^(t-i)∣P.coeff i)(hq:∀i,π^(t-i)∣Q.coeff i):
  π^(t^2)∣resultant P Q m m:=by
 rw[resultant,Matrix.det_apply]
 apply dvd_sum
 intro σ _
 have hd: ∏j,π^(exponent m t σ j)∣ ∏j,P.sylvester Q m m (σ j) j:=
  prod_dvd_prod_of_dvd _ _ fun j _=>entry hp hq σ j
 rw[prod_pow_eq_pow_sum] at hd
 have hu:=(pow_dvd_pow π (total ht σ)).trans hd
 rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hh | hh<;>simpa[hh] using hu
end
/- ScaleBoardRows73 -/
section
variable{A:Type*} [CommRing A]{π U l:A[X]}{y:A}
  {q:Polynomial (Polynomial A)}{t:ℕ}
theorem aHm(q:Polynomial (Polynomial A))(y:A):
  taylor (C y) (ly8 (speed A) q)=ly8 (speed A) (taylor (C y) q):=by
 let:Differential A[X]:=⟨speed A⟩
 have hc (b:A[X]):ly8 (speed A) (C b)=C (speed A b):=
  Differential.mapCoeffs_C b
 have hx:ly8 (speed A) Polynomial.X=0:=Differential.mapCoeffs_X
 have he:=rule (e:=ly8 (speed A)) (d:=speed A) hc q (Polynomial.X+C (C y))
 rw[map_add,hx,hc,lAQ,derivative_C,map_zero,add_zero,mul_zero,add_zero] at he
 rw[taylor_apply,taylor_apply]
 simpa only[algebraMap_eq,eval_map,comp] using he.symm
theorem pyR(hp:∀i,π^(t-i)∣(taylor (C y) q).coeff i)(j:ℕ):
  π^(t-j-1)∣(taylor (C y) (ly8 (speed A) q)).coeff j:=by
 rw[aHm,ly9,lAQ]
 exact pow_sub_one_dvd_derivative_of_pow_dvd (hp j)
theorem pyS(hp:∀i,π^(t-i)∣(taylor (C y) q).coeff i)(j:ℕ):
  π^(t-j-1)∣(taylor (C y) (derivative q)).coeff j:=by
 have he:taylor (C y) (derivative q)=derivative (taylor (C y) q):=by
  rw[taylor_apply,taylor_apply,Polynomial.derivative_comp,derivative_add,derivative_X,
   derivative_C,add_zero,one_mul]
 rw[he,coeff_derivative,Nat.sub_sub]
 exact dvd_mul_of_dvd_left (hp (j+1)) _
theorem restore(hl:π∣l)(hp:∀i,π^(t-i-1)∣(taylor (C y) q).coeff i)(j:ℕ):
  π^(t-j)∣(taylor (C y) (C l*q)).coeff j:=by
 rw[taylor_mul,taylor_C,coeff_C_mul]
 apply(pow_dvd_pow π (show t-j≤t-j-1+1 by omega)).trans
 rw[pow_succ']
 exact mul_dvd_mul hl (hp j)
theorem target(hu:π∣C y-U)(hp:∀i,π^(t-i-1)∣(taylor (C y) q).coeff i)
  (j:ℕ):π^(t-j)∣(taylor (C y) ((Polynomial.X-C U)*q)).coeff j:=by
 rw[taylor_mul,map_sub,taylor_X,taylor_C,add_sub_assoc,←map_sub,add_mul,coeff_add]
 apply dvd_add
 · cases j with
   | zero=>simp
   | succ j=>
    rw[coeff_X_mul,←Nat.sub_sub]
    exact hp j
 rw[←taylor_C (C y) (C y-U),←taylor_mul]
 exact restore hu hp j
end
/- ScaleBoardSeed73 -/
section
variable{A:Type*} [CommRing A]{π U l:A[X]}{y:A}
  {q:Polynomial (Polynomial A)}{t m:ℕ}
theorem afd{B:Type*} [CommRing B]{p:B[X]}{v b:B}(j:ℕ)
  (hp:b^(t-j)∣(taylor v p).coeff j):
  (C b)^(t-j)∣(taylor (C v) (p.map C)).coeff j:=by
 rw[←map_taylor,coeff_map,←map_pow]
 exact map_dvd C hp
theorem rows{B:Type*} [CommRing B]{a b c:B[X]}{r v:B}
  (ha:∀i,r^(t-i)∣(taylor v a).coeff i)
  (hb:∀i,r^(t-i)∣(taylor v b).coeff i)
  (hc:∀i,r^(t-i)∣(taylor v c).coeff i)(j:ℕ):
  (C r)^(t-j)∣(taylor (C v) (cubic a b c 0)).coeff j:=by
 simp only[cubic,Polynomial.map_zero,zero_mul,add_zero,map_add,taylor_mul,taylor_C,
  coeff_add,coeff_mul_C]
 exact dvd_add (dvd_add (afd j (ha j)) (dvd_mul_of_dvd_left (afd j (hb j)) _))
  (dvd_mul_of_dvd_left (afd j (hc j)) _)
theorem pys[IsDomain A](he:q.natDegree=m)(hm:0< m)(ht:t≤ m)
  (hl:π∣l)(hu:π∣C y-U)(hp:∀i,π^(t-i)∣(taylor (C y) q).coeff i):
  C (π^(t^2))∣seed m l U q:=by
 have hd:=natDegree_derivative_le q
 rw[he] at hd
 have he':=(natDegree_map_eq_of_injective C_injective q).trans he
 have hc:(cubic ((Polynomial.X-C U)*derivative q) (C l*ly8 (speed A) q)
   (C l*derivative q) 0).natDegree≤ m:=by
  apply lzo
  · apply natDegree_mul_le.trans
    rw[natDegree_X_sub_C]
    omega
  · exact(natDegree_C_mul_le ..).trans ((lzb _ _).trans_eq he)
  · exact(natDegree_C_mul_le ..).trans (hd.trans (Nat.sub_le ..))
  simp
 rw[seed,fAl,output,←Tangent.shift he' hc (C (C y)),map_pow]
 exact square ht (fun j=>afd j (hp j))
  (rows (target hu (pyS hp)) (restore hl (pyR hp)) (restore hl (pyS hp)))
end
end abk.Polar.pxZ
end
end
/- ScaleBoardContent73 -/
section
set_option maxHeartbeats 290000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.Polar.pxZ
open Polynomial Finset
open scoped Polynomial Classical
variable{F:Type*} [Field F]{m t:ℕ}{x y:F}{S:Finset F}
  {U:F[X]}{q:Polynomial (Polynomial (Polynomial F))}
theorem aj2(he:q.natDegree=m)(hm:0< m)(ht:t≤ m)
  (hx:x∈S)(hy:U.eval x=y)
  (hp:∀j,(Polynomial.X-C (C x))^(t-j)∣(taylor (C (C y)) q).coeff j):
  (Polynomial.X-C (C x))^(t^2)∣(a6V m S U q).content:=by
 have hl:Polynomial.X-C x∣nodes S:=dvd_prod_of_mem (fun i=>Polynomial.X-C i) hx
 have hu:Polynomial.X-C x∣C y-U:=by
  apply dvd_iff_isRoot.mpr
  rw[IsRoot.def,eval_sub,eval_C,hy,sub_self]
 have hl':=_root_.map_dvd (mapRingHom (C (R:=F))) hl
 have hu':=_root_.map_dvd (mapRingHom (C (R:=F))) hu
 rw[coe_mapRingHom,Polynomial.map_sub,map_X,map_C] at hl' hu'
 rw[Polynomial.map_sub,map_C] at hu'
 exact dvd_content_iff_C_dvd.mpr (pys he hm ht hl' hu' hp)
theorem coprime(h:x≠y):IsCoprime (Polynomial.X-C (C x)) (Polynomial.X-C (C y)):=by
 apply isCoprime_X_sub_C_of_isUnit_sub
 rw[←map_sub]
 exact(sub_ne_zero.mpr h).isUnit.map C
variable{ι:Type*}{T:Finset ι}{u v:ι→F}{w:ι→ℕ}
def divisor(T:Finset ι)(u:ι→F)(w:ι→ℕ):=
 ∏i∈T,(Polynomial.X-C (u i))^(w i^2)
theorem degree(T:Finset ι)(u:ι→F)(w:ι→ℕ):
  (divisor T u w).natDegree= ∑i∈T,w i^2:=by
 rw[divisor,natDegree_prod _ _ (fun _ _=>pow_ne_zero _ (X_sub_C_ne_zero _))]
 simp only[natDegree_pow,natDegree_X_sub_C,mul_one]
theorem product(he:q.natDegree=m)(hm:0< m)
  (hi:Set.InjOn u ↑T)(hx:∀i∈T,u i∈S)(hy:∀i∈T,U.eval (u i)=v i)
  (ht:∀i∈T,w i≤ m)
  (hp:∀i∈T, ∀j,(Polynomial.X-C (C (u i)))^(w i-j)∣(taylor (C (C (v i))) q).coeff j):
  (divisor T u w).map C∣(a6V m S U q).content:=by
 rw[divisor,←coe_mapRingHom,map_prod]
 simp only[coe_mapRingHom,Polynomial.map_pow,Polynomial.map_sub,map_X,map_C]
 apply prod_dvd_of_coprime
 · intro i hi₁ j hi₂ h
   exact(coprime (x:=u i) (y:=u j) (fun h'=>h (hi hi₁ hi₂ h'))).pow
 exact fun i h=>aj2 he hm (ht i h) (hx i h) (hy i h) (hp i h)
theorem charge(he:q.natDegree=m)(hm:0< m)
  (hn:a6V m S U q≠0)
  (hi:Set.InjOn u ↑T)(hx:∀i∈T,u i∈S)(hy:∀i∈T,U.eval (u i)=v i)
  (ht:∀i∈T,w i≤ m)
  (hp:∀i∈T, ∀j,(Polynomial.X-C (C (u i)))^(w i-j)∣(taylor (C (C (v i))) q).coeff j):
  ∑i∈T,w i^2≤(a6V m S U q).content.natDegree:=by
 have hb:=natDegree_le_of_dvd (product he hm hi hx hy ht hp) (mt content_eq_zero_iff.mp hn)
 rwa[natDegree_map_eq_of_injective C_injective,degree] at hb
end abk.Polar.pxZ
end
end
/- ScaleBoardBill73 -/
section
set_option maxHeartbeats 950000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.Polar.pxZ
open Polynomial Finset
open scoped Polynomial Classical
open abk.Square
variable{F:Type*} [Field F]{m p d n E e H c M A:ℕ}{s S:Finset F}
  {P q:Polynomial (Polynomial (Polynomial F))}{U:F[X]}{f:F→F[X]}
theorem pJu(hp:P≠0)(hx:∀i,(P.coeff i).natDegree≤e)
  (hs:c≤P.content.natDegree)(j:ℕ):(P.primPart.coeff j).natDegree≤e-c:=by
 by_cases hj:P.primPart.coeff j=0
 · simp[hj]
 have h:=congrArg (fun R:Polynomial (Polynomial (Polynomial F))=>R.coeff j)
  (eq_C_content_mul_primPart P)
 rw[coeff_C_mul] at h
 have hh:=hx j
 rw[h,natDegree_mul (mt content_eq_zero_iff.mp hp) hj] at hh
 omega
variable[Fintype F][CharP F p]
theorem aav(hc:mFj F p M n E e d)(hn:S.card≤n)(hu:U.natDegree≤n)
  (ht:Instance S U f s A d)(hr:mFi q s f)
  (he:q.natDegree=m)(hm:0< m)(hM:m≤M)
  (hx:Fit q E d)(hz:∀i,narrow (q.coeff i) H)
  (hy:resultant q (derivative q) m m≠0)(hb:resultant q (mFN q) m m≠0)
  (hi:Top q s f d)
  (hsave:a6V m S U q≠0→c≤(a6V m S U q).content.natDegree):
  s.card*(A-d)≤ mGk M (e-c) (A-d)*H:=by
 let P:=a6V m S U q
 let v:=fun z:F=>(cert q m).map (evalRingHom z)=0
 let a:=s.filter v
 let b:=s.filter fun z=> ¬v z
 have ha:a.card≤(4*M+1)*H:=
  ((mFt hz).few (mFu he hm hy hb) s).trans
   (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hM) _))
 have hp:b.card*(A-d)≤2*(e-c)*(2*M*H):=by
  by_cases hv:b.Nonempty
  · obtain⟨z,hz'⟩:=hv
    have hz₀:(cert q m).map (evalRingHom z)≠0:=(mem_filter.mp hz').2
    obtain⟨hdeg,hsep,_⟩:=mGV he hm hz₀
    have hP:P≠0:=by
     have hw:specialize P z≠0:=by
      rw[show P=a6V m S U q from rfl,mGv,←mGP]
      exact a8M (U:=U) hdeg hm (lz2 S) hsep
     exact fun h=>hw (by rw[h,specialize,Polynomial.map_zero])
    have hPx (i:ℕ):(P.coeff i).natDegree≤e:=
     lBz (A:=Polynomial F) (n:=n) (m:=m) (P:=q) (E:=E) (e:=e) (d:=d) (l:=(nodes S).map C) (U:=U.map C) hx
      (natDegree_map_le.trans ((lz0 S).le.trans hn))
      (natDegree_map_le.trans hu) (mGH hc.bound hc.expr hM) i
    have hPz (i:ℕ):narrow (P.coeff i) (2*M*H):=
     ((Size.deg F).lift.lift.up
      (lAy (m:=m) (H:=H) (q:=q) (Size.deg F) (lzk (nodes S)) (lzk U) hz)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hM))) i
    obtain⟨hd,_,hz''⟩:=mGY hP hPx hPz
    have hx':=pJu hP hPx (hsave hP)
    have hww:P.primPart.natDegree≤2*M:=by
     rw[natDegree_primPart]
     exact(lAA (m:=m) (q:=q) (l:=(nodes S).map C) (U:=U.map C)).trans (Nat.mul_le_mul_left 2 hM)
    apply abk.Polar.total (isPrimitive_primPart P) hx' hz''
     ((Nat.mul_le_mul (Nat.sub_le e c) hww).trans_lt hc.aaS)
    intro w hw
    obtain⟨hw',hc'⟩:=mem_filter.mp hw
    obtain⟨T,hT,hA,ht'⟩:=ht.apE w hw'
    obtain⟨h₁,h₂⟩:=due (hM.trans_lt hc.fac) he hm hy
     (hd.trans_lt hc.characteristic) (show P=a6V m S U q from rfl) (z:=w) hc'
     hT ht' (hr w hw') (hi w hw' (by rwa[he]))
    exact⟨h₁,Nat.sub_le_iff_le_add.mpr (hA.trans h₂)⟩
  simp[not_nonempty_iff_eq_empty.mp hv]
 have hcard:a.card+b.card=s.card:=card_filter_add_card_filter_not ..
 rw[←hcard,add_mul,add_comm,mGk,add_mul]
 exact Nat.add_le_add (by rwa[mul_assoc (2*(e-c))]) (by
  rw[mul_right_comm]
  exact Nat.mul_le_mul_right _ ha)
end abk.Polar.pxZ
end
end
/- ScaleAssignOrd73 -/
section
set_option maxRecDepth 16000
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.Polar.mFk
open Polynomial Finset
open scoped Polynomial Classical
variable{A:Type*} [CommRing A][IsDomain A]{π y:A}{P Q:Polynomial A}{u m:ℕ}
def ord(π y:A)(u:ℕ)(P:Polynomial A):=
 multiplicity (C π) ((taylor y P).comp (C (π^u)*Polynomial.X))
theorem pJp(hp:Prime π)(hP:P≠0):
  (taylor y P).comp (C (π^u)*Polynomial.X)≠0:=by
 rwa[Ne,comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero
  (pow_ne_zero u hp.ne_zero)),taylor_eq_zero]
theorem ord_mul[UniqueFactorizationMonoid A](hp:Prime π)(hP:P≠0)(hQ:Q≠0):
  ord π y u (P*Q)= ord π y u P+ord π y u Q:=by
 have h:Prime (C π):=prime_C_iff.mpr hp
 rw[ord,taylor_mul,mul_comp]
 exact multiplicity_mul h (FiniteMultiplicity.of_prime_left h
  (mul_ne_zero (pJp hp hP) (pJp hp hQ)))
theorem pyu(hp:Prime π)(j:ℕ):
  π^(ord π y u P-j*u)∣(taylor y P).coeff j:=by
 have hh:(C π)^ord π y u P∣(taylor y P).comp (C (π^u)*Polynomial.X):=
  pow_multiplicity_dvd _ _
 rw[←map_pow] at hh
 have ht:=(C_dvd_iff_dvd_coeff _ _).mp hh j
 rw[comp_C_mul_X_coeff,←pow_mul,mul_comm u j] at ht
 by_cases hj:j*u≤ord π y u P
 · apply(mul_dvd_mul_iff_right (pow_ne_zero (j*u) hp.ne_zero)).mp
   rwa[←pow_add,Nat.sub_add_cancel hj]
 rw[Nat.sub_eq_zero_of_le (by omega),pow_zero]
 exact one_dvd _
theorem pyq[UniqueFactorizationMonoid A](hp:Prime π)(hP:P≠0)
  (hv:∀j,π^(m-j*u)∣(taylor y P).coeff j):m≤ord π y u P:=by
 have h:Prime (C π):=prime_C_iff.mpr hp
 apply(FiniteMultiplicity.of_prime_left h (pJp (y:=y) (u:=u) hp hP)).le_multiplicity_of_pow_dvd
 rw[←map_pow,C_dvd_iff_dvd_coeff]
 intro j
 rw[comp_C_mul_X_coeff,←pow_mul,mul_comm u j]
 apply dvd_trans (pow_dvd_pow π (show m≤ m-j*u+j*u by omega))
 rw[pow_add]
 exact mul_dvd_mul (hv j) (dvd_refl _)
theorem pJo(hp:Prime π):
  π^(ord π y u P-P.natDegree*u)∣P.leadingCoeff:=by
 have h:=pyu (P:=P) (y:=y) (u:=u) hp (taylor y P).natDegree
 rwa[coeff_natDegree,natDegree_taylor,leadingCoeff_taylor] at h
theorem ord_le(hp:Prime π)(hP:P.IsPrimitive):
  ord π y u P≤P.natDegree*u:=by
 by_contra! ht
 have hh:C π∣taylor y P:=by
  apply(C_dvd_iff_dvd_coeff _ _).mpr
  intro j
  by_cases hj:j≤P.natDegree
  · have hl:=Nat.mul_le_mul_right u hj
    exact dvd_trans (dvd_pow_self π (show ord π y u P-j*u≠0 by omega)) (pyu hp j)
  rw[coeff_eq_zero_of_natDegree_lt (by rw[natDegree_taylor];omega)]
  exact dvd_zero _
 obtain⟨G,hG⟩:=hh
 have hc:=congrArg (taylor (-y)) hG
 rw[taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_C] at hc
 exact hp.not_isUnit (hP π ⟨_,hc⟩)
end abk.Polar.mFk
end
end
/- ScaleBoardOrd73 -/
section
set_option maxHeartbeats 950000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.Polar.pxZ
open Polynomial Finset
open scoped Polynomial Classical
open mFk
open abk.Square
variable{F:Type*} [Field F]{m p d n E e H M A:ℕ}{s S:Finset F}
  {q:Polynomial (Polynomial (Polynomial F))}{U:F[X]}{f:F→F[X]}
variable{ι:Type*}{T:Finset ι}{u v:ι→F}
def adO(q:Polynomial (Polynomial (Polynomial F)))(x y:F):=
 ord (Polynomial.X-C (C x)) (C (C y)) 1 q
variable[Fintype F][CharP F p]
end abk.Polar.pxZ
end
end
section
set_option maxHeartbeats 1100000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.Polar.pxZ
open Polynomial Finset abk.Square
open scoped Polynomial Classical
variable{F:Type*} [Field F]
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
variable{M n E e p A d H k m h j W B L:ℕ}
variable{S s:Finset F}{U:F[X]}{f:F→F[X]}{q b r:Polynomial (Polynomial (Polynomial F))}
/- FairSum71 -/
section
def Fee(A d B L:ℕ)(S:Finset F)(U:F[X])(q:Aj):Prop:=
 ∀{s:Finset F} {f:F→F[X]},Instance S U f s A d→mFi q s f→s.card≤L →
  s.card*(A-d)≤B*mE2 q+q.natDegree*(A-d)
theorem pJi(hm:q.natDegree=0)(hn:q≠0)(hp:A-d≤B):Fee A d B L S U q:=by
 intro s f ht hr _
 apply(Nat.mul_le_mul_right _ (mFw hn hm hr)).trans
 rw[mul_comm]
 exact(Nat.mul_le_mul_right _ hp).trans (Nat.le_add_right _ _)
theorem pJj(hm:mE2 q=0)(hn:q≠0):Fee A d B L S U q:=by
 intro s f ht hr _
 exact(Nat.mul_le_mul_right _ (mFL hn hm ht hr)).trans (Nat.le_add_left _ _)
theorem pJk(hb:Fee A d B L S U b)(hq:Fee A d B L S U q)
  (hn:b*q≠0):Fee A d B L S U (b*q):=by
 intro s f ht hr hL
 obtain⟨hb',hq'⟩:=mul_ne_zero_iff.mp hn
 let P₁:=fun z=>(specialize b z).eval (f z)=0
 let a:=s.filter P₁
 let v:=s.filter fun z=> ¬P₁ z
 have ha:a⊆s:=filter_subset _ _
 have hv:v⊆s:=filter_subset _ _
 have h₁:mFi b a f:=fun z hz=>(mem_filter.mp hz).2
 have h₂:mFi q v f:=by
  intro z hz
  have h:=hr z (hv hz)
  rw[specialize,Polynomial.map_mul,eval_mul] at h
  exact(mul_eq_zero.mp h).resolve_left (mem_filter.mp hz).2
 have hx:=hb (ht.subset ha) h₁ ((card_le_card ha).trans hL)
 have hy:=hq (ht.subset hv) h₂ ((card_le_card hv).trans hL)
 have hs:a.card+v.card=s.card:=card_filter_add_card_filter_not ..
 rw[←hs,add_mul,mE4 hb' hq',mul_add,natDegree_mul hb' hq',add_mul]
 omega
theorem pyg(hp:A-d≤B)(hn:q≠0)
  (h:∀b:Aj,b∣q→Irreducible b→0<b.natDegree→0< mE2 b →
   Fee A d B L S U b):Fee A d B L S U q:=by
 induction q using WfDvdMonoid.induction_on_irreducible with
 | zero=>exact False.elim (hn rfl)
 | unit u hu=>
  obtain⟨x,_,rfl⟩:=Polynomial.isUnit_iff.mp hu
  exact pJi (natDegree_C _) hn hp
 | mul a i ha hi ih=>
  have hi':Fee A d B L S U i:=by
   by_cases hy:i.natDegree=0
   · exact pJi hy hi.ne_zero hp
   by_cases hz:mE2 i=0
   · exact pJj hz hi.ne_zero
   exact h i (dvd_mul_right _ _) hi (Nat.pos_of_ne_zero hy) (Nat.pos_of_ne_zero hz)
  intro s f ht hr hL
  exact pJk hi' (ih ha fun b hb=>h b (hb.trans (dvd_mul_left a i))) hn ht hr hL
end
/- FairPull71 -/
/- Frobenius pullback saves a factor p in the label degree. Adapted from ScalePrice73. -/
section
def pyH(M B g:ℕ):=4*B+(4*M+1)*g
theorem pyz(hk:k≤M)(hb:k*e≤B):
  mGk k e h≤pyH M B h:=by
 rw[mGk,pyH,show 2*e*(2*k)=4*(k*e) by ring]
 exact Nat.add_le_add (Nat.mul_le_mul_left _ hb)
  (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hk) _))
theorem pIz(h₁:M*e≤p*B)(h₂:p*k≤H)(h₃:k≤H):
  mGk M e h*k≤pyH M B h*H:=by
 unfold mGk pyH
 rw[Nat.add_mul _ _ k,Nat.add_mul _ _ H]
 apply Nat.add_le_add _ (Nat.mul_le_mul_left _ h₃)
 calc
  _=4*(M*e)*k:=by ring
  _≤4*(p*B)*k:=Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 h₁)
  _=4*B*(p*k):=by ring
  _≤_:=Nat.mul_le_mul_left _ h₂
variable[Fintype F][CharP F p][Fact p.Prime]
theorem pyh(hc:mFj F p M n E e d)(hn:S.card≤n)
  (hs:n+4*M*E+L*E<Fintype.card F)(hq:M*e≤p*B)
  (hne:q≠0)(hM:q.natDegree≤M)(hw:Fit q E d)
  (hz:0< mE2 q)(hflat:mFN q=0):
  Fee A d (pyH M B (A-d)) L S U q:=by
 intro t g ht hr hL
 have hp:p.Prime:=Fact.out
 obtain⟨b,hb⟩:=mGp hflat hp.ne_zero
 have hh:mE2 b*p≤ mE2 q:=by
  apply(Nat.le_div_iff_mul_le hp.pos).mp
  apply mE3.mpr
  intro i j
  apply(Nat.le_div_iff_mul_le hp.pos).mpr
  have hv:=mE3.mp (le_refl (mE2 q)) i j
  conv at hv=>lhs;rw[←hb,coeff_map,coe_mapRingHom,coeff_map]
  exact(natDegree_expand p ((b.coeff i).coeff j)).ge.trans hv
 obtain⟨hwb,hdb⟩:=mGs hb hp.pos hw
 have hnb:b≠0:=by
  intro h
  rw[h,Polynomial.map_zero] at hb
  exact hne hb.symm
 let u:=frobenius F p
 have hi:Function.Injective u:=frobenius_inj F p
 have htu:=ht.relabel u hi
 have hrt:mFi b (t.image u) (g ∘ Function.invFun u):=by
  intro z hzt
  obtain⟨x,hx,rfl⟩:=mem_image.mp hzt
  rw[Function.comp_apply,Function.leftInverse_invFun hi]
  change eval (g x) (specialize b (x^p))=0
  rw[mGr hb]
  exact hr x hx
 have hcard:n+4*M*E+(t.image u).card*E<Fintype.card F:=by
  rw[card_image_of_injective _ hi]
  exact(Nat.add_le_add_left (Nat.mul_le_mul_right E hL) _).trans_lt hs
 have hu:=mGI hc hn (le_refl (mE2 b)) hnb (hdb.le.trans hM) hwb htu hrt hcard
 rw[card_image_of_injective _ hi,hdb] at hu
 rw[mul_comm] at hh
 exact hu.trans (Nat.add_le_add_right (pIz hq hh (mGq hb hp.one_lt hz).le) _)
end
end abk.Polar.pxZ
end
end
section
set_option maxHeartbeats 950000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.Polar.pxZ
/- OrbitMove71 -/
section
open Polynomial Finset mFk
open scoped Polynomial Classical
section
variable{A:Type*} [CommRing A]
  {E d:ℕ}{q:Polynomial (Polynomial A)}{c:A}
theorem pyj(hf:Fit q E d)(j:ℕ):
  Fit (hasseDeriv j q) (E-j*d) d:=by
 intro i hi
 rw[hasseDeriv_coeff] at hi ⊢
 have h:=hf (i+j) (right_ne_zero_of_mul hi)
 rw[Nat.add_mul] at h
 rw[←C_eq_natCast]
 exact(Nat.add_le_add_right (natDegree_C_mul_le ..) _).trans (by omega)
theorem pJs(j:ℕ):
  hasseDeriv j (shift E d c q)=shift (E-j*d) d c (hasseDeriv j q):=by
 ext i:2
 rw[hasseDeriv_coeff,lzh,lzh,hasseDeriv_coeff,Nat.add_mul,
  Nat.sub_sub,add_comm (i*d),←C_eq_natCast,lA6]
theorem pyC(hf:Fit q E d)(j:ℕ){g:A[X]}(hg:g.natDegree≤d):
  (taylor (lA3 d c g) (shift E d c q)).coeff j =
   lA3 (E-j*d) c ((taylor g q).coeff j):=by
 rw[taylor_coeff,taylor_coeff,pJs,(pyj hf j).lzB hg]
end
section
variable{A:Type*} [CommRing A][IsDomain A]{π y z:A}
  {P:Polynomial A}{m:ℕ}
theorem pJg[UniqueFactorizationMonoid A](hp:Prime π)(hn:P≠0)
  (hz:π∣z-y):ord π y 1 P≤ord π z 1 P:=by
 obtain⟨r,hr⟩:=hz
 have he:(taylor z P).comp (C (π^1)*Polynomial.X) =
   taylor r ((taylor y P).comp (C (π^1)*Polynomial.X)):=by
  rw[sub_eq_iff_eq_add.mp hr]
  simp only[taylor_apply,comp_assoc,add_comp,X_comp,C_comp,mul_comp,map_add,map_mul,
   pow_one,mul_add,add_assoc]
 have hb:C π^ord π y 1 P∣(taylor y P).comp (C (π^1)*Polynomial.X):=
  pow_multiplicity_dvd _ _
 have h:Prime (C π):=prime_C_iff.mpr hp
 apply(FiniteMultiplicity.of_prime_left h
  (pJp (y:=z) (u:=1) hp hn)).le_multiplicity_of_pow_dvd
 rw[he]
 obtain⟨T,hT⟩:=hb
 rw[hT,taylor_mul,taylor_pow,taylor_C]
 exact dvd_mul_right _ _
theorem pJw{E:ℕ}{f:A[X]}{x c:A}
  (hf:f.natDegree≤E)(hd:(Polynomial.X-C x)^m∣f)
  {π':A[X]}(hw:π'∣lA3 1 c (Polynomial.X-C x)):
  π'^m∣lA3 E c f:=by
 by_cases hn:f=0
 · rw[hn,lBg]
   exact dvd_zero _
 obtain⟨g,hg⟩:=hd
 rw[hg,natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _))
  (right_ne_zero_of_mul (hg ▸ hn)),natDegree_pow,natDegree_X_sub_C] at hf
 have hh:=lBb (c:=c) (f:=(Polynomial.X-C x)^m) (E:=m*1)
  (by rw[natDegree_pow,natDegree_X_sub_C]) (show g.natDegree≤E-m from by omega)
 rw[mul_one,Nat.add_sub_of_le (show m≤E by omega)] at hh
 have h₀:=lBe (c:=c) (show(Polynomial.X-C x).natDegree≤1 from (natDegree_X_sub_C _).le) m
 rw[mul_one] at h₀
 rw[hg,hh,h₀]
 exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hw m) _
end
section
variable{F:Type*} [Field F]{q:Polynomial (Polynomial (Polynomial F))}
  {E d:ℕ}{x y c:F}
theorem pJm(hx:x≠c){p:F[X]}(hp:p.natDegree≤d):
  eval (C ((x-c)⁻¹)) (lA3 d (C c) (p.map C))=C (p.eval x/(x-c)^d):=by
 have hv:(lA3 d c p).eval ((x-c)⁻¹)=p.eval x/(x-c)^d:=
  (eq_div_iff (pow_ne_zero d (sub_ne_zero.mpr hx))).mpr (lA5 hp hx)
 rw[←lBa,eval_map_apply,hv]
theorem px9(hx:x≠c)(hf:Fit q E d)(hq:q≠0):
  adO q x y≤adO (shift E d (C c) q) ((x-c)⁻¹) (y/(x-c)^d):=by
 have hn:shift E d (C c) q≠0:=by
  intro hz
  apply hq
  apply support_eq_empty.mp
  rw[←lAJ (E:=E) (d:=d) (c:=C c),hz,support_zero]
 have hp:=prime_X_sub_C (C ((x-c)⁻¹))
 have hb:Polynomial.X-C (C ((x-c)⁻¹)) ∣
   (C (C (y/(x-c)^d))-lA3 d (C c) (C (C y))):=by
  have ha:=pJm hx (show(C y).natDegree≤d by simp)
  rw[map_C,eval_C] at ha
  rw[dvd_iff_isRoot,IsRoot.def,eval_sub,eval_C,ha,sub_self]
 have ht:Polynomial.X-C (C ((x-c)⁻¹)) ∣
   lA3 1 (C c) (Polynomial.X-C (C x)):=by
  have ha:=pJm hx (show(Polynomial.X-C x).natDegree≤1 from
   (natDegree_X_sub_C _).le)
  rw[Polynomial.map_sub,Polynomial.map_X,map_C,eval_sub,eval_X,eval_C,sub_self,
   zero_div,map_zero] at ha
  rwa[dvd_iff_isRoot,IsRoot.def]
 refine le_trans ?_ (pJg hp hn hb)
 apply pyq hp hn
 intro j
 have hg:(C (C y)).natDegree≤d:=by simp
 rw[pyC hf j hg]
 apply pJw _ _ ht
 · rw[taylor_coeff]
   exact(pyj hf j).lzy hg
 exact pyu (prime_X_sub_C (C x)) j
end
end
/- OrbitFlat71 -/
section
open Polynomial Finset Module mFk abk.Square
open scoped Polynomial Classical
variable{F:Type*} [Field F]{m p d n E e H M A:ℕ}{s S:Finset F}
  {q:Polynomial (Polynomial (Polynomial F))}{U:F[X]}{f:F→F[X]}{c:F}
theorem pyt(h:Instance S U f s A d)(hc:c∉S):
  ∃S':Finset F, ∃U':F[X],S'.card=S.card∧U'.natDegree≤S.card ∧
   (∀x∈S,(x-c)⁻¹∈S')∧(∀x∈S,U'.eval ((x-c)⁻¹)=U.eval x/(x-c)^d) ∧
   Instance S' U' (fun z=>lA3 d c (f z)) s A d:=by
 let x:=fun t:F=>(t-c)⁻¹
 have hi:Function.Injective x:=by
  intro u v huv
  exact sub_left_inj.mp (inv_injective huv)
 let w:=fun t=>U.eval t/(t-c)^d
 let u:=Lagrange.interpolate S x w
 have hu (t:F) (ht:t∈S):u.eval (x t)=w t:=
  Lagrange.eval_interpolate_at_node w hi.injOn ht
 refine⟨S.image x,u,card_image_of_injective _ hi,?_,fun _ ht=>mem_image_of_mem x ht,
  hu,?_,fun z hz=>lA7 (h.deg z hz),?_⟩
 · by_cases he:u=0
   · simp[he]
   exact((natDegree_lt_iff_degree_lt he).mpr (Lagrange.degree_interpolate_lt w hi.injOn)).le
 · intro z hz y hy he
   exact h.diff hz hy (lA8 _ _ he)
 intro z hz
 obtain⟨T,hT,ht,ha⟩:=h.apE z hz
 refine⟨T.image x,image_mono x hT,by rwa[card_image_of_injective _ hi],?_⟩
 intro a ha'
 obtain⟨t,h₁,rfl⟩:=mem_image.mp ha'
 have htc:t≠c:=by intro he;exact hc (he ▸ hT h₁)
 rw[hu _ (hT h₁)]
 apply(eq_div_iff (pow_ne_zero d (sub_ne_zero.mpr htc))).mpr
 exact(lA5 (h.deg z hz) htc).trans (ha t h₁)
theorem px3{S':Finset F}{U':F[X]}
  (hc:c∉S)(he:q.natDegree=m)(hm:0< m)
  (hx:Fit q E d)(hprim:q.IsPrimitive)
  (hs:∀x∈S,(x-c)⁻¹∈S')(hu:∀x∈S,U'.eval ((x-c)⁻¹)=U.eval x/(x-c)^d)
  (hn:a6V m S' U' (shift E d (C c) q)≠0):
  ∑x∈S,adO q x (U.eval x)^2 ≤
   (a6V m S' U' (shift E d (C c) q)).content.natDegree:=by
 have hq:q≠0:=by
  intro h
  rw[h,natDegree_zero] at he
  exact hm.ne he
 have hi:Function.Injective (fun x:F=>(x-c)⁻¹):=by
  intro x y h
  exact sub_left_inj.mp (inv_injective h)
 refine charge (w:=fun x=>adO q x (U.eval x)) (lAE.trans he) hm hn
  hi.injOn hs hu ?_ ?_
 · intro x _
   simpa only[adO,he,mul_one] using
    ord_le (y:=C (C (U.eval x))) (u:=1) (prime_X_sub_C (C x)) hprim
 intro x h j
 have hs':=px9 (y:=U.eval x) (show x≠c by intro hh;exact hc (hh ▸ h)) hx hq
 apply dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_right hs' j))
 simpa only[adO,mul_one] using
  pyu (P:=shift E d (C c) q) (u:=1) (y:=C (C (U.eval x/(x-c)^d)))
   (prime_X_sub_C (C ((x-c)⁻¹))) j
variable[Fintype F][CharP F p]
theorem px8(hc:mFj F p M n E e d)(hn:S.card≤n)
  (ht:Instance S U f s A d)(hr:mFi q s f)
  (he:q.natDegree=m)(hm:0< m)(hM:m≤M)
  (hx:Fit q E d)(hz:∀i,narrow (q.coeff i) H)
  (hy:resultant q (derivative q) m m≠0)(hb:resultant q (mFN q) m m≠0)
  (hcard:n+4*M*E+s.card*E<Fintype.card F)(hprim:q.IsPrimitive):
  s.card*(A-d)≤ mGk M (e - ∑x∈S,adO q x (U.eval x)^2) (A-d)*H:=by
 let t:=resultant q (derivative q) m m*resultant q (mFN q) m m
 have ht':t.natDegree≤4*M*E:=by
  let v:=Size.deg F[X]
  have hq:v.lift.ok q E:=hx.limit
  have h₁:=v.res m m hq (v.lzq hq)
  have h₂:=v.res m m hq (show v.lift.ok (mFN q) E from hx.mFP.limit)
  apply le_trans (v.mul h₁ h₂)
  rw[show m*E+m*E+(m*E+m*E)=4*m*E by ring]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hM)
 have hw (z:F) (hz:z∈s):(slope q f z).natDegree≤E:=by
  have hk:Fit (specialize q z) E d:=hx.lzY (evalRingHom z)
  exact(hk.dy.lzy (ht.deg z hz)).trans (Nat.sub_le _ _)
 obtain⟨c,hcs,hc₁,hc₂⟩:=lze t (s:=s) (slope q f) (mul_ne_zero hy hb)
  ht' hw (S:=S) (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn _) _) hcard)
 obtain⟨S',U',hS',hU',hs',hu',htm⟩:=pyt ht hcs
 have hp:(speed F) (C c)=0:=by rw[lAQ,derivative_C]
 have hv:=hx.lAK (C c)
 have hz':∀i,narrow ((shift E d (C c) q).coeff i) H:=
  (Size.deg F).lAH (q:=q) (E:=E) (d:=d) (c:=C c) (natDegree_C _).le hz
 dsimp only[t] at hc₁
 rw[eval_mul] at hc₁
 refine pxZ.aav hc (hS'.le.trans hn) (hU'.trans hn) htm (hr.move hx ht.deg c)
  (lAE.trans he) hm hM hv hz' ?_ ?_
  (mF2 hx (hm.trans_eq he.symm) hr ht.deg hc₂) (px3 hcs he hm hx hprim hs' hu')
 · intro h
   apply(left_ne_zero_of_mul hc₁)
   rw[←lAI (c:=C c) hx,h,eval_zero]
 intro h
 apply(right_ne_zero_of_mul hc₁)
 rw[mFN,←lAD hx hp]
 rw[mFN] at h
 rw[h,eval_zero]
end
end abk.Polar.pxZ
end
end
section
set_option maxRecDepth 16000
section
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.Polar.mFk
open Polynomial Finset
open scoped Polynomial Classical
/- ScaleAssignMass73 -/
section
variable{F:Type*} [Field F]{ι κ:Type*}{S T:Finset ι}{J:Finset κ}
variable{x r:ι→F}{π y:κ→F[X]}{u:κ→ℕ}{P Q:(F[X])[X]}
variable{f g:F[X]}{m b d M:ℕ}
local notation "τ" => (Polynomial.X : F[X])
structure boR(S:Finset ι) (x:ι→F) (J:Finset κ) (π:κ→F[X]):Prop where
 inj:Set.InjOn x S
 prime:∀i∈J,Prime (π i)
 pair:∀i∈J, ∀j∈J,i≠j→IsCoprime (π i) (π j)
 cross:∀i∈S, ∀j∈J,IsCoprime (τ-C (x i)) (π j)
theorem boR.degree(h:boR S x J π){t:ι→ℕ}{p:κ→ℕ}
  (hg:g≠0)(hs:∀i∈S,(τ-C (x i))^(t i)∣g)
  (hp:∀j∈J,(π j)^(p j)∣g):
  (∑i∈S,t i) + ∑j∈J,(π j).natDegree*p j≤g.natDegree:=by
 have hc:IsCoprime (∏i∈S,(τ-C (x i))^(t i)) (∏j∈J,(π j)^(p j)):=
  IsCoprime.prod_left fun i hi=>IsCoprime.prod_right fun j hj=>(h.cross i hi j hj).pow
 have hx:(∏i∈S,(τ-C (x i))^(t i))∣g:=by
  refine Finset.prod_dvd_of_coprime ?_ hs
  intro i hi k hk hne
  have hij:x i≠x k:=fun he=>hne (h.inj hi hk he)
  exact(isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hij).isUnit).pow
 have hy:(∏j∈J,(π j)^(p j))∣g:=
  Finset.prod_dvd_of_coprime (fun i hi j hj hn=>(h.pair i hi j hj hn).pow) hp
 have hu:=natDegree_le_of_dvd (hc.mul_dvd hx hy) hg
 have hs' (i) (_:i∈S):=pow_ne_zero (t i) (X_sub_C_ne_zero (x i))
 have hp' (j) (hj:j∈J):=pow_ne_zero (p j) (h.prime j hj).ne_zero
 rw[natDegree_mul (prod_ne_zero_iff.mpr hs') (prod_ne_zero_iff.mpr hp'),
  natDegree_prod _ _ hs',natDegree_prod _ _ hp'] at hu
 simpa only[natDegree_pow,natDegree_X_sub_C,mul_one,mul_comm] using hu
end
/- ScaleAssignBend73 -/
section
variable{A:Type*} [CommRing A]{D α β:A}{P Q:A[X]}{u:ℕ}
def aQI(α:A)(P:A[X]):=
 ∑j∈P.support,C (P.coeff j*α^(P.natDegree-j))*Polynomial.X^j
theorem pI8(α:A)(P:A[X])(j:ℕ):
  (aQI α P).coeff j=P.coeff j*α^(P.natDegree-j):=by
 rw[aQI,finsetSum_coeff,sum_eq_single j]
 · rw[coeff_C_mul_X_pow,ite_eq_left rfl]
 · intro i _ hi
   rw[coeff_C_mul_X_pow,ite_eq_right (Ne.symm hi)]
 intro hj
 rw[notMem_support_iff.mp hj,zero_mul,map_zero,zero_mul,coeff_zero]
theorem pJa(α:A)(P:A[X]):(aQI α P).natDegree=P.natDegree:=by
 apply le_antisymm
 · rw[natDegree_le_iff_coeff_eq_zero]
   intro j hj
   rw[pI8,coeff_eq_zero_of_natDegree_lt hj,zero_mul]
 by_cases hP:P=0
 · rw[hP,natDegree_zero]
   exact Nat.zero_le _
 apply le_natDegree_of_ne_zero
 rw[pI8,tsub_self,pow_zero,mul_one,coeff_natDegree]
 exact leadingCoeff_ne_zero.mpr hP
theorem pJb(α:A)(P:A[X]):(aQI α P).leadingCoeff=P.leadingCoeff:=by
 rw[←coeff_natDegree,pJa,pI8,tsub_self,pow_zero,mul_one,coeff_natDegree]
theorem pJd(α:A)(hP:P≠0):aQI α P≠0:=
 leadingCoeff_ne_zero.mp (by rw[pJb];exact leadingCoeff_ne_zero.mpr hP)
theorem pI9(α:A)(P:A[X]):
  (aQI α P).comp (C α*Polynomial.X)=C (α^P.natDegree)*P:=by
 ext i
 rw[comp_C_mul_X_coeff,pI8,coeff_C_mul]
 by_cases hi:i≤P.natDegree
 · rw[mul_assoc,←pow_add,Nat.sub_add_cancel hi,mul_comm]
 rw[coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hi),zero_mul,zero_mul,mul_zero]
variable[IsDomain A]
theorem pJc(hα:α≠0)(hP:P≠0)(hQ:Q≠0):
  aQI α (P*Q)=aQI α P*aQI α Q:=by
 apply sub_eq_zero.mp
 apply(comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero hα)).mp
 rw[sub_comp,mul_comp,pI9,pI9,pI9,natDegree_mul hP hQ,pow_add,map_mul]
 ring
end
section
variable{F:Type*} [Field F]{ι κ:Type*}{S T:Finset ι}{J:Finset κ}
variable{x r:ι→F}{π:κ→F[X]}{α β:κ→(F[X])[X]}{u:κ→ℕ}
variable{P Q:Polynomial (Polynomial (Polynomial F))}{z:F}
variable{f g:F[X]}{m b d M:ℕ}
local notation "τ" => (Polynomial.X : F[X])
local notation "ξ" => (Polynomial.X : (F[X])[X])
local notation "Bi" => Polynomial (Polynomial F)
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
/- ScaleAssignLift73 -/
section
def grade(d:ℕ)(P:Tri):=(Bivariate.swap (Polar.aDU d P)).natDegree
theorem pym(d:ℕ)(P:Tri):Fit P (grade d P) d:=mE8.mpr le_rfl
theorem pyn(hp:P≠0)(hq:Q≠0):
  grade d (P*Q)=grade d P+grade d Q:=by
 rw[grade,Polar.aDU,mul_comp,map_mul]
 exact natDegree_mul
  ((map_ne_zero_iff Bivariate.swap Bivariate.swap.injective).mpr (Polar.mE6 hp))
  ((map_ne_zero_iff Bivariate.swap Bivariate.swap.injective).mpr (Polar.mE6 hq))
theorem pJl(hp:Prime g):Prime (g.map C):=by
 rw[←MulEquiv.prime_iff Bivariate.swap,Bivariate.swap_map_C,prime_C_iff]
 exact hp
theorem pyr{G:Bi}{p:ℕ}(hd:(g.map C)^p∣G)(i:ℕ):
  g^p∣(Bivariate.swap G).coeff i:=by
 have hh:=_root_.map_dvd Bivariate.swap hd
 rw[map_pow,Bivariate.swap_map_C,←map_pow] at hh
 exact(C_dvd_iff_dvd_coeff _ _).mp hh i
theorem boR.nvV(h:boR S x J π){t:ι→ℕ}{p:κ→ℕ}{G:Bi}
  (hg:G≠0)(hs:∀i∈S,(ξ-C (C (x i)))^(t i)∣G)
  (hp:∀j∈J,((π j).map C)^(p j)∣G):
  (∑i∈S,t i) + ∑j∈J,(π j).natDegree*p j≤G.natDegree:=by
 let a:=(Bivariate.swap G).natDegree
 have hn:(Bivariate.swap G).coeff a≠0:=by
  rw[show a=_ from rfl,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr ((map_ne_zero_iff _ Bivariate.swap.injective).mpr hg)
 have hh:((Bivariate.swap G).coeff a).natDegree≤G.natDegree:=by
  apply(mE1 (q:=Bivariate.swap G)).mp
  exact le_of_eq (congrArg natDegree (Bivariate.swap.symm_apply_apply G))
 apply le_trans _ hh
 refine h.degree hn ?_ (fun j hj=>pyr (hp j hj) a)
 intro i hi
 apply pyr
 rw[Polynomial.map_sub,map_X,map_C]
 exact hs i hi
def pJt(x r:ι→F)(P:Tri)(i:ι):=
 ord (ξ-C (C (x i))) (C (C (r i))) 1 P
def px5(J:Finset κ)(π:κ→F[X])(α β:κ→Bi)(u:κ→ℕ)(P:Tri):=
 ∑i∈J,(π i).natDegree*ord ((π i).map C) (β i) (u i) (aQI (α i) P)
end
/- ScaleAssignLead73 -/
section
theorem px7(hp:∀j∈J,Prime (π j))
  (ha:∀j∈J, ¬ (π j).map C∣α j)(hP:P≠0)(hQ:Q≠0):
  px5 J π α β u (P*Q)=px5 J π α β u P+px5 J π α β u Q:=by
 rw[px5,px5,px5,←sum_add_distrib]
 apply sum_congr rfl
 intro j hj
 have hx:α j≠0:=by
  intro hz
  apply ha j hj
  rw[hz]
  exact dvd_zero _
 rw[pJc hx hP hQ,ord_mul (pJl (hp j hj)) (pJd _ hP) (pJd _ hQ),
  Nat.mul_add]
theorem px6(hp:∀j∈J,Prime (π j))(hn:Q≠0)
  (hc:∀j∈J, ∀i,(π j).map C^(M*u j-i*u j) ∣
   (taylor (β j) (aQI (α j) Q)).coeff i):
  (∑j∈J,(π j).natDegree*u j)*M≤px5 J π α β u Q:=by
 rw[px5,sum_mul]
 apply sum_le_sum
 intro j hj
 rw[mul_assoc,mul_comm (u j)]
 exact Nat.mul_le_mul_left _ (pyq (pJl (hp j hj)) (pJd _ hn) (hc j hj))
theorem boR.j4x(h:boR S x J π)
  (hπ:(∑j∈J,(π j).natDegree*u j)=2*b)(hP:P≠0):
  px5 J π α β u P+P.natDegree*d+(∑i∈S,(pJt x r P i-P.natDegree)) ≤
   grade (d+2*b) P:=by
 let p:=fun j=>ord ((π j).map C) (β j) (u j) (aQI (α j) P)-P.natDegree*u j
 have hl:(∑i∈S,(pJt x r P i-P.natDegree)) +
   (∑j∈J,(π j).natDegree*p j)≤P.leadingCoeff.natDegree:=by
  apply h.nvV (leadingCoeff_ne_zero.mpr hP)
  · intro i _
    simpa only[pJt,mul_one] using
     pJo (π:=ξ-C (C (x i))) (y:=C (C (r i))) (P:=P) (u:=1) (prime_X_sub_C _)
  intro j hj
  simpa only[pJb,pJa,p] using pJo (P:=aQI (α j) P)
   (y:=β j) (u:=u j) (pJl (h.prime j hj))
 have hp:px5 J π α β u P≤(∑j∈J,(π j).natDegree*p j)+P.natDegree*(2*b):=by
  rw[←hπ,mul_sum,px5,←sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw[mul_left_comm P.natDegree,←mul_add]
  exact Nat.mul_le_mul_left _ (by unfold p;omega)
 have hw:=pym (d+2*b) P P.natDegree
  (by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr hP)
 rw[coeff_natDegree,mul_add] at hw
 omega
end
/- ScaleAssignRead73 -/
section
theorem pJn{A B:Type*} [CommRing A][IsDomain A][CommRing B]
  (φ:A →+* B){D y:A}(G:A[X]){n:ℕ}{c:B}
  (hh:φ D^n∣c-φ y):φ D^(ord D y n G)∣(G.map φ).eval c:=by
 obtain⟨L,hL⟩:=hh
 have ht:C D^ord D y n G∣(taylor y G).comp (C (D^n)*Polynomial.X):=
  pow_multiplicity_dvd _ _
 have he:=_root_.map_dvd (mapRingHom φ) ht
 simp only[coe_mapRingHom,Polynomial.map_pow,map_C,Polynomial.map_comp,Polynomial.map_mul,
  map_X,map_pow,map_taylor] at he
 have hy:=_root_.map_dvd (evalRingHom L) he
 rw[map_pow,coe_evalRingHom,eval_C,eval_comp,eval_mul,eval_pow,eval_C,eval_X,←hL,taylor_eval,
  sub_add_cancel] at hy
 exact hy
theorem pJe(P:Tri)(B:Bi)(z:F)(f:F[X]):
  (specialize (aQI B P) z).eval (B.map (evalRingHom z)*f) =
   B.map (evalRingHom z)^P.natDegree*(specialize P z).eval f:=by
 have hh:=congrArg (fun G:Tri=>(specialize G z).eval f) (pI9 B P)
 simpa only[specialize,Polynomial.map_comp,Polynomial.map_mul,map_X,map_C,
  eval_comp,eval_mul,eval_C,eval_X,map_pow,Polynomial.map_pow,eval_pow,coe_mapRingHom] using hh
theorem pyx{A B:Bi}{e:ℕ}
  (hi:IsCoprime g (A.map (evalRingHom z)))
  (hr:g^e∣A.map (evalRingHom z)*f-B.map (evalRingHom z)):
  g^ord (g.map C) B e (aQI A P)∣(specialize P z).eval f:=by
 apply(show IsCoprime (g^ord (g.map C) B e (aQI A P))
  (A.map (evalRingHom z)^P.natDegree) from hi.pow).dvd_of_dvd_mul_left
 rw[←pJe]
 have h:=pJn (mapRingHom (evalRingHom z)) (D:=g.map C) (y:=B) (aQI A P)
  (n:=e) (c:=A.map (evalRingHom z)*f) (by rwa[coe_mapRingHom,lzH])
 rw[coe_mapRingHom,lzH] at h
 exact h
end
/- ScaleAssignTri73 -/
section
theorem boR.clean(h:boR S x J π)
  (hi:∀j∈J,IsCoprime (π j) ((α j).map (evalRingHom z))):
  ∀j∈J, ¬ (π j).map C∣α j:=by
 intro j hj hd
 have ht:=_root_.map_dvd (mapRingHom (evalRingHom z)) hd
 rw[coe_mapRingHom,lzH] at ht
 exact(h.prime j hj).irreducible.coprime_iff_not_dvd.mp (hi j hj) ht
end
end
end abk.Polar.mFk
/- Complement71 -/
section
namespace abk.Polar.pxZ
open Polynomial Finset mFk
open scoped Polynomial Classical
variable{F:Type*} [Field F]{m E d:ℕ}{S:Finset F}{U:F[X]}
variable{q r T:Polynomial (Polynomial (Polynomial F))}
local notation "ξ" => (Polynomial.X : (F[X])[X])
theorem complement(h:T=q*r)(hn:T≠0)(ht:Fit T E d)
  (ho:∀x∈S,m≤adO T x (U.eval x)):
  ∃W,Fit q W d∧W+r.natDegree*d +
   (∑x∈S,(m-r.natDegree-adO q x (U.eval x)))≤E:=by
 subst T
 have hq:=left_ne_zero_of_mul hn
 have hr:=right_ne_zero_of_mul hn
 let w (x:F):=m-r.natDegree-adO q x (U.eval x)
 have hd:(∏x∈S,(ξ-C (C x))^(w x))∣r.leadingCoeff:=by
  apply Finset.prod_dvd_of_coprime
  · intro x _ y _ hxy
    exact(coprime hxy).pow
  intro x hx
  have hh:=ho x hx
  unfold adO at hh
  rw[ord_mul (prime_X_sub_C (C x)) hq hr] at hh
  apply dvd_trans _ (pJo (P:=r) (y:=C (C (U.eval x))) (u:=1)
   (prime_X_sub_C (C x)))
  apply pow_dvd_pow
  unfold w adO
  rw[mul_one]
  omega
 have hl:=natDegree_le_of_dvd hd (leadingCoeff_ne_zero.mpr hr)
 rw[natDegree_prod _ _ (fun _ _=>pow_ne_zero _ (X_sub_C_ne_zero _))] at hl
 simp only[natDegree_pow,natDegree_X_sub_C,mul_one] at hl
 have hw:=pym d r r.natDegree (by
  rw[coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr hr)
 rw[coeff_natDegree] at hw
 have hb:mFk.grade d (q*r)≤E:=mE8.mp ht
 rw[pyn hq hr] at hb
 refine⟨mFk.grade d q,pym d q,?_⟩
 change mFk.grade d q+r.natDegree*d+(∑x∈S,w x)≤E
 omega
end abk.Polar.pxZ
end
end
end
/- FairCost71 -/
section
set_option maxHeartbeats 800000
noncomputable section
namespace abk.Polar.pxZ
open Finset
theorem pyE{k a v:ℕ}(hv:v≤k):
  (min k a)^2+2*k*(a-k)≤v^2+2*k*(a-v):=by
 by_cases ht:v≤ min k a
 · have hs:(min k a)^2≤v^2+2*k*(min k a-v):=by
    calc
     _=(v+(min k a-v))^2:=by rw[Nat.add_sub_of_le ht]
     _=v^2+(v+(min k a-v)+v)*(min k a-v):=by ring
     _≤_:=by rw[Nat.add_sub_of_le ht];gcongr;omega
   rw[show a-v=min k a-v+(a-k) by omega,mul_add, ←add_assoc]
   exact Nat.add_le_add_right hs _
 · rw[Nat.sub_eq_zero_of_le (by omega:a≤k),mul_zero,add_zero]
   exact(Nat.pow_le_pow_left (by omega:min k a≤v) 2).trans (Nat.le_add_right _ _)
theorem effective{ι:Type*}{S:Finset ι}(v:ι→ℕ){k j W E d m:ℕ}
  (hl:∀x∈S,v x≤k)(hc:W+j*d+(∑x∈S,(m-j-v x))≤E):
  k*(S.card+W)+k*W-k*k*d-(∑x∈S,v x^2) ≤
   k*S.card+2*k*(E-j*d)-k*k*d-S.card*((min k (m-j))^2+2*k*((m-j)-k)):=by
 have hv:=sum_le_sum (s:=S) (fun x hx=>pyE (a:=m-j) (hl x hx))
 rw[sum_const,smul_eq_mul,sum_add_distrib, ←Finset.mul_sum] at hv
 have hw:W+(∑x∈S,(m-j-v x))≤E-j*d:=by omega
 have hh:=Nat.mul_le_mul_left (2*k) hw
 rw[Nat.mul_add] at hh
 rw[show k*(S.card+W)+k*W=k*S.card+2*k*W by ring]
 omega
variable{F:Type*} [Field F]{p M n E e d k W:ℕ}
theorem px1[Fintype F](hc:mFj F p M n E e d)(hw:W≤E)
  (hk:k≤M)(hd:k*d≤W):
  mFj F p k n W (k*(n+W)+k*W-k*k*d) d:=by
 have h₁:=mGH hc.bound hc.expr hk
 have h₂:k*(n+W)+k*W≤k*(n+E)+k*E:=by gcongr
 have he:k*(n+W)+k*W-k*k*d≤e:=by omega
 refine⟨hk.trans_lt hc.fac, ?_, ?_,he.trans_lt hc.characteristic, ?_⟩
 · rw[mul_assoc];omega
 · omega
 · exact(Nat.mul_le_mul he (Nat.mul_le_mul_left 2 hk)).trans_lt hc.aaS
end abk.Polar.pxZ
end
end
end
/- QuotaTable71 -/
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.Polar.pxW
open Finset
def ajE(k t:ℕ):ℕ:=(min k t)^2+2*k*(t-k)
def m5r(M m n E d q:ℕ):Prop:=
 ∀k j:ℕ,1≤k→k+j≤M →
  k*(k*n+2*k*(E-j*d)-k*k*d-n*ajE k (m-j))≤q
structure Profile(p N L n b A d m s M E H e q:ℕ):Prop where
 aNJ:mFC M E d H n m b s 1 b p
 mFn:E≤ m*A+(s*b+s*b)
 akE:0<E
 degree:M<p
 bound:2*M*d≤n+2*E
 mFA:M*(n+E)+M*E≤e+M*M*d
 char:e<p
 field:e*(2*M)<N
 agI:n+4*M*E+L*E<N
 aNg:m5r M m n E d q
 flat:M*e≤p*q
 anE:(4*q+(4*M+1)*(A-d))*H+M*(A-d)<L*(A-d)
def scan(u q:ℕ):Bool:=
 (List.range 36).all fun k=>(List.range (36-k)).all fun j=>
  decide (k*(k*262144+2*k*(24*178469+70*u-j*(131071+u))
   - k*k*(131071+u)-262144*ajE k (24-j))≤q)
theorem d3B{u q:ℕ}(h:scan u q=true):
  m5r 35 24 262144 (24*178469+70*u) (131071+u) q:=by
 intro k j _ hkj
 have h₁:=List.all_eq_true.mp h k (List.mem_range.mpr (by omega))
 exact of_decide_eq_true (List.all_eq_true.mp h₁ j (List.mem_range.mpr (by omega)))
theorem first:m5r 35 24 262144 (24*178469+70*11498) (131071+11498) 1441875968:=
 d3B Kq
theorem middle:m5r 35 24 262144 (24*178469+70*11525) (131071+11525) 1444696064:=
 d3B Kq
theorem last:m5r 35 24 262144 (24*178469+70*12245) (131071+12245) 1519898624:=
 d3B Kq
theorem below{u q b a:ℕ}(hl:11498≤b+a)(hu:b+a≤u)(hu':u≤12245)
  (hc:m5r 35 24 262144 (24*178469+70*u) (131071+u) q):
  m5r 35 24 262144 (24*178469+70*b) (131071+b-a) q:=by
 intro k j hk hkj
 have hd:a≤131071+b:=by omega
 have hb:j*(131071+b-a)≤24*178469+70*b:=
  (Nat.mul_le_mul_right _ (by omega:j≤35)).trans (by omega)
 have he:j*(131071+u)≤24*178469+70*u:=
  (Nat.mul_le_mul_right _ (by omega:j≤35)).trans (by omega)
 have h₀:=Nat.mul_le_mul_right (u+a-b) (by omega:2*j+k≤70)
 have h₁:
   2*(24*178469+70*b-j*(131071+b-a))+k*(131071+u) ≤
   2*(24*178469+70*u-j*(131071+u))+k*(131071+b-a):=by
  zify [hd,hb,he,show b≤u+a by omega] at h₀ ⊢
  linarith only[h₀,show(b:ℤ)+a≤u by omega]
 have h₂:=Nat.mul_le_mul_left k h₁
 rw[mul_add k (2*_),mul_add k (2*_),←mul_assoc,←mul_assoc,←mul_assoc,←mul_assoc,
  mul_comm k 2] at h₂
 refine le_trans ?_ (hc k j hk hkj)
 exact Nat.mul_le_mul_left k (Nat.sub_le_sub_right (by omega) _)
end abk.Polar.pxW
end
end
/- FairPrime71 -/
section
set_option maxHeartbeats 1100000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.Polar.pxZ
open Polynomial Finset abk.Square
open scoped Polynomial Classical
variable{F:Type*} [Field F]
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
variable{M n E e p A d H k m h j W B L:ℕ}
variable{S s:Finset F}{U:F[X]}{f:F→F[X]}{q b r:Polynomial (Polynomial (Polynomial F))}
variable[Fintype F][CharP F p][Fact p.Prime]
theorem pyi(hc:mFj F p M S.card E e d)
  (hs:S.card+4*M*E+L*E<Fintype.card F)(hb:M*e≤p*B)
  (hq:pxW.m5r M m S.card E d B)
  (hn:q*r≠0)(hm:(q*r).natDegree≤M)(hw:Fit (q*r) E d)
  (ho:∀x∈S,m≤adO (q*r) x (U.eval x))
  (hi:Irreducible q)(hy:0<q.natDegree)(hz:0< mE2 q):
  Fee A d (pyH M B (A-d)) L S U q:=by
 rw[natDegree_mul hi.ne_zero (right_ne_zero_of_mul hn)] at hm
 have hk:q.natDegree≤M:=by omega
 intro t g ht hr hL
 by_cases hflat:mFN q=0
 · exact pyh hc le_rfl hs hb hi.ne_zero hk (hw.factor hn (dvd_mul_right _ _)) hz hflat
    ht hr hL
 obtain⟨W,hfit,hprice⟩:=complement rfl hn hw ho
 have hw':W≤E:=by omega
 have hd:q.natDegree*d≤W:=
  (Nat.le_add_left _ _).trans (hfit _ (mt leadingCoeff_eq_zero.mp hi.ne_zero))
 have hp:=px1 hc hw' hk hd
 have hprim:=hi.isPrimitive hy.ne'
 let v:=fun x=>adO q x (U.eval x)
 have hl (x:F) (_:x∈S):v x≤q.natDegree:=by
  simpa only[v,adO,mul_one] using
   mFk.ord_le (y:=C (C (U.eval x))) (u:=1) (prime_X_sub_C (C x)) hprim
 have he:=(Nat.mul_le_mul_left q.natDegree (effective v hl hprice)).trans
  (hq q.natDegree r.natDegree hy hm)
 have hcard:S.card+4*q.natDegree*W+t.card*W<Fintype.card F:=by
  apply lt_of_le_of_lt _ hs
  gcongr
 have hx:=px8 hp le_rfl ht hr rfl hy le_rfl hfit (mE3.mp le_rfl)
  (mHb hi hy hp.fac) (mHc hi hy hflat) hcard hprim
 exact hx.trans ((Nat.mul_le_mul_right _ (pyz hk he)).trans (Nat.le_add_right _ _))
end abk.Polar.pxZ
end
end
/- ScaleAssignSource73 -/
section
set_option maxRecDepth 16000
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.Polar.mFk
open Polynomial Finset
open scoped Polynomial Classical
open abk.Square
variable{F:Type*} [Field F]{ι κ:Type*}{S T:Finset ι}{J:Finset κ}
variable{x r:ι→F}{π:κ→F[X]}{α β:κ→(F[X])[X]}{u:κ→ℕ}
variable{P Q:Polynomial (Polynomial (Polynomial F))}{z:F}
variable{f g:F[X]}{m b d M:ℕ}
local notation "τ" => (Polynomial.X : F[X])
local notation "ξ" => (Polynomial.X : (F[X])[X])
local notation "Bi" => Polynomial (Polynomial F)
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
variable{E H w:ℕ}{v:Source F M E d H}{A B:Bi}
theorem pJf(v:Source F M E d H)(A:Bi):
  aau v A=C (A^(M-(relation v).natDegree))*aQI A (relation v):=by
 have hm:=(mGA (v:=v)).1
 ext i:2
 rw[coeff_C_mul,pI8]
 have hh:(aau v A).coeff i=(relation v).coeff i*A^(M-i):=by
  by_cases hi:i<M+1
  · rw[aau,relation,ofFn_coeff_eq_val_of_lt _ hi,ofFn_coeff_eq_val_of_lt _ hi]
  rw[aau,relation,ofFn_coeff_eq_zero_of_ge _ (not_lt.mp hi),
   ofFn_coeff_eq_zero_of_ge _ (not_lt.mp hi),zero_mul]
 rw[hh]
 by_cases hi:i≤(relation v).natDegree
 · rw[mul_left_comm,←pow_add,show M-(relation v).natDegree+((relation v).natDegree-i)=M-i by omega]
 rw[coeff_eq_zero_of_natDegree_lt (not_le.mp hi),zero_mul,zero_mul,mul_zero]
theorem fR0(v:Source F M E d H)(A B:Bi)(i:ℕ):
  aqL v A B i=A^(M-(relation v).natDegree)*(taylor B (aQI A (relation v))).coeff i:=by
 rw[aqL,pJf,taylor_mul,taylor_C,coeff_C_mul]
theorem pyw{p D:F[X]}{t:ℕ}{v:Source F M E d H}{a c:Bi}(hp:Prime p)
  (ha:¬ p.map (C:F →+* F[X])∣a)
  (hd:p^t∣D)(hh:∀i:ℕ,i<M→(D^(M-i)).map (C:F →+* F[X])∣aqL v a c i)(i:ℕ):
  (p.map (C:F →+* F[X]))^(M*t-i*t)∣(taylor c (aQI a (relation v))).coeff i:=by
 rw[←Nat.sub_mul]
 by_cases hi:i<M
 · have h:=_root_.map_dvd (mapRingHom (C (R:=F))) (pow_dvd_pow_of_dvd hd (M-i))
   rw[coe_mapRingHom,←pow_mul,mul_comm t,Polynomial.map_pow] at h
   have h':=h.trans (hh i hi)
   rw[fR0] at h'
   exact(pJl hp).pow_dvd_of_dvd_mul_left _ (fun hx=>ha ((pJl hp).dvd_of_dvd_pow hx)) h'
 rw[Nat.sub_eq_zero_of_le (not_lt.mp hi),zero_mul,pow_zero]
 exact one_dvd _
theorem shift_coeff{R:Type*} [CommRing R][IsDomain R][UniqueFactorizationMonoid R]
  {D a c:R}{G:R[X]}(hd:Prime D)(hg:G≠0)(hc:D∣c-a)
  (hh:∀i,D^(m-i)∣(taylor a G).coeff i)(j:ℕ):
  D^(m-j)∣(taylor c G).coeff j:=by
 obtain⟨L,hL⟩:=hc
 have hu:m≤ord D a 1 G:=pyq hd hg (by simpa only[mul_one] using hh)
 have h₁:C D^m∣(taylor a G).comp (C D*Polynomial.X):=by
  simpa only[pow_one] using dvd_trans (pow_dvd_pow (C D) hu)
   (pow_multiplicity_dvd (C D) ((taylor a G).comp (C (D^1)*Polynomial.X)))
 have h₂:C D^m∣(taylor c G).comp (C D*Polynomial.X):=by
  obtain⟨Q,hQ⟩:=h₁
  refine⟨taylor L Q,?_⟩
  have hx:=congrArg (taylor L) hQ
  rw[taylor_mul,←map_pow,taylor_C] at hx
  rw[←map_pow,←hx]
  simp only[taylor_apply,comp_assoc,add_comp,mul_comp,X_comp,C_comp]
  rw[show c=D*L+a from sub_eq_iff_eq_add.mp hL,map_add,map_mul]
  ring_nf
 rw[←map_pow,C_dvd_iff_dvd_coeff] at h₂
 have he:=h₂ j
 rw[comp_C_mul_X_coeff] at he
 by_cases hj:j≤ m
 · apply(mul_dvd_mul_iff_right (pow_ne_zero j hd.ne_zero)).mp
   rwa[←pow_add,Nat.sub_add_cancel hj]
 rw[Nat.sub_eq_zero_of_le (by omega),pow_zero]
 exact one_dvd _
theorem pyF{S:Finset F}{U:F[X]}(hn:v≠0)
  (hs:slots S U M E d H m v=0)(x:F)(hx:x∈S)(j:ℕ):
  (ξ-C (C x))^(m-j)∣(taylor (C (C (U.eval x))) (relation v)).coeff j:=by
 have hc:τ-C x∣C (U.eval x)-U:=by
  rw[dvd_iff_isRoot,IsRoot.def,eval_sub,eval_C,sub_self]
 have hu:=_root_.map_dvd (mapRingHom (C (R:=F))) hc
 rw[coe_mapRingHom,Polynomial.map_sub,map_X,map_C,Polynomial.map_sub,map_C] at hu
 apply shift_coeff (prime_X_sub_C _) (mGz hn) hu _ j
 intro i
 by_cases hi:i< m
 · have hd:τ-C x∣nodes S:=dvd_prod_of_mem (fun i=>τ-C i) hx
   have hd':=_root_.map_dvd (mapRingHom (C (R:=F))) (pow_dvd_pow_of_dvd hd (m-i))
   rw[coe_mapRingHom,Polynomial.map_pow,Polynomial.map_sub,map_X,map_C] at hd'
   have hh:=hd'.trans (mGu (lz2 S) (show narrow (1:Bi) 0 from
    (Size.deg F).lift.one) (lzk U) hs hi)
   have he:aau v 1=relation v:=by
    ext t:2
    rw[pJf,coeff_C_mul,pI8,one_pow,one_pow,mul_one,one_mul]
   rwa[aqL,he] at hh
 rw[Nat.sub_eq_zero_of_le (not_lt.mp hi),pow_zero]
 exact one_dvd _
end abk.Polar.mFk
end
end
/- FairGenerate71 -/
section
set_option maxHeartbeats 1100000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.Polar.pxZ
open Polynomial Finset abk.Square
open scoped Polynomial Classical
variable{F:Type*} [Field F]
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
variable{M n E e p A d H k m h j W B L:ℕ}
variable{S s:Finset F}{U:F[X]}{f:F→F[X]}{q b r:Polynomial (Polynomial (Polynomial F))}
variable{P Q:mFg F}{l w w':ℕ}{t:Finset F}{g:F→F[X]}
theorem pyl(ht:Instance S U g t A d)(hp:kSb P w S t g)
  (hq:kSb Q w' S t g)(hc:IsCoprime P.D Q.D)
  (hF:Fast P.D P.α P.β w)(hG:Fast Q.D Q.α Q.β w')
  (h:mFC M E d H S.card m P.D.natDegree l w Q.D.natDegree w')
  (he:E≤ m*A+(l*P.D.natDegree+l*Q.D.natDegree))(he':0<E):
  ∃q:Aj,q≠0∧q.natDegree≤M∧Fit q E d ∧
   (∀i,narrow (q.coeff i) H)∧(∀x∈S,m≤adO q x (U.eval x))∧mFi q t g:=by
 obtain⟨v,hv,h₁,h₂,h₃⟩:=mFW h U
 obtain⟨hM,hf,hh⟩:=mGA (v:=v)
 refine⟨relation v,mGz hv,hM,fun i hi=>
  (hf i hi).trans (Nat.sub_le _ _),hh,?_,?_⟩
 · intro x hx
   unfold adO
   apply mFk.pyq (prime_X_sub_C _) (mGz hv)
   intro j
   rw[mul_one]
   exact mFk.pyF hv h₁ x hx j
 intro z hz
 obtain⟨T,hs,hA,hu⟩:=ht.apE z hz
 have hd:=mFS hp hq hc hF hG hz hs hu h₁ h₂ h₃
 have hw:Fit (specialize (relation v) z) (E-1) d:=hf.lzY (evalRingHom z)
 have hj:=hw.lzy (ht.deg z hz)
 by_contra hn
 have hk:=(natDegree_le_of_dvd hd hn).trans hj
 rw[natDegree_mul (pow_ne_zero _ (lz2 T))
   (mul_ne_zero (pow_ne_zero _ hp.nonzero) (pow_ne_zero _ hq.nonzero)),
  natDegree_mul (pow_ne_zero _ hp.nonzero) (pow_ne_zero _ hq.nonzero),
  natDegree_pow,lz0,natDegree_pow,natDegree_pow] at hk
 have:=Nat.mul_le_mul_left m hA
 omega
end abk.Polar.pxZ
end
end
end
end
section
set_option linter.all false
set_option Elab.async false
/- Moved unchanged from the Estuary series at 39db4b51 to shorten the import path. -/
set_option linter.unusedSectionVars false
/- ScaleAssignPins73 -/
section
set_option autoImplicit false
section
set_option maxRecDepth 16000
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.Polar.mFk
open Polynomial Finset
open scoped Polynomial Classical
section
open UniqueFactorizationMonoid
variable{F:Type*} [Field F]{S T t:Finset F}
variable{U D:F[X]}{P Q:mFg F}{z:F}{g:F→F[X]}
variable{m b d M E H w w' A:ℕ}
local notation "τ" => (Polynomial.X : F[X])
local notation "ξ" => (Polynomial.X : (F[X])[X])
local notation "Bi" => Polynomial (Polynomial F)
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
def bjx(D:F[X]):=(normalizedFactors D).toFinset
def depth(D:F[X])(p:F[X]):=(normalizedFactors D).count p
def side(P Q:mFg F)(p:F[X]):=if p∣P.D then P else Q
theorem pyy(hD:D≠0)(hc:IsCoprime D (nodes S)):
  boR S id (bjx D) id:=by
 have hx (p:F[X]) (hp:p∈bjx D):p∈normalizedFactors D:=Multiset.mem_toFinset.mp hp
 refine⟨Set.injOn_id _,fun p hp=>prime_of_normalized_factor _ (hx p hp),?_,?_⟩
 · intro p hp q hq hne
   have hi:=(mem_normalizedFactors_iff' hD).mp (hx p hp) |>.1
   have hj:=(mem_normalizedFactors_iff' hD).mp (hx q hq) |>.1
   exact hi.coprime_iff_not_dvd.mpr (fun hd=>hne
    (mem_normalizedFactors_eq_of_associated (hx p hp) (hx q hq)
     (hi.associated_of_dvd hj hd)))
 intro i hi p hp
 have hz:τ-C i∣nodes S:=dvd_prod_of_mem (fun j=>τ-C j) hi
 exact(hc.symm.of_isCoprime_of_dvd_left hz).of_isCoprime_of_dvd_right
  (dvd_of_mem_normalizedFactors (hx p hp))
theorem aAS(hD:D≠0):
  Associated (∏p∈bjx D,p^depth D p) D:=by
 rw[bjx]
 unfold depth
 rw[←Finset.prod_multiset_count]
 exact prod_normalizedFactors hD
theorem pyd(hD:D≠0):
  ∑p∈bjx D,p.natDegree*depth D p=D.natDegree:=by
 have h:=(aAS hD)
 have ht:(∏p∈bjx D,p^depth D p).natDegree=D.natDegree:=
  le_antisymm (natDegree_le_of_dvd h.dvd hD)
   (natDegree_le_of_dvd h.symm.dvd (h.ne_zero_iff.mpr hD))
 rw[natDegree_prod _ _ (prod_ne_zero_iff.mp (h.ne_zero_iff.mpr hD))] at ht
 simpa only[natDegree_pow,Nat.mul_comm] using ht
theorem pyc{p:F[X]}(hD:D≠0)(hp:p∈bjx D):
  p^depth D p∣D:=
 dvd_trans (dvd_prod_of_mem (fun j=>j^depth D j) hp) (aAS hD).dvd
theorem pyD(hP:P.D≠0)(hQ:Q.D≠0)(h:IsCoprime P.D Q.D)
  {p:F[X]}(hp:p∈bjx (P.D*Q.D)):
  p^depth (P.D*Q.D) p∣(side P Q p).D:=by
 have ht:=pyc (mul_ne_zero hP hQ) hp
 have hx:Prime p:=prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp)
 unfold side
 split
 next hl=>exact(h.of_isCoprime_of_dvd_left hl).pow_left.dvd_of_dvd_mul_right ht
 next hr=>exact(hx.irreducible.coprime_iff_not_dvd.mpr hr).pow_left.dvd_of_dvd_mul_left ht
end
/- ScaleAssignPair73 -/
section
open abk.Square
variable{F:Type*} [Field F]{S T t:Finset F}
variable{U D:F[X]}{P Q:mFg F}{z:F}{g:F→F[X]}
variable{m b d M E H w w' A:ℕ}
local notation "τ" => (Polynomial.X : F[X])
local notation "ξ" => (Polynomial.X : (F[X])[X])
local notation "Bi" => Polynomial (Polynomial F)
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
def mass(P Q:mFg F)(R:Tri):=
 px5 (bjx (P.D*Q.D)) id (fun j=>(side P Q j).α) (fun j=>(side P Q j).β)
  (depth (P.D*Q.D)) R
variable{v:Source F M E (d+2*b) H}
end
end abk.Polar.mFk
end
end
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.Polar.pxV
open Finset Polynomial
open scoped Polynomial Classical
/- PinRead71 -/
section
variable{F:Type*} [Field F]{s:Finset F}{q:ℕ}
local notation "τ" => (Polynomial.X : F[X])
def key(s:Finset F)(z:ℕ)(i:F):=(Lagrange.basis s id i).coeff z
theorem pyp(hq:q<s.card)(z:ℕ):
  (τ^q).coeff z= ∑i∈s,i^q*key s z i:=by
 have h:(τ^q).degree<s.card:=degree_le_natDegree.trans_lt (by
  rw[natDegree_X_pow]
  exact_mod_cast hq)
 have e:=congrArg (fun g:Polynomial F=>g.coeff z)
  (Lagrange.eq_interpolate (v:=id) (Set.injOn_id _) h)
 rw[Lagrange.interpolate_apply,finsetSum_coeff] at e
 simpa only[eval_pow,eval_X,coeff_C_mul,id_eq,key] using e
theorem pyb(D:Polynomial (Polynomial F))(hd:D.natDegree<s.card)(z:ℕ):
  D.coeff z= ∑i∈s,eval (C i) D*C (key s z i):=by
 simp_rw [eval_eq_sum_range' hd,sum_mul]
 rw[sum_comm]
 conv_lhs=>rw[D.as_sum_range_C_mul_X_pow' hd,finsetSum_coeff]
 refine sum_congr rfl fun j hj=> ?_
 rw[coeff_C_mul,coeff_X_pow]
 simp_rw [mul_assoc,←map_pow,←map_mul]
 rw[←mul_sum,←map_sum,←pyp (mem_range.mp hj),coeff_X_pow]
 split<;>simp
theorem pyo{D:Polynomial (Polynomial F)}{p:F[X]}
  (hd:D.natDegree<s.card)
  (h:∀b∈s,p∣eval (C b) D)(z:ℕ):p∣D.coeff z:=by
 rw[pyb D hd]
 exact dvd_sum fun j hj=>dvd_mul_of_dvd_left (h j hj) _
open mFk
variable{A B:Polynomial (Polynomial F)}{u:ℕ}
variable{P:Polynomial (Polynomial (Polynomial F))}{z:F}{f π:F[X]}
theorem pyv(hn:π≠0)(hi:IsCoprime π (A.map (evalRingHom z)))
  (hr:π^u∣A.map (evalRingHom z)*f-B.map (evalRingHom z))
  (hk:P.natDegree<s.card)(j:ℕ):
  π^(ord (π.map C) B u (aQI A P)-j*u)∣(taylor f (specialize P z)).coeff j:=by
 let D:=(taylor f (specialize P z)).comp (C (π^u)*Polynomial.X)
 let v:=ord (π.map C) B u (aQI A P)
 have hd:D.natDegree<s.card:=by
  unfold D
  rw[natDegree_comp,natDegree_taylor,natDegree_C_mul (pow_ne_zero u hn),natDegree_X,mul_one]
  exact natDegree_map_le.trans_lt hk
 have h (c:F) (_:c∈s):π^v∣eval (C c) D:=by
  unfold D
  rw[eval_comp,eval_mul,eval_C,eval_X,taylor_eval]
  apply pyx hi
  rw[mul_add,add_sub_assoc]
  exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) hr
 have hh:=pyo hd h j
 unfold D at hh
 rw[comp_C_mul_X_coeff,←pow_mul,mul_comm u j] at hh
 change π^(v-j*u)∣ _
 by_cases hj:j*u≤v
 · apply(mul_dvd_mul_iff_right (pow_ne_zero (j*u) hn)).mp
   rwa[←pow_add,Nat.sub_add_cancel hj]
 rw[Nat.sub_eq_zero_of_le (by omega),pow_zero]
 exact one_dvd _
end
/- PinDet71 -/
section
variable{A:Type*} [CommRing A]{P Q:A[X]}{π:A}{k v u:ℕ}
def pyB(k v u:ℕ)(j:Fin (k+k)):ℕ:=
 j.addCases (fun l:Fin k=>v+l.val*u) (fun l:Fin k=>v+l.val*u)
def pyA(k u:ℕ)(j:Fin (k+k)):ℕ:=
 j.addCases (fun _:Fin k=>u) (fun _:Fin k=>0)
def pyf(v u:ℕ)(σ:Equiv.Perm (Fin (k+k)))(j:Fin (k+k)):ℕ:=
 pyB k v u j-((σ j).val*u+pyA k u j)
theorem kat(v u:ℕ)(σ:Equiv.Perm (Fin (k+k))):
  2*k*v-k*(k+1)*u≤ ∑j,pyf v u σ j:=by
 have hh: ∑j,pyB k v u j ≤
   ∑j,(pyf v u σ j+((σ j).val*u+pyA k u j)):=
  sum_le_sum fun _ _=>by unfold pyf;omega
 rw[sum_add_distrib,sum_add_distrib,Equiv.sum_comp σ (fun j=>j.val*u),
  Fin.sum_univ_add (fun j:Fin (k+k)=>j.val*u),
  Fin.sum_univ_add (pyB k v u),Fin.sum_univ_add (pyA k u)] at hh
 simp only[pyB,pyA,Fin.addCases_left,Fin.addCases_right,Fin.val_natAdd,
  Fin.val_castAdd,Nat.add_mul,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
  smul_eq_mul] at hh
 apply Nat.sub_le_iff_le_add.mpr
 linarith only[hh]
theorem pye
  (hp:∀i,π^(v-i*u)∣P.coeff i)
  (hq:∀i,π^(v-u-i*u)∣Q.coeff i)
  (σ:Equiv.Perm (Fin (k+k)))(j:Fin (k+k)):
  π^(pyf v u σ j)∣P.sylvester Q k k (σ j) j:=by
 induction j using Fin.addCases with
 | left l=>
  simp only[sylvester,Matrix.of_apply,Fin.addCases_left,Set.mem_Icc,
   pyf,pyB,pyA]
  split
  next h=>
   refine dvd_trans (pow_dvd_pow π ?_) (hq _)
   have:=Nat.mul_le_mul_right u h.1
   rw[Nat.sub_mul]
   omega
  exact dvd_zero _
 | right l=>
  simp only[sylvester,Matrix.of_apply,Fin.addCases_right,Set.mem_Icc,
   pyf,pyB,pyA]
  split
  next h=>
   refine dvd_trans (pow_dvd_pow π ?_) (hp _)
   have:=Nat.mul_le_mul_right u h.1
   rw[Nat.sub_mul]
   omega
  exact dvd_zero _
theorem pyQ
  (hp:∀i,π^(v-i*u)∣P.coeff i)
  (hq:∀i,π^(v-u-i*u)∣Q.coeff i)(k:ℕ):
  π^(2*k*v-k*(k+1)*u)∣resultant P Q k k:=by
 rw[resultant,Matrix.det_apply]
 apply dvd_sum
 intro σ _
 have hd: ∏j,π^(pyf v u σ j)∣ ∏j,P.sylvester Q k k (σ j) j:=
  prod_dvd_prod_of_dvd _ _ fun j _=>pye hp hq σ j
 rw[prod_pow_eq_pow_sum] at hd
 have hu:=(pow_dvd_pow π (kat v u σ)).trans hd
 rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hh | hh<;>simpa[hh] using hu
end
/- PinSeed71 -/
section
open pxZ
variable{A:Type*} [CommRing A]{π U l:A[X]}{y:A[X]}
  {q:Polynomial (Polynomial A)}{t m u:ℕ}
theorem aHm(q:Polynomial (Polynomial A))(y:A[X]):
  ly8 (speed A) (taylor y q) =
   taylor y (ly8 (speed A) q)+taylor y (derivative q)*C (speed A y):=by
 let:Differential A[X]:=⟨speed A⟩
 have hc (b:A[X]):ly8 (speed A) (C b)=C (speed A b):=
  Differential.mapCoeffs_C b
 have hx:ly8 (speed A) Polynomial.X=0:=Differential.mapCoeffs_X
 have he:=rule (e:=ly8 (speed A)) (d:=speed A) hc q (Polynomial.X+C y)
 rw[map_add,hx,hc,zero_add] at he
 simp only[taylor_apply]
 simpa only[algebraMap_eq,eval_map,comp] using he
theorem pyS(hp:∀i,π^(t-i*u)∣(taylor y q).coeff i)(j:ℕ):
  π^(t-u-j*u)∣(taylor y (derivative q)).coeff j:=by
 have he:taylor y (derivative q)=derivative (taylor y q):=by
  rw[taylor_apply,taylor_apply,Polynomial.derivative_comp,derivative_add,derivative_X,
   derivative_C,add_zero,one_mul]
 rw[he,coeff_derivative]
 refine dvd_mul_of_dvd_left ((pow_dvd_pow π ?_).trans (hp (j+1))) _
 rw[Nat.succ_mul]
 omega
theorem pyR(hu:0<u)(hp:∀i,π^(t-i*u)∣(taylor y q).coeff i)(j:ℕ):
  π^(t-u-j*u)∣(taylor y (ly8 (speed A) q)).coeff j:=by
 rw[eq_sub_iff_add_eq.mpr (aHm q y).symm,coeff_sub,ly9,lAQ,coeff_mul_C]
 exact dvd_sub ((pow_dvd_pow π (by omega:t-u-j*u≤t-j*u-1)).trans
  (pow_sub_one_dvd_derivative_of_pow_dvd (hp j))) (dvd_mul_of_dvd_left (pyS hp j) _)
theorem restore(hp:∀i,π^(t-i*u)∣(taylor y q).coeff i)(j:ℕ):
  π^(t-j*u)∣(taylor y (C l*q)).coeff j:=by
 rw[taylor_mul,taylor_C,coeff_C_mul]
 exact dvd_mul_of_dvd_right (hp j) _
theorem target(hp:∀i,π^(t-i*u)∣(taylor y q).coeff i)
  (j:ℕ):π^(t-j*u)∣(taylor y ((Polynomial.X-C U)*q)).coeff j:=by
 rw[taylor_mul,map_sub,taylor_X,taylor_C,add_sub_assoc,←map_sub,add_mul,coeff_add]
 apply dvd_add
 · cases j with
   | zero=>simp
   | succ j=>
    rw[coeff_X_mul]
    refine(pow_dvd_pow π ?_).trans (hp j)
    rw[Nat.succ_mul]
    omega
 rw[coeff_C_mul]
 exact dvd_mul_of_dvd_right (hp j) _
theorem afd{B:Type*} [CommRing B]{p:B[X]}{v b:B}(j:ℕ)
  (hp:b^(t-j*u)∣(taylor v p).coeff j):
  (C b)^(t-j*u)∣(taylor (C v) (p.map C)).coeff j:=by
 rw[←map_taylor,coeff_map,←map_pow]
 exact map_dvd C hp
theorem rows{B:Type*} [CommRing B]{a b c:B[X]}{r v:B}
  (ha:∀i,r^(t-i*u)∣(taylor v a).coeff i)
  (hb:∀i,r^(t-i*u)∣(taylor v b).coeff i)
  (hc:∀i,r^(t-i*u)∣(taylor v c).coeff i)(j:ℕ):
  (C r)^(t-j*u)∣(taylor (C v) (cubic a b c 0)).coeff j:=by
 simp only[cubic,Polynomial.map_zero,zero_mul,add_zero,map_add,taylor_mul,taylor_C,
  coeff_add,coeff_mul_C]
 exact dvd_add (dvd_add (afd j (ha j)) (dvd_mul_of_dvd_left (afd j (hb j)) _))
  (dvd_mul_of_dvd_left (afd j (hc j)) _)
theorem pys[IsDomain A](he:q.natDegree=m)(hm:0< m)(hu:0<u)
  (hp:∀i,π^(t-i*u)∣(taylor y q).coeff i):
  C (π^(2*m*t-m*(m+1)*u))∣seed m l U q:=by
 have hd:=natDegree_derivative_le q
 rw[he] at hd
 have he':=(natDegree_map_eq_of_injective C_injective q).trans he
 have hc:(cubic ((Polynomial.X-C U)*derivative q) (C l*ly8 (speed A) q)
   (C l*derivative q) 0).natDegree≤ m:=by
  apply lzo
  · apply natDegree_mul_le.trans
    rw[natDegree_X_sub_C]
    omega
  · exact(natDegree_C_mul_le ..).trans ((lzb _ _).trans_eq he)
  · exact(natDegree_C_mul_le ..).trans (hd.trans (Nat.sub_le ..))
  simp
 rw[seed,fAl,output,←Tangent.shift he' hc (C y),map_pow]
 exact pyQ (fun j=>afd j (hp j))
  (rows (target (pyS hp)) (restore (pyR hu hp)) (restore (pyS hp))) m
end
end abk.Polar.pxV
end
end
/- PinWarp71 -/
section
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.Polar.pxV
open Polynomial pxZ
open scoped Polynomial Classical
variable{F:Type*} [Field F]{q:Polynomial (Polynomial F)}{c:F}
  {E d s:ℕ}{f π τ:F[X]}
theorem pyL(hn:π≠0)(hf:f.natDegree≤E)(hh:π^s∣f):
  (lA3 π.natDegree c π)^s∣lA3 E c f:=by
 by_cases hz:f=0
 · rw[hz,lBg]
   exact dvd_zero _
 obtain⟨g,hg⟩:=hh
 have hgn:g≠0:=right_ne_zero_of_mul (hg ▸ hz)
 rw[hg,natDegree_mul (pow_ne_zero s hn) hgn,natDegree_pow] at hf
 have hx:=lBb (c:=c) (f:=π^s) (E:=s*π.natDegree)
  (by rw[natDegree_pow]) (show g.natDegree≤E-s*π.natDegree by omega)
 rw[Nat.add_sub_of_le (by omega:s*π.natDegree≤E),lBe le_rfl] at hx
 rw[hg,hx]
 exact dvd_mul_right _ _
theorem pyI(hn:π≠0)(hq:Fit q E d)(hf:f.natDegree≤d)
  (i:ℕ)(hh:π^s∣(taylor f q).coeff i):
  (lA3 π.natDegree c π)^s∣(taylor (lA3 d c f) (shift E d c q)).coeff i:=by
 rw[pyC hq i hf]
 apply pyL hn _ hh
 rw[taylor_coeff]
 exact(pyj hq i).lzy hf
theorem pyP(hc:eval c π≠0):
  (lA3 π.natDegree c π).natDegree=π.natDegree:=by
 refine le_antisymm (lA7 le_rfl) ?_
 apply le_natDegree_of_ne_zero
 rwa[lA9]
theorem pyM(hπ:π≠0)(c:F):
  IsCoprime (lA3 π.natDegree c π) (Polynomial.X:F[X]):=by
 apply IsCoprime.symm
 apply prime_X.coprime_iff_not_dvd.mpr
 rw[ X_dvd_iff,lA3,coeff_reflect,revAt_le (Nat.zero_le _),Nat.sub_zero]
 have hn:taylor c π≠0:=fun hz=>hπ (taylor_injective c (hz.trans (map_zero _).symm))
 have ha:=leadingCoeff_ne_zero.mpr hn
 rwa[leadingCoeff,natDegree_taylor] at ha
theorem pyO(hπ:π≠0)(hτ:τ≠0)(hh:IsCoprime π τ)(c:F):
  IsCoprime (lA3 π.natDegree c π) (lA3 τ.natDegree c τ):=by
 obtain⟨a,b,he⟩:=hh
 let N:=max (a*π).natDegree (b*τ).natDegree
 have hn:IsCoprime (lA3 π.natDegree c π) (lA3 N c 1):=by
  rw[show lA3 N c 1=Polynomial.X^N by rw[lA3,taylor_one,map_one,reflect_one]]
  exact(pyM hπ c).pow_right
 have h₁:lA3 π.natDegree c π∣lA3 N c (a*π):=by
  simpa only[pow_one] using pyL (s:=1) (c:=c) (E:=N) (f:=a*π) hπ
   (le_max_left _ _) (by rw[pow_one];exact dvd_mul_left _ _)
 have h₂:lA3 τ.natDegree c τ∣lA3 N c (b*τ):=by
  simpa only[pow_one] using pyL (s:=1) (c:=c) (E:=N) (f:=b*τ) hτ
   (le_max_right _ _) (by rw[pow_one];exact dvd_mul_left _ _)
 obtain⟨u,hu⟩:=h₁
 obtain⟨v,hv⟩:=h₂
 rw[←he,lA4,hu,hv] at hn
 exact hn.of_mul_add_left_right.of_mul_right_left
end abk.Polar.pxV
end
end
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.Polar.pxV
open Finset Polynomial
open scoped Polynomial Classical
open pxZ mFk abk.Square
variable{F:Type*} [Field F]{m p d n E e H M A k:ℕ}{s S t:Finset F}
  {q:Polynomial (Polynomial (Polynomial F))}{U:F[X]}{f g:F→F[X]}{c:F}
  {P Q:mFg F}{w w':ℕ}
/- PinLift71 -/
section
theorem pyG(R:Polynomial (Polynomial F))(z:F):
  eval (C z) (Bivariate.swap R)=R.map (evalRingHom z):=by
 induction R using Polynomial.induction_on' with
 | add p q hp hq=>rw[map_add,eval_add,hp,hq,Polynomial.map_add]
 | monomial n p=>
  rw[Bivariate.swap_monomial,eval_mul,eval_C,eval_map,map_monomial,coe_evalRingHom]
  simp[eval₂_at_apply,←C_mul_X_pow_eq_monomial]
theorem pyk{R:Polynomial (Polynomial F)}{D:F[X]}
  (hh:narrow R H)(hs:H<s.card)(hd:∀z∈s,D∣R.map (evalRingHom z)):
  D.map C∣R:=by
 suffices h:Bivariate.swap (D.map C)∣Bivariate.swap R by
  obtain⟨G,hG⟩:=h
  exact⟨Bivariate.swap.symm G,Bivariate.swap.injective (by rw[map_mul,
   AlgEquiv.apply_symm_apply,hG])⟩
 rw[Bivariate.swap_map_C,C_dvd_iff_dvd_coeff]
 apply pyo ((mE1.mpr hh).trans_lt hs)
 simpa only[pyG] using hd
theorem pya{π:F[X]}
  (he:q.natDegree=k)(hk:0<k)
  (hh:∀i,narrow (q.coeff i) H)(hs:(2*k+1)*H<t.card)
  (hd:∀z∈t,(specialize q z).natDegree=k →
   C π∣seed k (nodes S) U (specialize q z)):
  π.map C∣(a6V k S U q).content:=by
 let s:=t.filter fun z=> ¬ (q.coeff k).map (evalRingHom z)=0
 have hkn:q.coeff k≠0:=by
  rw[←he,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr fun h=>hk.ne (by rwa[h,natDegree_zero] at he)
 have hcard:2*k*H<s.card:=by
  have hf:=(hh k).few hkn t
  have hc:=card_filter_add_card_filter_not (s:=t)
   (fun z=>(q.coeff k).map (evalRingHom z)=0)
  rw[add_mul,one_mul] at hs
  unfold s
  omega
 have hz:∀i,narrow ((a6V k S U q).coeff i) (2*k*H):=
  lAy (m:=k) (Size.deg F) (lzk (nodes S)) (lzk U) hh
 apply dvd_content_iff_C_dvd.mpr
 apply(C_dvd_iff_dvd_coeff _ _).mpr
 intro i
 apply pyk (hz i) hcard
 intro z hz'
 obtain⟨ht,hn⟩:=mem_filter.mp hz'
 have hkn':(specialize q z).natDegree=k:=by
  apply le_antisymm (natDegree_map_le.trans_eq he)
  apply le_natDegree_of_ne_zero
  rw[coeff_map]
  exact hn
 have h:C π∣specialize (a6V k S U q) z:=by
  rw[mGv,←mGP]
  exact hd z ht hkn'
 have hi:=(C_dvd_iff_dvd_coeff _ _).mp h i
 rw[specialize,coeff_map] at hi
 exact hi
end
/- PinBoard71 -/
section
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
def exponent(P Q:mFg F)(q:Tri)(k:ℕ)(j:F[X]):=
 2*k*ord (j.map C) (side P Q j).β (depth (P.D*Q.D) j) (aQI (side P Q j).α q)
  - k*(k+1)*depth (P.D*Q.D) j
theorem px0{S':Finset F}{U' j:F[X]}
  (hp:kSb P w S t g)(hq:kSb Q w' S t g)(hc:IsCoprime P.D Q.D)
  (hg:∀z∈t,(g z).natDegree≤d)
  (he:q.natDegree=k)(hk:0<k)(ht:k<t.card)
  (hfit:Fit q E d)(hh:∀i,narrow ((shift E d (C c) q).coeff i) H)
  (hs:(2*k+1)*H<t.card)(hj:j∈bjx (P.D*Q.D)):
  ((lA3 j.natDegree c j).map C)^(exponent P Q q k j) ∣
   (a6V k S' U' (shift E d (C c) q)).content:=by
 let u:=depth (P.D*Q.D) j
 have hu:0<u:=Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hj)
 have hj':=pyD hp.nonzero hq.nonzero hc hj
 have hj'':j∣(side P Q j).D:=(dvd_pow_self _ hu.ne').trans hj'
 have hjn:j≠0:=((pyy (mul_ne_zero hp.nonzero hq.nonzero)
   (hp.free.mul_left hq.free)).prime j hj).ne_zero
 have hsides:∃w,kSb (side P Q j) w S t g:=by
  unfold side
  split
  · exact⟨_,hp⟩
  exact⟨_,hq⟩
 obtain⟨w,hw⟩:=hsides
 rw[←Polynomial.map_pow]
 apply pya (lAE.trans he) hk hh hs
 intro z hz hdeg
 apply pys (y:=lA3 d c (g z)) hdeg hk hu
 intro i
 rw[specialize,alw,coe_evalRingHom,eval_C]
 apply pyI hjn (hfit.lzY (evalRingHom z)) (hg z hz)
 exact pyv hjn ((hw.clean z hz).of_isCoprime_of_dvd_left hj'')
  (hj'.trans (hw.residue z hz)) (he.trans_lt ht) i
end
end abk.Polar.pxV
end
end
/- PinDegree71 -/
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.Polar.pxV
open Finset
open Polynomial mFk
open scoped Polynomial Classical
variable{F:Type*} [Field F]{S:Finset F}{c:F}{J:Finset F[X]}
 {t:F→ℕ}{p:F[X]→ℕ}{G:Polynomial (Polynomial F)}
local notation "τ" => (Polynomial.X : F[X])
theorem pyJ{i:F}{j:F[X]}(hi:i≠c)
  (h:IsCoprime (τ-C i) j):
  IsCoprime (τ-C ((i-c)⁻¹)) (lA3 j.natDegree c j):=by
 apply(prime_X_sub_C _).coprime_iff_not_dvd.mpr
 intro hd
 have hz:eval ((i-c)⁻¹) (lA3 j.natDegree c j)=0:=dvd_iff_isRoot.mp hd
 apply(prime_X_sub_C _).coprime_iff_not_dvd.mp h
 apply dvd_iff_isRoot.mpr
 change eval i j=0
 rw[←lA5 le_rfl hi,hz,zero_mul]
theorem pyN{g:F[X]}(h:boR S id J id)(hc:c∉S)
  (hv:∀j∈J,eval c j≠0)(hg:g≠0)
  (hs:∀i∈S,(τ-C ((i-c)⁻¹))^(t i)∣g)
  (hp:∀j∈J,(lA3 j.natDegree c j)^(p j)∣g):
  (∑i∈S,t i) + ∑j∈J,j.natDegree*p j≤g.natDegree:=by
 have hl:IsCoprime (∏i∈S,(τ-C ((i-c)⁻¹))^(t i))
   (∏j∈J,(lA3 j.natDegree c j)^(p j)):=
  IsCoprime.prod_left fun i hi=>IsCoprime.prod_right fun j hj=>
   (pyJ (i:=i) (c:=c) (j:=j) (fun e=>hc (e ▸ hi)) (h.cross i hi j hj)).pow
 have hx:(∏i∈S,(τ-C ((i-c)⁻¹))^(t i))∣g:=by
  refine Finset.prod_dvd_of_coprime ?_ hs
  intro i _ k _ hne
  have hij:(i-c)⁻¹≠(k-c)⁻¹:=fun he=>
   hne (sub_left_injective (inv_injective he))
  exact(isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hij).isUnit).pow
 have hy:(∏j∈J,(lA3 j.natDegree c j)^(p j))∣g:=
  Finset.prod_dvd_of_coprime (fun i hi j hj hn=>
   (pyO (h.prime i hi).ne_zero (h.prime j hj).ne_zero (h.pair i hi j hj hn) c).pow) hp
 have hu:=natDegree_le_of_dvd (hl.mul_dvd hx hy) hg
 have hs' (i) (_:i∈S):=pow_ne_zero (t i) (X_sub_C_ne_zero ((i-c)⁻¹))
 have hp' (j) (hj:j∈J):(lA3 j.natDegree c j)^(p j)≠0:=
  pow_ne_zero _ (fun he=>(h.prime j hj).ne_zero
   (lA8 _ _ (he.trans (lBg c j.natDegree).symm)))
 rw[natDegree_mul (prod_ne_zero_iff.mpr hs') (prod_ne_zero_iff.mpr hp'),
  natDegree_prod _ _ hs',natDegree_prod _ _ hp'] at hu
 refine le_trans ?_ hu
 apply Nat.add_le_add
 · exact sum_le_sum (fun i _=>by rw[natDegree_pow,natDegree_X_sub_C,mul_one])
 exact sum_le_sum (fun j hj=>by rw[natDegree_pow,pyP (hv j hj),mul_comm])
theorem pyK(h:boR S id J id)(hc:c∉S)
  (hv:∀j∈J,eval c j≠0)(hg:G≠0)
  (hs:∀i∈S,(Polynomial.X-C (C ((i-c)⁻¹)))^(t i)∣G)
  (hp:∀j∈J,((lA3 j.natDegree c j).map C)^(p j)∣G):
  (∑i∈S,t i) + ∑j∈J,j.natDegree*p j≤G.natDegree:=by
 let a:=(Bivariate.swap G).natDegree
 have hn:(Bivariate.swap G).coeff a≠0:=by
  rw[show a=_ from rfl,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr ((map_ne_zero_iff _ Bivariate.swap.injective).mpr hg)
 have hh:((Bivariate.swap G).coeff a).natDegree≤G.natDegree:=by
  apply(mE1 (q:=Bivariate.swap G)).mp
  exact le_of_eq (congrArg natDegree (Bivariate.swap.symm_apply_apply G))
 apply le_trans _ hh
 refine pyN h hc hv hn ?_ (fun j hj=>pyr (hp j hj) a)
 intro i hi
 apply pyr
 rw[Polynomial.map_sub,map_X,map_C]
 exact hs i hi
end abk.Polar.pxV
end
end
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.Polar.pxV
open Finset Polynomial
open scoped Polynomial Classical
open pxZ mFk abk.Square
variable{F:Type*} [Field F]{m p d n E e H M A k:ℕ}{s S t:Finset F}
  {q:Polynomial (Polynomial (Polynomial F))}{U:F[X]}{f g:F→F[X]}{c:F}
  {P Q:mFg F}{w w':ℕ}
/- PinCharge71 -/
section
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
def charge(S:Finset F)(U:F[X])(P Q:mFg F)(q:Tri)(k:ℕ):=
 (∑x∈S,pxZ.adO q x (U.eval x)^2) +
  ∑j∈bjx (P.D*Q.D),j.natDegree*exponent P Q q k j
theorem px2(hp:P.D≠0)(hq:Q.D≠0)(he:Q.D.natDegree=P.D.natDegree):
  (∑x∈S,pxZ.adO q x (U.eval x)^2)+2*k*mFk.mass P Q q ≤
   charge S U P Q q k+2*P.D.natDegree*k*(k+1):=by
 have hd:=pyd (mul_ne_zero hp hq)
 rw[natDegree_mul hp hq,he,←two_mul] at hd
 rw[charge,add_assoc,←hd,mFk.mass,px5,mul_sum,sum_mul,sum_mul,←sum_add_distrib]
 apply Nat.add_le_add_left
 apply sum_le_sum
 intro j hj
 simp only[id_eq]
 rw[mul_left_comm (2*k),mul_assoc j.natDegree _ k,mul_assoc j.natDegree _ (k+1),←mul_add]
 apply Nat.mul_le_mul_left
 rw[exponent,mul_assoc (depth (P.D*Q.D) j),mul_comm (depth (P.D*Q.D) j)]
 omega
theorem px3{S':Finset F}{U':F[X]}
  (hp:kSb P w S t g)(hq:kSb Q w' S t g)(hcop:IsCoprime P.D Q.D)
  (hg:∀z∈t,(g z).natDegree≤d)
  (hh:∀i,narrow ((shift E d (C c) q).coeff i) H)
  (hroom:(2*k+1)*H<t.card)(ht:k<t.card)
  (hv:eval c (P.D*Q.D)≠0)
  (hc:c∉S)(he:q.natDegree=k)(hm:0<k)
  (hx:Fit q E d)(hprim:q.IsPrimitive)
  (hs:∀x∈S,(x-c)⁻¹∈S')(hu:∀x∈S,U'.eval ((x-c)⁻¹)=U.eval x/(x-c)^d)
  (hn:a6V k S' U' (shift E d (C c) q)≠0):
  charge S U P Q q k≤(a6V k S' U' (shift E d (C c) q)).content.natDegree:=by
 have hq':q≠0:=by
  intro h
  rw[h,natDegree_zero] at he
  exact hm.ne he
 have hgood (j:F[X]) (hj:j∈bjx (P.D*Q.D)):eval c j≠0:=by
  obtain⟨r,hr⟩:=UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors
   (Multiset.mem_toFinset.mp hj)
  rw[hr,eval_mul] at hv
  exact left_ne_zero_of_mul hv
 unfold charge
 apply pyK (t:=fun i=>pxZ.adO q i (U.eval i)^2) (p:=exponent P Q q k) (pyy (mul_ne_zero hp.nonzero hq.nonzero) (hp.free.mul_left hq.free))
  hc hgood (mt content_eq_zero_iff.mp hn)
 · intro x h
   refine aj2 (lAE.trans he) hm ?_ (hs x h) (hu x h) ?_
   · simpa only[pxZ.adO,he,mul_one] using
      ord_le (y:=C (C (U.eval x))) (u:=1) (prime_X_sub_C (C x)) hprim
   intro j
   have hs':=px9 (y:=U.eval x) (show x≠c by intro h';exact hc (h' ▸ h)) hx hq'
   apply dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_right hs' j))
   simpa only[pxZ.adO,mul_one] using
    pyu (P:=shift E d (C c) q) (u:=1) (y:=C (C (U.eval x/(x-c)^d)))
     (prime_X_sub_C (C ((x-c)⁻¹))) j
 exact fun j hj=>px0 hp hq hcop hg he hm ht hx hh hroom hj
end
/- PinFlat71 -/
section
variable[Fintype F][CharP F p]
theorem px8(h₁:kSb P w S t g)(h₂:kSb Q w' S t g)
  (hcop:IsCoprime P.D Q.D)(hdeg:Q.D.natDegree=P.D.natDegree)
  (hg:∀z∈t,(g z).natDegree≤d)(hroom:(2*m+1)*H<t.card)(ht':m<t.card)
  (hc:mFj F p M n E e d)(hn:S.card≤n)
  (ht:Instance S U f s A d)(hr:mFi q s f)
  (he:q.natDegree=m)(hm:0< m)(hM:m≤M)
  (hx:Fit q E d)(hz:∀i,narrow (q.coeff i) H)
  (hy:resultant q (derivative q) m m≠0)(hb:resultant q (mFN q) m m≠0)
  (hcard:n+2*P.D.natDegree+4*M*E+s.card*E<Fintype.card F)(hprim:q.IsPrimitive):
  s.card*(A-d)≤ mGk M (e-charge S U P Q q m) (A-d)*H:=by
 let R:=resultant q (derivative q) m m*resultant q (mFN q) m m
 have hR:R.natDegree≤4*M*E:=by
  let v:=Size.deg F[X]
  have hq:v.lift.ok q E:=hx.limit
  have h₁:=v.res m m hq (v.lzq hq)
  have h₂:=v.res m m hq (show v.lift.ok (mFN q) E from hx.mFP.limit)
  apply le_trans (v.mul h₁ h₂)
  rw[show m*E+m*E+(m*E+m*E)=4*m*E by ring]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hM)
 have hw (z:F) (hz:z∈s):(slope q f z).natDegree≤E:=by
  have hk:Fit (specialize q z) E d:=hx.lzY (evalRingHom z)
  exact(hk.dy.lzy (ht.deg z hz)).trans (Nat.sub_le _ _)
 let D:=P.D*Q.D
 have hD:D≠0:=mul_ne_zero h₁.nonzero h₂.nonzero
 have hd:D.roots.toFinset.card≤2*P.D.natDegree:=by
  apply Multiset.toFinset_card_le _ |>.trans
  apply(card_roots' _).trans
  rw[show D=P.D*Q.D from rfl,natDegree_mul h₁.nonzero h₂.nonzero,hdeg,two_mul]
 have hsize:=(card_union_le S D.roots.toFinset).trans (Nat.add_le_add hn hd)
 obtain⟨c,hbad,hc₁,hc₂⟩:=lze R (s:=s) (slope q f) (mul_ne_zero hy hb)
  hR hw (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hsize _) _) hcard)
 have hcs:c∉S:=fun h=>hbad (mem_union_left _ h)
 have hcd:eval c (P.D*Q.D)≠0:=fun h=>hbad (mem_union_right _
  (Multiset.mem_toFinset.mpr ((mem_roots hD).mpr h)))
 obtain⟨S',U',hS',hU',hs',hu',htm⟩:=pyt ht hcs
 have hp:(speed F) (C c)=0:=by rw[lAQ,derivative_C]
 have hv:=hx.lAK (C c)
 have hz':∀i,narrow ((shift E d (C c) q).coeff i) H:=
  (Size.deg F).lAH (q:=q) (E:=E) (d:=d) (c:=C c) (natDegree_C _).le hz
 dsimp only[R] at hc₁
 rw[eval_mul] at hc₁
 refine pxZ.aav hc (hS'.le.trans hn) (hU'.trans hn) htm (hr.move hx ht.deg c)
  (lAE.trans he) hm hM hv hz' ?_ ?_
  (mF2 hx (hm.trans_eq he.symm) hr ht.deg hc₂) (px3 h₁ h₂ hcop hg hz' hroom ht'
   hcd hcs he hm hx hprim hs' hu')
 · intro h
   apply(left_ne_zero_of_mul hc₁)
   rw[←lAI (c:=C c) hx,h,eval_zero]
 intro h
 apply(right_ne_zero_of_mul hc₁)
 rw[mFN,←lAD hx hp]
 rw[mFN] at h
 rw[h,eval_zero]
end
end abk.Polar.pxV
end
end
/- PinCost71 -/
section
set_option maxRecDepth 16000
set_option maxHeartbeats 800000
noncomputable section
namespace abk.Polar.pxV
open Finset
theorem effective {ι : Type*} {S : Finset ι} (v : ι → ℕ) {k j W A d b m P «Z» : ℕ}
  (hl:∀x∈S,v x≤k)
  (hc:W+j*(d-2*b)+(∑x∈S,(m-j-v x))≤ m*A+P)
  (hd:2*b≤d)(he:j*(d-2*b)≤ m*A)
  (hz : (∑ x ∈ S, v x ^ 2) + 2*k*P ≤ «Z» + 2*b*k*(k+1)) :
  k*(S.card+W)+k*W-k*k*d-«Z» ≤
   k*S.card+2*b*k+2*k*(m*A-j*(d-2*b))-k*k*(d-2*b)-S.card*pxW.ajE k (m-j):=by
 have hv:=sum_le_sum (s:=S) (fun x hx=>pxZ.pyE (a:=m-j) (hl x hx))
 rw[sum_const,smul_eq_mul,sum_add_distrib, ←Finset.mul_sum] at hv
 have hw:W+(∑x∈S,(m-j-v x))≤ m*A-j*(d-2*b)+P:=by omega
 have hh:=Nat.mul_le_mul_left (2*k) hw
 rw[Nat.mul_add,Nat.mul_add (2*k) _ P] at hh
 have ad3:k*k*d=k*k*(d-2*b)+2*b*k*k:=by
  rw[show 2*b*k*k=k*k*(2*b) by ring, ←Nat.mul_add,Nat.sub_add_cancel hd]
 rw[Nat.mul_add _ k 1,Nat.mul_one] at hz
 rw[show k*(S.card+W)+k*W=k*S.card+2*k*W by ring,pxW.ajE]
 omega
end abk.Polar.pxV
end
end
/- PinQuotaTable71 -/
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.Polar.pxV
open Finset
def m5r(M m n b A d₀ q:ℕ):Prop:=
 ∀k j:ℕ,1≤k→k+j≤M →
  k*(k*n+2*b*k+2*k*(m*A-j*d₀)-k*k*d₀-n*pxW.ajE k (m-j))≤q
structure Profile(p N L n b A d m M E H e q:ℕ):Prop where
 aNJ:mFC M E d H n m b M 1 b p
 mFn:E≤ m*A+(M*b+M*b)
 akE:0<E
 degree:M<p
 bound:2*M*d≤n+2*E
 mFA:M*(n+E)+M*E≤e+M*M*d
 char:e<p
 field:e*(2*M)<N
 agI:n+2*b+4*M*E+L*E<N
 aNg:m5r M m n b A (d-2*b) q
 flat:M*e≤p*q
 anE:(4*q+(4*M+1)*(A-d))*H+M*(A-d)<L*(A-d)
 base:2*b≤d
 low:M*(d-2*b)≤ m*A
 agE:(2*M+1)*H<L
def scan(u q:ℕ):Bool:=
 (List.range 42).all fun k=>(List.range (42-k)).all fun j=>
  decide (k*(k*262144+2*u*k+2*k*(28*178469-j*(131071-u))
   - k*k*(131071-u)-262144*pxW.ajE k (28-j))≤q)
theorem d3B{u q:ℕ}(h:scan u q=true):
  m5r 41 28 262144 u 178469 (131071-u) q:=by
 intro k j _ hkj
 have h₁:=List.all_eq_true.mp h k (List.mem_range.mpr (by omega))
 exact of_decide_eq_true (List.all_eq_true.mp h₁ j (List.mem_range.mpr (by omega)))
theorem first:m5r 41 28 262144 11306 178469 (131071-11306) 1375361469:=
 d3B (by decide+kernel)
theorem middle:m5r 41 28 262144 11317 178469 (131071-11317) 1375921732:=
 d3B (by decide+kernel)
theorem last:m5r 41 28 262144 11497 178469 (131071-11497) 1385089672:=
 d3B (by decide+kernel)
theorem below{u q b a:ℕ}(hu:b+a≤u)
  (hc:m5r 41 28 262144 u 178469 (131071-u) q):
  m5r 41 28 262144 b 178469 (131071+b-a-2*b) q:=by
 have hb:b≤u:=by omega
 have hd:131071-u≤131071+b-a-2*b:=by omega
 intro k j hk hkj
 refine le_trans ?_ (hc k j hk hkj)
 apply Nat.mul_le_mul_left
 have h₁:=Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2 hb)
 have h₂:=Nat.mul_le_mul_left (2*k)
  (Nat.sub_le_sub_left (Nat.mul_le_mul_left j hd) (28*178469))
 have h₃:=Nat.mul_le_mul_left (k*k) hd
 omega
end abk.Polar.pxV
end
end
/- PinPrime71 -/
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.Polar.pxV
open Finset Polynomial
open scoped Polynomial Classical
open pxZ mFk abk.Square
variable{F:Type*} [Field F]{m p d n E e H M A k:ℕ}{s S t:Finset F}
  {q:Polynomial (Polynomial (Polynomial F))}{U:F[X]}{f g:F→F[X]}{c:F}
  {P Q:mFg F}{w w':ℕ}
variable{B:ℕ}{r:Polynomial (Polynomial (Polynomial F))}
variable[Fintype F][CharP F p][Fact p.Prime]
theorem pyi(h:Profile p (Fintype.card F) t.card S.card P.D.natDegree A d m M E H e B)
  (h₁:kSb P w S t g)(h₂:kSb Q w' S t g)
  (hcop:IsCoprime P.D Q.D)(hdeg:Q.D.natDegree=P.D.natDegree)
  (hg:∀z∈t,(g z).natDegree≤d)
  (hn:q*r≠0)(hm:(q*r).natDegree≤M)(hw:Fit (q*r) E d)(hh:mE2 (q*r)≤H)
  (ho:mFk.grade d q+r.natDegree*(d-2*P.D.natDegree) +
     (∑x∈S,(m-r.natDegree-pxZ.adO q x (U.eval x))) ≤
      m*A+mFk.mass P Q q)
  (hi:Irreducible q)(hy:0<q.natDegree)(hz:0< mE2 q):
  Fee A d (pyH M B (A-d)) t.card S U q:=by
 have hc:mFj F p M S.card E e d:=
  ⟨h.degree,h.bound,h.mFA,h.char,h.field⟩
 rw[natDegree_mul hi.ne_zero (right_ne_zero_of_mul hn)] at hm
 rw[mE4 hi.ne_zero (right_ne_zero_of_mul hn)] at hh
 have hk:q.natDegree≤M:=by omega
 intro s f ht hr hL
 by_cases hflat:mFN q=0
 · have hs:S.card+4*M*E+t.card*E<Fintype.card F:=by have:=h.agI;omega
   exact pyh hc le_rfl hs h.flat hi.ne_zero hk (hw.factor hn (dvd_mul_right _ _))
    hz hflat ht hr hL
 let W:=mFk.grade d q
 have hfit:=pym d q
 have hw':W≤E:=mE8.mp (hw.factor hn (dvd_mul_right _ _))
 have hd:q.natDegree*d≤W:=
  (Nat.le_add_left _ _).trans (hfit _ (mt leadingCoeff_eq_zero.mp hi.ne_zero))
 have hp:=px1 hc hw' hk hd
 have hprim:=hi.isPrimitive hy.ne'
 let v:=fun x=>pxZ.adO q x (U.eval x)
 have hl (x:F) (_:x∈S):v x≤q.natDegree:=by
  simpa only[v,pxZ.adO,mul_one] using
   mFk.ord_le (y:=C (C (U.eval x))) (u:=1) (prime_X_sub_C (C x)) hprim
 have he':r.natDegree*(d-2*P.D.natDegree)≤ m*A:=
  (Nat.mul_le_mul_right _ (show r.natDegree≤M by omega)).trans h.low
 have he:=(Nat.mul_le_mul_left q.natDegree (effective v hl ho h.base he'
  (px2 h₁.nonzero h₂.nonzero hdeg))).trans
  (h.aNg q.natDegree r.natDegree hy hm)
 have hcard:S.card+2*P.D.natDegree+4*q.natDegree*W+s.card*W<Fintype.card F:=by
  apply lt_of_le_of_lt _ h.agI
  gcongr
 have hroom:(2*q.natDegree+1)*mE2 q<t.card:=by
  apply lt_of_le_of_lt _ h.agE
  gcongr
  omega
 have hkt:q.natDegree<t.card:=by
  apply lt_of_le_of_lt _ hroom
  exact(show q.natDegree≤2*q.natDegree+1 by omega).trans (Nat.le_mul_of_pos_right _ hz)
 have hx:=px8 h₁ h₂ hcop hdeg hg hroom hkt hp le_rfl ht hr rfl hy le_rfl
  hfit (mE3.mp le_rfl) (mHb hi hy hp.fac) (mHc hi hy hflat) hcard hprim
 exact hx.trans ((Nat.mul_le_mul_right _ (pyz hk he)).trans (Nat.le_add_right _ _))
end abk.Polar.pxV
end
end
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.Polar.pxV
open Polynomial Finset abk.Square mFk
open scoped Polynomial Classical
variable{F:Type*} [Field F]
/- PinGenerateMass71 -/
section
variable{M E A d H m w w':ℕ}{S t:Finset F}{U:F[X]}{g:F→F[X]}
variable{P Q:mFg F}{q b r:Polynomial (Polynomial (Polynomial F))}
theorem px4
  (sep:boR S id (bjx (P.D*Q.D)) id)
  (ha:∀j∈bjx (P.D*Q.D), ¬ j.map C∣(side P Q j).α)
  (hπ:(P.D*Q.D).natDegree=2*P.D.natDegree)
  (hn:q≠0)(hb:2*P.D.natDegree≤d)
  (hq:mFk.grade d q≤ m*A+mFk.mass P Q q)
  (ho:∀x∈S,m≤pxZ.adO q x (U.eval x))
  (hne:P.D*Q.D≠0)(he:q=b*r):
  mFk.grade d b+r.natDegree*(d-2*P.D.natDegree) +
   (∑x∈S,(m-r.natDegree-pxZ.adO b x (U.eval x)))≤ m*A+mFk.mass P Q b:=by
 subst q
 have hn₁:=left_ne_zero_of_mul hn
 have hn₂:=right_ne_zero_of_mul hn
 have hD: ∑j∈bjx (P.D*Q.D),(id j).natDegree*depth (P.D*Q.D) j
   = 2*P.D.natDegree:=(pyd hne).trans hπ
 have ad3:=sep.j4x (d:=d-2*P.D.natDegree) (r:=fun x=>U.eval x)
  (α:=fun j=>(side P Q j).α) (β:=fun j=>(side P Q j).β) hD hn₂
 rw[Nat.sub_add_cancel hb] at ad3
 change mFk.mass P Q r+r.natDegree*(d-2*P.D.natDegree) +
  (∑x∈S,(pxZ.adO r x (U.eval x)-r.natDegree))≤ mFk.grade d r at ad3
 have hsum:
   (∑x∈S,(m-r.natDegree-pxZ.adO b x (U.eval x))) ≤
   ∑x∈S,(pxZ.adO r x (U.eval x)-r.natDegree):=by
  apply sum_le_sum
  intro x hx
  have hr:pxZ.adO (b*r) x (U.eval x) =
    pxZ.adO b x (U.eval x)+pxZ.adO r x (U.eval x):=
   ord_mul (prime_X_sub_C _) hn₁ hn₂
  have:=ho x hx
  omega
 have hmass:mFk.mass P Q (b*r)=mFk.mass P Q b+mFk.mass P Q r:=
  px7 sep.prime ha hn₁ hn₂
 rw[pyn hn₁ hn₂,hmass] at hq
 omega
end
/- PinGenerate71 -/
section
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
variable{M E A d H m w w':ℕ}{S t:Finset F}{U:F[X]}{g:F→F[X]}
variable{P Q:mFg F}
theorem pyl(ht:Instance S U g t A d)(hp:kSb P w S t g)
  (hq:kSb Q w' S t g)(hc:IsCoprime P.D Q.D)
  (hF:Fast P.D P.α P.β w)(hG:Fast Q.D Q.α Q.β w')
  (h:mFC M E d H S.card m P.D.natDegree M w Q.D.natDegree w')
  (he:E≤ m*A+(M*P.D.natDegree+M*Q.D.natDegree))(he':0<E)
  (hT:t.Nonempty)(hh:Q.D.natDegree=P.D.natDegree)
  (hb:2*P.D.natDegree≤d):
  ∃q:Aj,q≠0∧q.natDegree≤M∧Fit q E d ∧
   (∀i,narrow (q.coeff i) H)∧mFi q t g ∧
   ∀b r:Aj,q=b*r →
    mFk.grade d b+r.natDegree*(d-2*P.D.natDegree) +
     (∑x∈S,(m-r.natDegree-pxZ.adO b x (U.eval x))) ≤
      m*A+mFk.mass P Q b:=by
 obtain⟨v,hv,h₁,h₂,h₃⟩:=mFW h U
 obtain⟨hM,hf,hz⟩:=mGA (v:=v)
 have hrel:=mGz hv
 refine⟨relation v,hrel,hM,fun i hi=>(hf i hi).trans (Nat.sub_le _ _),hz,?_,?_⟩
 · intro z hz'
   obtain⟨T,hs,hA,hu⟩:=ht.apE z hz'
   have hd:=mFS hp hq hc hF hG hz' hs hu h₁ h₂ h₃
   have hw:Fit (specialize (relation v) z) (E-1) d:=hf.lzY (evalRingHom z)
   have hj:=hw.lzy (ht.deg z hz')
   by_contra hn
   have hk:=(natDegree_le_of_dvd hd hn).trans hj
   rw[natDegree_mul (pow_ne_zero _ (lz2 T))
     (mul_ne_zero (pow_ne_zero _ hp.nonzero) (pow_ne_zero _ hq.nonzero)),
    natDegree_mul (pow_ne_zero _ hp.nonzero) (pow_ne_zero _ hq.nonzero),
    natDegree_pow,lz0,natDegree_pow,natDegree_pow] at hk
   have:=Nat.mul_le_mul_left m hA
   omega
 obtain⟨z,hz'⟩:=hT
 have hn:=mul_ne_zero hp.nonzero hq.nonzero
 have sep:=pyy hn (hp.free.mul_left hq.free)
 let J:=bjx (P.D*Q.D)
 let u:=depth (P.D*Q.D)
 let α:=fun p=>(side P Q p).α
 let β:=fun p=>(side P Q p).β
 have hπ:(P.D*Q.D).natDegree=2*P.D.natDegree:=by
  rw[natDegree_mul hp.nonzero hq.nonzero,hh,two_mul]
 have hsides (j:F[X]):∃w,kSb (side P Q j) w S t g ∧
   Fast (side P Q j).D (α j) (β j) w∧(side P Q j).mFz M E d H M w v=0:=by
  have Hs:side P Q j=P∨side P Q j=Q:=by unfold side;split<;>simp
  unfold α β
  rcases Hs with h|h
  · refine⟨w,?_⟩
    rw[h]
    exact⟨hp,hF,h₂⟩
  refine⟨w',?_⟩
  rw[h]
  exact⟨hq,hG,h₃⟩
 have hi (j:F[X]) (hj:j∈J):IsCoprime (id j) ((α j).map (evalRingHom z)):=by
  obtain⟨w,h,_,_⟩:=hsides j
  have hj':j∣(side P Q j).D:=by
   have hm:depth (P.D*Q.D) j≠0:=
    (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hj)).ne'
   exact(dvd_pow_self j hm).trans (pyD hp.nonzero hq.nonzero hc hj)
  exact(h.clean z hz').of_isCoprime_of_dvd_left hj'
 have ha:=sep.clean hi
 have hpins (j:F[X]) (hj:j∈J) (i:ℕ):
   (id j).map C^(M*u j-i*u j)∣(taylor (β j) (aQI (α j) (relation v))).coeff i:=by
  obtain⟨w,h,f,r⟩:=hsides j
  exact pyw (sep.prime j hj) (ha j hj) (pyD hp.nonzero hq.nonzero hc hj)
   (fun _ hi=>mGw h.nonzero h.first h.second f r hi) i
 have hm:=px6 sep.prime hrel hpins
 change (∑j∈bjx (P.D*Q.D),j.natDegree*depth (P.D*Q.D) j)*M ≤
  mFk.mass P Q (relation v) at hm
 rw[pyd hn,hπ,two_mul,add_mul,mul_comm P.D.natDegree] at hm
 have hgrade:mFk.grade d (relation v)≤ m*A+mFk.mass P Q (relation v):=by
  rw[hh] at he
  exact le_trans (mE8.mp hf) (by omega)
 have ho (x:F) (hx:x∈S):m≤pxZ.adO (relation v) x (U.eval x):=by
  apply pyq (prime_X_sub_C _) hrel
  intro j
  rw[mul_one]
  exact pyF hv h₁ x hx j
 exact fun _ _ heq=>px4 sep ha hπ hrel hb hgrade ho hn heq
end
end abk.Polar.pxV
end
end
/- PinChord71 -/
section
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.Polar.pxV
open Polynomial Finset
open scoped Polynomial Classical
def pxY(F:Type*)[Field F][Fintype F](p:ℕ):Prop:=
 ∀{S t:Finset F} {U:F[X]} {g:F→F[X]} {P Q:mFg F}
  {A d m M E H e B:ℕ},
  Instance S U g t A d→kSb P 1 S t g→kSb Q p S t g→IsCoprime P.D Q.D →
  Fast P.D P.α P.β 1→Fast Q.D Q.α Q.β p→Q.D.natDegree=P.D.natDegree →
  0<M→t.Nonempty →
  Profile p (Fintype.card F) t.card S.card P.D.natDegree A d m M E H e B→False
end abk.Polar.pxV
end
end
/- PinImpossible71 -/
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.Polar.pxV
open Finset Polynomial
open scoped Polynomial Classical
open pxZ mFk abk.Square
variable{F:Type*} [Field F]{m p d n E e H M A k:ℕ}{s S t:Finset F}
  {q:Polynomial (Polynomial (Polynomial F))}{U:F[X]}{f g:F→F[X]}{c:F}
  {P Q:mFg F}{w w':ℕ}
variable{B:ℕ}{r:Polynomial (Polynomial (Polynomial F))}
variable[Fintype F][CharP F p][Fact p.Prime]
theorem impossible:pxV.pxY F p:=by
 intro S t U g P Q A d m M E H e B ht hp hq hc hF hG hh hM hT h
 obtain⟨q,hn,hm,hf,hz,hr,ho⟩:=pyl (m:=m) (M:=M) (E:=E) (H:=H)
  ht hp hq hc hF hG (by rw[hh];exact h.aNJ) (by rw[hh];exact h.mFn)
  h.akE hT hh h.base
 have hpay:Fee A d (pyH M B (A-d)) t.card S U q:=by
  apply pyg _ hn
  · intro b he hi hy hZ
    obtain⟨r,rfl⟩:=he
    intro t' g' h₁ h₂ h₃
    exact pyi h hp hq hc hh ht.deg hn hm hf (mE3.mpr hz) (ho b r rfl)
     hi hy hZ h₁ h₂ h₃
  unfold pyH
  exact(Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_add_left _ _)
 exact h.anE.not_ge ((hpay ht hr le_rfl).trans (Nat.add_le_add
  (Nat.mul_le_mul_left _ (mE3.mpr hz)) (Nat.mul_le_mul_right _ hm)))
end abk.Polar.pxV
end
end
end
end
section
set_option Elab.async false
set_option linter.all false
set_option linter.unusedSectionVars false
/- Adapted from the slope argument in Estuary001, 026, 027 and 029 at 39db4b51. -/
/- HemlockTable71 -/
noncomputable section
namespace abk.a5m.Orbit.j4h
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
section
open abk.Polar
def scan(b u q:ℕ):Bool:=
 (List.range 55).all fun k=>(List.range (55-k)).all fun j=>
  decide (k*(k*(247500+(u-4368))+2*b*k+2*k*(39*178276-j*(131071-u))
   - k*k*(131071-u)-247500*pxW.ajE k (39-j))≤q)
theorem below{b a e v u q:ℕ}(hl:4368≤b)(hb:b≤v)
  (ht:b+a+e≤u)(h:scan v u q=true):
  pxV.m5r 54 39 (247500+a+e) b 178276 (131071+b-a-2*b) q:=by
 have hd:131071-u≤131071+b-a-2*b:=by omega
 intro k j _ hkj
 have h₁:=List.all_eq_true.mp h k (List.mem_range.mpr (by omega))
 refine le_trans ?_ (of_decide_eq_true (List.all_eq_true.mp h₁ j (List.mem_range.mpr (by omega))))
 apply Nat.mul_le_mul_left
 have hz:=Nat.mul_le_mul_left k (show 247500+a+e≤247500+(u-4368) by omega)
 have hx:=Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2 hb)
 have hy:=Nat.mul_le_mul_left (2*k)
  (Nat.sub_le_sub_left (Nat.mul_le_mul_left j hd) (39*178276))
 have hw:=Nat.mul_le_mul_left (k*k) hd
 have hn:=Nat.mul_le_mul_right (pxW.ajE k (39-j)) (show 247500≤247500+a+e by omega)
 omega
theorem pxX:scan 15091 15091 3977093349=true :=Kq
end
/- HemlockRate71 -/
section
open Finset abk.Polar
theorem mHd(n H:ℕ):abe 54 H n 39 0=780*n*(H+1):=by
 rw[mHe,mul_zero,add_zero,show(∑i:Fin 39,(39-i.val))=780 by decide+kernel]
theorem mHf(b H p:ℕ)(h:54*p≤H):
  mFI 54 H b 54 p=1485*b*(H+1)+27720*b*p:=
 mFE (t:=26235) h Kq Kq Kq
theorem mG7(E d H:ℕ):
  55*E*(H+1)≤abd 54 E d H+1485*d*(H+1):=
 mG6 (M:=54) Kq E d H
theorem mGE(b a e H:ℕ)
  (hh:54*2130706433≤H)
  (hc:780*(247500+a+e)*(H+1)+(1485*b*(H+1)+27720*b*1+
    (1485*b*(H+1)+27720*b*2130706433))+1485*(131071+b-a)*(H+1) <
    55*(39*178276+108*b)*(H+1)):
  mFC 54 (39*178276+108*b) (131071+b-a) H (247500+a+e) 39 b 54 1 b 2130706433:=by
 rw[mFC,mHd,mHf b H 1 (by omega),mHf b H _ hh]
 exact Nat.add_lt_add_iff_right.mp (hc.trans_le (mG7 ..))
abbrev Covers(b a e H q:ℕ):=pxV.Profile 2130706433 pxU.mFJ
 173268438984718289 (247500+a+e) b 178276 (131071+b-a) 39 54
 (39*178276+108*b) H 600000000 q
theorem gbX{b a e:ℕ}(hb:4368≤b)(hu:b+a≤15091)
  (hd:127607≤131071+b-a)(he:e=0):∃H q,Covers b a e H q:=by
 subst e
 refine⟨300000000000,3977093349,mGE _ _ _ _ (by decide) ?_,?_,?_,by decide,
   ?_,?_,by decide,?_,?_,below hb (by omega) (by omega) pxX,by decide,?_,?_,?_,?_⟩ <;>
   (try simp only[pxU.mFJ])<;>omega
end
end abk.a5m.Orbit.j4h
end
end
section
set_option linter.all false
set_option Elab.async false
/- Moved unchanged from the Estuary series at 39db4b51 to shorten the import path. -/
set_option linter.unusedSectionVars false
/- Carry71 -/
section
set_option autoImplicit false
section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark abk.Protocol
open a6J.a6M (p σ dN5)
open scoped Classical
variable{u:dNw}{f g h:a5j}{s t:Finset K}{a b n:ℕ}
open cfN
variable{P Q R:dNu}{z:K}{i:I}
variable{E:Type} [CommRing E]
variable{w y c:K}{T:Descent u f s t P Q R w}{C:Conductor T}
namespace Kernel
variable(G:Kernel C)
theorem dNQ{D:Polynomial K}(hD:Generator G.ajE (aNz G.ajE) D):
  ∃r' g',Scalar r' g' t (131071+G.B.natDegree-G.abe D) ∧
   (∀z∈t,T.g z-T.g w=(G.ajE*D)*g' z) ∧
   ∀z∈t,zeros u f z⊆marks r' (g' z):=by
 have hn:=mul_ne_zero G.dNW hD.nonzero
 have hi:dNv (G.ajE*D):=by
  intro i
  rw[Polynomial.eval_mul]
  exact mul_ne_zero (G.dNX i) (hD.agI i)
 have hf:aNz (G.ajE*D)=G.ajE*D:=(map_mul aNz _ _).trans hD.dNx.symm
 choose! g' hg using G.length hD
 let r':=fun i=>(T.word i-Polynomial.eval (P1.node i) (T.g w)) /
  Polynomial.eval (P1.node i) (G.ajE*D)
 refine⟨r',g',⟨⟨?_,?_,?_,T.mass⟩,?_,?_⟩,hg,?_⟩
 · intro z hz y hy he
   apply T.inj hz hy
   suffices T.g z-T.g w=T.g y-T.g w from sub_left_inj.mp this
   rw[hg z hz,hg y hy,he]
 · intro z hz
   by_cases ha:g' z=0
   · simp[ha]
   have hx:=(Polynomial.natDegree_sub_le (T.g z) (T.g w)).trans
    (max_le (T.degree hz) (T.degree T.center))
   rw[hg z hz,Polynomial.natDegree_mul hn ha,
    Polynomial.natDegree_mul G.dNW hD.nonzero,G.dNV] at hx
   obtain⟨ha',hb'⟩:=C.size
   have hc:=G.alA
   unfold abe fee
   omega
 · intro z hz
   apply(T.scalar.mass z hz).trans
   apply card_le_card
   intro i hi'
   refine mem_filter.mpr ⟨mem_univ i,(eq_div_iff (hi i)).mpr ?_⟩
   rw[mul_comm,←Polynomial.eval_mul,←hg z hz,Polynomial.eval_sub,(mem_filter.mp hi').2]
 · intro i
   dsimp only[r']
   rw[map_div₀,map_sub,T.prime,←dNP,←dNP,hf,T.fixed w T.center]
 · intro z hz
   apply mul_left_cancel₀ hn
   have hx:=congrArg aNz (hg z hz)
   rw[map_sub,T.fixed z hz,T.fixed w T.center,map_mul,hf] at hx
   exact hx.symm.trans (hg z hz)
 · intro z hz i hi₀
   refine mem_filter.mpr ⟨mem_univ i,(eq_div_iff (hi i)).mpr ?_⟩
   rw[mul_comm,←Polynomial.eval_mul,←hg z hz,Polynomial.eval_sub,T.hit hz hi₀]
end Kernel
end abk.a5m.Orbit
end
end
/- SlopeIdentity71 -/
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.cfN
open MvPolynomial Finset Module ProximityPrize.Benchmark abk.Protocol
open scoped Polynomial Classical
variable{u:dNw}{f g:a5j}{s:Finset K}
variable{ν:Type} [Fintype ν]{w:ν→ℕ}{a b d t h n:ℕ}
open a6J.a6M (p σ)
variable{P Q R:dNu}
open abk.Square
variable{T S W:Line u}
open a6J.a6M (dN5)
theorem dN9{t:Finset K}(h:dNs u f t)(hs:Family u f s):
  ∃G P Q R:dNu,G≠0∧thin 8 G∧Reduced P Q R ∧
   ∀z∈s,value z G≠0→value z P*f z+value z Q*dN5 f z=value z R:=by
 obtain⟨T,ht⟩:=join h
 have hl:short T:=ht
 obtain⟨ha,hb⟩:=hl.akE h
 obtain⟨G,P,Q,R,hg,hp,hq,hr,hpr⟩:=extract ha T.B T.R
 have hpn:P≠0:=right_ne_zero_of_mul (hp ▸ ha:G*P≠0)
 have hqn:Q≠0:=right_ne_zero_of_mul (hq ▸ hb:G*Q≠0)
 have hthin:thin 8 G:=⟨(dNG hpn hp 1).trans hl.dOg.1,(dNG hpn hp 2).trans hl.dOg.2⟩
 refine⟨G,P,Q,R,hg,hthin,⟨hpr,hpn,hqn,fun i=>(dOd hg hp i).trans (ht.1 i),
  fun i=>(dOd hg hq i).trans (ht.2.1 i),
  fun i=>(dOd hg hr i).trans (ht.2.2 i)⟩,?_⟩
 intro z hz hn
 have hL:=hl.allowed.compare hs z hz
 rw[hp,hq,hr,map_mul,map_mul,map_mul,mul_assoc,mul_assoc,←mul_add] at hL
 exact mul_left_cancel₀ hn hL
end abk.a5m.cfN
end
end
section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark abk.Protocol
open a6J.a6M (p σ dN5)
open scoped Classical
variable{u:dNw}{f g h:a5j}{s t:Finset K}{a b n:ℕ}
open cfN
variable{P Q R:dNu}{z:K}{i:I}
variable{E:Type} [CommRing E]
section
open abk.Square
/- SlopeMark71 -/
section
private theorem dOe(U:Finset I)(B:I→Finset K)(i:I)(z:K)
  (hi:i∈U)(hz:z∈B i):z∈U.biUnion B:=
 mem_biUnion.mpr ⟨i,hi,hz⟩
theorem dOa(h:Family u f s){G:dNu}(hg:G≠0)(hg':thin 8 G)
  (hr:Reduced P Q R)
  (he:∀z∈s,value z G≠0→value z P*f z+value z Q*dN5 f z=value z R)
  (J:Finset I)(hJ:∀i,defect u P Q R i≠0→i∈J)
  (ad3:8+p*8+J.card*n≤ s.card-b)(hb:133021931750570104≤b)
  (hcst:∀i,(s.filter (fun z=>cfN.point z (defect u P Q R i)=0∧defect u P Q R i≠0)).card≤n):
  ∃t⊆s,b≤t.card∧aAx u f t P Q R:=by
 let B (i:I):=s.filter fun z=>cfN.point z (defect u P Q R i)=0∧defect u P Q R i≠0
 let E:=s.filter fun z=>value z G=0
 let L:=E ∪ J.biUnion B
 have hc:L.card≤8+p*8+J.card*n:=by
  refine(card_union_le ..).trans (Nat.add_le_add (hg'.few (by decide) hg s) ?_)
  exact card_biUnion_le_card_mul _ _ _ (fun i _=>hcst i)
 have hn (z:K) (hz:z∈s \ L):value z G≠0:=by
  intro hv
  exact(mem_sdiff.mp hz).2 (mem_union.mpr (.inl (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,hv⟩)))
 have hd:dNK f (s \ L) P Q R:=
  fun z hz=>he z (mem_sdiff.mp hz).1 (hn z hz)
 have hmass:b≤(s \ L).card:=by
  clear hd hn hcst hJ he hr hg' hg h
  have hl:=le_card_sdiff L s
  have hp:0<8+p*8+J.card*n:=by omega
  omega
 refine⟨s \ L,sdiff_subset,hmass,Family.sub h (show s \ L⊆s from sdiff_subset),hb.trans hmass,hr,?_,hd⟩
 intro z hz i hi
 by_contra hbad
 have hi':z∈B i:=mem_filter.mpr ⟨(mem_sdiff.mp hz).1,dNT hi (hd z hz),hbad⟩
 have hiu:i∈J:=hJ i hbad
 have hbi:z∈J.biUnion B:=dOe J B i z hiu hi'
 exact(mem_sdiff.mp hz).2 (mem_union.mpr (.inr hbi))
end
/- SlopeCost71 -/
section
theorem dOh{m:ℕ}(hs:142007246494427711≤ m):
  8+p*8+(univ:Finset I).card*(8+p*8)≤ m-133021931750570104:=by
 have hc:(univ:Finset I).card=262144:=card_univ.trans IRSProfile.card_index
 rw[hc]
 exact(show 8+p*8+262144*(8+p*8)≤142007246494427711-133021931750570104 by decide+kernel).trans
  (Nat.sub_le_sub_right hs 133021931750570104)
end
end
section
theorem dNS(h:aAx u f s P Q R)(hs:173316889118321015≤ s.card):
  ∃t⊆s,173316884856908147≤t.card∧ ∀z∈t,Clean P Q z:=by
 obtain⟨h₁,h₂,h₃,h₄,_⟩:=affine h
 let D:=dNL s P ∪ dNL s Q
 have hb:=dNM ⟨h₁.le.trans (by decide),h₂⟩ h.red.lp s
 have hc:=dNM ⟨h₃,h₄.le.trans (by decide)⟩ h.red.lq s
 have hd:D.card≤(1+p*1)+(1+p*1):=
  (card_union_le ..).trans (Nat.add_le_add hb hc)
 refine⟨s \ D,sdiff_subset,?_,?_⟩
 · refine le_trans ?_ (le_card_sdiff _ _)
   exact(show 173316884856908147≤173316889118321015-((1+p*1)+(1+p*1))
    by decide+kernel).trans ((Nat.sub_le_sub_right hs _).trans (Nat.sub_le_sub_left hd _))
 intro z hz
 obtain⟨hs,hn⟩:=mem_sdiff.mp hz
 unfold D at hn
 simp only[mem_union,dNL,mem_filter,hs,true_and,not_or,not_not] at hn
 exact⟨hn.1,hn.2,dN0 h z⟩
theorem dNR(h:aAx u f s P Q R)(hs:173316889118321015≤ s.card):
  ∃t⊆s,173268438984718289≤t.card∧ ∀z∈t,Clear P Q z:=by
 obtain⟨t,hs,ht,hc⟩:=dNS h hs
 let D:=t.filter (fun z=>cfN.point z (dNH P Q)=0)
 obtain⟨ha,hb⟩:=dNJ h
 have he:encode (dNH P Q)≠0:=
  fun hn=>dNI h (dNO _ (ha.trans_lt (by decide)) hn)
 have hd:D.card≤22737+p*22737:=by
  refine le_trans ?_ ((dNN _).trans (Nat.add_le_add ha (Nat.mul_le_mul_left _ hb)))
  apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero he Function.injective_id.injOn
  intro z hz
  change ((Polynomial.evalRingHom z).comp encode) (dNH P Q)=0
  rw[dN2]
  exact(mem_filter.mp hz).2
 refine⟨t \ D,Subset.trans sdiff_subset hs,le_trans ?_ (le_card_sdiff _ _),?_⟩
 · exact(show 173268438984718289≤173316884856908147-(22737+p*22737)
    by decide+kernel).trans ((Nat.sub_le_sub_right ht _).trans (Nat.sub_le_sub_left hd _))
 intro z hz
 obtain⟨hm,hn⟩:=mem_sdiff.mp hz
 exact⟨hc z hm,dNy (hc z hm) (fun he=>hn (mem_filter.mpr ⟨hm,he⟩))⟩
end
end abk.a5m.Orbit
end
end
/- ChallisCount71 -/
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark abk.Protocol
open a6J.a6M (p σ dN5)
open scoped Classical
open cfN
variable{u:dNw}{f g:a5j}{s t:Finset K}
variable{P Q R:dNu}{z w:K}{J:Finset I}
namespace dNr
local instance (priority:=high):DecidableEq I:=Classical.typeDecidableEq _
theorem restore(h:aAx u f t P Q R)(hf:Family u f s)
  (hJ:∀i,defect u P Q R i≠0→i∈J)
  (hj:J.card+dOk P Q≤33699):dNK f s P Q R:=by
 intro z hz
 by_contra hn
 let L:=value z P*f z+value z Q*dN5 f z-value z R
 have hd:L.natDegree≤131071+dOk P Q:=by
  have h₁:=(dOj z P).trans (le_max_left (degreeOf 0 P) (degreeOf 0 Q))
  have h₂:=(dOj z Q).trans (le_max_right (degreeOf 0 P) (degreeOf 0 Q))
  have hu:=a6J.dN3 hf z hz
  have hv:(dN5 f z).natDegree≤131071:=Polynomial.natDegree_map_le.trans hu
  refine(Polynomial.natDegree_sub_le ..).trans (max_le ?_ ((dOj z R).trans h.height))
  rw[add_comm 131071]
  exact(Polynomial.natDegree_add_le ..).trans (max_le
   (Polynomial.natDegree_mul_le.trans (Nat.add_le_add h₁ hu))
   (Polynomial.natDegree_mul_le.trans (Nat.add_le_add h₂ hv)))
 have hr:(zeros u f z \ J).card≤L.natDegree:=by
  apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
   (show L≠0 from sub_ne_zero.mpr hn) P1.node.injective.injOn
  intro i hi
  obtain⟨hi,hout⟩:=mem_sdiff.mp hi
  have ht:defect u P Q R i=0:=by
   by_contra h'
   exact hout (hJ i h')
  have ha:=sub_eq_zero.mp (show Polynomial.eval (P1.node i) (f z) -
   (u 0 i+z*u 1 i)=0 from (mem_filter.mp hi).2)
  have he:=dNZ h ht z z
  rw[dNY] at he
  unfold L dN5
  rw[Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,
   a6J.a6M.conjugate,ha,←he,sub_self]
 have hm:176547≤(zeros u f z).card:=hf.mass z hz
 have hs:=card_le_card_sdiff_add_card (s:=zeros u f z) (t:=J)
 omega
theorem dOb(h:aAx u f t P Q R)(hf:Family u f s)
  (hsize:173495193024837437≤ s.card)
  (hJ:∀i,defect u P Q R i≠0→i∈J)(hj:J.card+dOk P Q≤33699):
  ∃S⊆s,s.card≤S.card+J.card*(1+p*1)∧aAx u f S P Q R:=by
 have hd:=restore h hf hJ hj
 let E (i:I):=s.filter fun z=>cfN.point z (defect u P Q R i)=0∧defect u P Q R i≠0
 have hc:(J.biUnion E).card≤J.card*(1+p*1):=
  card_biUnion_le_card_mul J E _ (fun i _=>dN4 h i s)
 have hs:s.card≤(s \ J.biUnion E).card+J.card*(1+p*1):=
  (card_le_card_sdiff_add_card (s:=s) (t:=J.biUnion E)).trans (Nat.add_le_add_left hc _)
 refine⟨s \ J.biUnion E,sdiff_subset,hs,hf.sub sdiff_subset,?_,h.red,?_,
  fun z hz=>hd z (mem_sdiff.mp hz).1⟩
 · rw[show 1+p*1=2130706434 by decide+kernel] at hs
   omega
 intro z hz i hi
 by_contra hbad
 have he:z∈E i:=mem_filter.mpr ⟨(mem_sdiff.mp hz).1,dNT hi
  (hd z (mem_sdiff.mp hz).1),hbad⟩
 exact(mem_sdiff.mp hz).2 (mem_biUnion.mpr ⟨i,hJ i hbad,he⟩)
variable{T:Descent u f s t P Q R w}{C₀:Conductor T}
theorem dN6(G:Kernel C₀)(z:K):
  value z Q=value 0 Q+Polynomial.C z*(value 1 Q-value 0 Q):=by
 apply mul_right_cancel₀ G.dN7
 rw[add_mul,mul_assoc (Polynomial.C z),sub_mul,G.ddP z,G.ddP 0,G.ddP 1,
  G.dOc z]
 ring
theorem dN1(G:Kernel C₀)(z:K):
  value z P=value 0 P+Polynomial.C (σ z)*(value 1 P-value 0 P):=by
 have hC:aNz (Polynomial.C z)=Polynomial.C (σ z):=Polynomial.map_C ..
 apply mul_right_cancel₀ (show aNz (value w Q)≠0 from
  Polynomial.map_ne_zero (T.good w T.center).right.1)
 rw[add_mul,mul_assoc (Polynomial.C (σ z)),sub_mul,aeW T.h z w,aeW T.h 0 w,
  aeW T.h 1 w,dN6 G z,map_add aNz,map_mul aNz,map_sub aNz,hC]
 ring
def aqF(A B:Polynomial K):Polynomial dNt:=
 A.map MvPolynomial.C+Polynomial.C (MvPolynomial.X 0)*B.map MvPolynomial.C
theorem dNU(A B:Polynomial K)(j:Fin 2)(l:ℕ):
  degreeOf j ((aqF A B).coeff l)≤ if j=0 then 1 else 0:=by
 rw[aqF,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_map,
  Polynomial.coeff_map]
 exact(degreeOf_add_le ..).trans (max_le (by simp)
  ((degreeOf_mul_C_le ..).trans_eq (degreeOf_X ..)))
theorem dND(A:Polynomial K)(z:K):
  (A.map (MvPolynomial.C:K →+* dNt)).map (cfN.point z)=A:=by
 rw[Polynomial.map_map,show(cfN.point z).comp MvPolynomial.C=RingHom.id K by
  ext c
  simp[cfN.point],Polynomial.map_id]
theorem dN8(A B:Polynomial K)(z:K):
  (aqF A B).map (cfN.point z)=A+Polynomial.C z*B:=by
 rw[aqF,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
  dND,dND]
 simp[cfN.point]
theorem dNC(h:aAx u f s P Q R)
  {D Y₁:Polynomial K}(hD:D≠0)(hq:value z Q=D*Y₁)
  (h₀:Polynomial.resultant (value z P) D (degreeOf 0 P) D.natDegree≠0)
  (h₁:Polynomial.resultant (value z P) Y₁ (degreeOf 0 P)
   (degreeOf 0 P-D.natDegree)≠0):Clear P Q z:=by
 have hh:=dN0 h z
 have hpos:=positive h
 have hy:Y₁≠0:=by
  intro hz
  apply h₁
  rw[hz,Polynomial.resultant_zero_right,zero_pow (by omega:degreeOf 0 P≠0),zero_mul]
 have hn:value z Q≠0:=hq.trans_ne (mul_ne_zero hD hy)
 have hp:value z P≠0:=by
  intro hz
  apply(dNF (neg_ne_zero.mpr hn) 6).1
  rw[←hh,hz,dNE,zero_mul]
 have he:=(dNF hp 6).2
 rw[hh,(dNF (neg_ne_zero.mpr hn) 6).2,Polynomial.natDegree_neg] at he
 have hm:(value z Q).natDegree=D.natDegree+Y₁.natDegree:=by
  rw[hq,Polynomial.natDegree_mul hD hy]
 have htop:(value z P).natDegree=degreeOf 0 P:=by
  apply le_antisymm (dOj z P)
  by_contra! hlt
  exact h₁ (Polynomial.resultant_eq_zero_of_lt_lt _ _ _ _ hlt (by omega))
 have hy':Y₁.natDegree=degreeOf 0 P-D.natDegree:=by omega
 have hq':(value z Q).natDegree=degreeOf 0 Q:=by
  rw[←aCc h]
  omega
 refine⟨⟨⟨hp,htop⟩,⟨hn,hq'⟩,hh⟩,?_⟩
 rw[hq]
 apply IsCoprime.mul_right
 · by_contra hbad
   apply h₀
   rw[←htop]
   exact Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl hp,hbad⟩
 by_contra hbad
 apply h₁
 rw[←hy',←htop]
 exact Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl hp,hbad⟩
theorem aLh(H:dNt)(φ:K→K)(hi:Function.Injective φ)
  (hn:cfN.point (φ w) H≠0)(S:Finset K):
  (S.filter fun z=>cfN.point (φ z) H=0).card≤degreeOf 0 H+p*degreeOf 1 H:=by
 have he:encode H≠0:=by
  intro hz
  apply hn
  rw[←cfN.dN2,RingHom.comp_apply,hz,map_zero]
 refine le_trans ?_ (dNN H)
 apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero he hi.injOn
 intro z hz
 change ((Polynomial.evalRingHom (φ z)).comp encode) H=0
 rw[cfN.dN2]
 exact(mem_filter.mp hz).2
theorem dNB(G:Kernel C₀)(S:Finset K):
  ∃U⊆S,S.card≤U.card +
   ((degreeOf 0 P-G.B.natDegree)*(1+p*1)+2*G.B.natDegree) ∧
   ∀z∈U,Clear P Q z:=by
 let D:=aNz G.B
 have hD:D≠0:=Polynomial.map_ne_zero G.dNz
 have hb:D.natDegree=G.B.natDegree:=aNB _
 let e:=degreeOf 0 P
 let m:=e-D.natDegree
 let A:=value 0 P
 let B:=value 1 P-A
 obtain⟨U,hU⟩:=G.fixed 0
 obtain⟨V,hV⟩:=G.fixed 1
 let Y₁:=fun z:K=>U+Polynomial.C z*(V-U)
 have hq (z:K):value z Q=D*Y₁ z:=by
  rw[dN6 G z,hU,hV]
  unfold D Y₁
  ring
 let H₀:=(aqF A B).resultant (D.map MvPolynomial.C) e D.natDegree
 let H₁:=(aAM P).resultant (aqF U (V-U)) e m
 have he₀ (z:K):
   cfN.point (σ z) H₀=Polynomial.resultant (value z P) D e D.natDegree:=by
  unfold H₀
  rw[←Polynomial.resultant_map_map,dND,dN8]
  exact congrArg (fun X₁=>Polynomial.resultant X₁ D e D.natDegree) (dN1 G z).symm
 have he₁ (z:K):cfN.point z H₁=Polynomial.resultant (value z P) (Y₁ z) e m:=by
  unfold H₁
  rw[←Polynomial.resultant_map_map,dN8,dOi]
 have hw:=T.good w T.center
 have htop:(value w P).natDegree=e:=hw.left.2
 have hy:Y₁ w≠0:=right_ne_zero_of_mul ((hq w).symm.trans_ne hw.right.1)
 have hy':(Y₁ w).natDegree=m:=by
  have hh:=hw.right.2
  rw[hq,Polynomial.natDegree_mul hD hy,←aCc T.h] at hh
  unfold m e
  omega
 have hr:IsCoprime (value w P) (D*Y₁ w):=by rw[←hq];exact hw.rel
 have hn₀:cfN.point (σ w) H₀≠0:=by
  rw[he₀,←htop]
  exact fun hn=>(Polynomial.resultant_eq_zero_iff.mp hn).2 hr.of_mul_right_left
 have hn₁:cfN.point (id w) H₁≠0:=by
  rw[id_eq,he₁,←htop,←hy']
  exact fun hn=>(Polynomial.resultant_eq_zero_iff.mp hn).2 hr.of_mul_right_right
 obtain⟨ha,hb',_⟩:=affine T.h
 have h₀ (j:Fin 2):degreeOf j H₀≤D.natDegree*(if j=0 then 1 else 0):=by
  refine(dNA j (aqF A B) (D.map MvPolynomial.C) e D.natDegree
   (if j=0 then 1 else 0) 0 (dNU A B j)
   (fun l=>by rw[Polynomial.coeff_map];simp)).trans ?_
  rw[mul_zero,zero_add]
 have h₁:degreeOf 0 H₁≤e:=by
  refine(dNA 0 (aAM P) (aqF U (V-U)) e m 0 1
   (fun l=>(degreeOf_coeff_finSuccEquiv P 0 l).trans ha.le)
   (dNU U (V-U) 0)).trans ?_
  simp
 have h₂:degreeOf 1 H₁≤ m:=by
  refine(dNA 1 (aAM P) (aqF U (V-U)) e m 1 0
   (fun l=>(degreeOf_coeff_finSuccEquiv P 1 l).trans hb')
   (dNU U (V-U) 1)).trans ?_
  simp
 let bad₀:=S.filter fun z=>cfN.point (σ z) H₀=0
 let bad₁:=S.filter fun z=>cfN.point z H₁=0
 have hd₀:bad₀.card≤D.natDegree:=by
  refine(aLh H₀ σ σ.injective hn₀ S).trans ?_
  have h₃:degreeOf 0 H₀≤D.natDegree:=by simpa using h₀ 0
  have h₄:degreeOf 1 H₀=0:=by simpa using h₀ 1
  rw[h₄,mul_zero,add_zero]
  exact h₃
 have hd₁:bad₁.card≤e+p*m:=
  (aLh H₁ id Function.injective_id hn₁ S).trans
   (Nat.add_le_add h₁ (Nat.mul_le_mul_left _ h₂))
 refine⟨S \ (bad₀ ∪ bad₁),sdiff_subset,?_,?_⟩
 · have hsize:=card_le_card_sdiff_add_card (s:=S) (t:=bad₀ ∪ bad₁)
   have hbound:=(card_union_le bad₀ bad₁).trans (Nat.add_le_add hd₀ hd₁)
   have hdeg:D.natDegree≤e:=by
    have hval:=hw.right.2
    rw[hq,Polynomial.natDegree_mul hD hy,←aCc T.h] at hval
    unfold e
    omega
   have hz:e=m+G.B.natDegree:=by unfold m;omega
   have htotal:D.natDegree+(e+p*m) =
     (e-G.B.natDegree)*(1+p*1)+2*G.B.natDegree:=by
    rw[hb,hz,Nat.add_sub_cancel]
    ring
   exact hsize.trans (Nat.add_le_add_left (hbound.trans_eq htotal) _)
 intro z hz
 have hn:=(mem_sdiff.mp hz).2
 have hs:=(mem_sdiff.mp hz).1
 refine dNC T.h hD (hq z) ?_ ?_
 · have hz':cfN.point (σ z) H₀≠0:=
    fun he=>hn (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hs,he⟩)))
   rw[he₀] at hz'
   exact hz'
 · have hz':cfN.point z H₁≠0:=
    fun he=>hn (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hs,he⟩)))
   rw[he₁] at hz'
   exact hz'
end dNr
end abk.a5m.Orbit
end
end
end
end
section
set_option Elab.async false
set_option linter.all false
set_option linter.unusedSectionVars false
/- Adapted from the slope argument in Estuary001, 026, 027 and 029 at 39db4b51. -/
/- ChallisGrid7101 -/
section
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
section
noncomputable section
namespace abk.a5m.Orbit.j4j.j4f
open Finset abk.Trim
end abk.a5m.Orbit.j4j.j4f
end
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.Orbit.j4j.j4f
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark abk.Protocol
open scoped Polynomial Classical
local instance (priority:=high):DecidableEq I:=Classical.typeDecidableEq _
variable{r:I→K}{g:a5j}{t u:Finset K}{d:ℕ}{S:Finset I}
def j4i(r:I→K)(g:a5j)(t:Finset K)(S:Finset I):Prop:=
 ∀z∈t,178276≤(S ∩ marks r (g z)).card
section
open j4j
attribute [local irreducible] Trim.width Trim.count Trim.abd
end
section
open h4A (anN azj j4D j4l j4I j4J)
open abk.aj0 (errors j4M span_le)
variable{J:Type}{x:K→J→Generic}{B:h4A.Forms J}{G:ℕ→h4A.Forms J}
def level(d:ℕ):=(178276-d)*(178276-d)
def agx(e m n:ℕ):=178276*(e*m+j4M e*n)
def hEN(d e m n:ℕ):=agx e m n+level d*(m+n)
theorem j4p(h:anN x g u B G d){z:K}(hz:z∈azj x B u)
  (hd:(g z).natDegree≤d):
  errors S (j4D d r B G) (x z)=S \ marks r (g z):=by
 obtain⟨hu,hb⟩:=mem_filter.mp hz
 ext i
 simp only[errors,mem_sdiff,marks,mem_filter,mem_univ,true_and,
  h4A.value h hu hd,mul_ne_zero_iff,pow_ne_zero _ hb,ne_eq,(map_eq_zero_iff _ j4l.injective),
  sub_eq_zero,not_false_eq_true]
theorem separate(hg:Packet r g t d){y z:K}(hz:z∈t)(hy:y∈t)
  (hne:g z≠g y){H:Finset I}(hs:H⊆S ∩ marks r (g y))(hc:H.card=178276):
  178276-d≤(H ∩ (S \ marks r (g z))).card:=by
 have hp:(H ∩ marks r (g z)).card≤(g z-g y).natDegree:=by
  apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero (sub_ne_zero.mpr hne)
   P1.node.injective.injOn
  intro i hi
  rw[Polynomial.eval_sub,(mem_filter.mp (mem_inter.mp hi).2).2,
   (mem_filter.mp (mem_inter.mp (hs (mem_inter.mp hi).1)).2).2,sub_self]
 have hh:=hp.trans ((Polynomial.natDegree_sub_le ..).trans (max_le (hg.degree _ hz) (hg.degree _ hy)))
 have he:H ∩ (S \ marks r (g z))=H \ marks r (g z):=by
  ext i
  simp only[mem_inter,mem_sdiff]
  exact⟨fun h=>⟨h.1,h.2.2⟩,fun h=>⟨h.1,(mem_inter.mp (hs h.1)).1,h.2⟩⟩
 rw[he]
 have:=card_sdiff_add_card_inter H (marks r (g z))
 omega
theorem active(hg:Packet r g t d)(hp:j4i r g t S)(hd:d≤136304)(hs:u⊆t)
  (h:anN x g u B G d)(hn:(azj x B u).Nonempty):
  ∃e,e+178276≤S.card∧ ∃z∈azj x B u, ∃q:h4A.Forms J,eval (x z) q≠0 ∧
   (∀(w:J→ℕ) m n,abo w n B→(∀l≤d,abo w (m+l*n) (G l)) →
    abo w (agx e m n) q) ∧
   ∀y∈azj x B u,g y≠g z→ q∈afE (x y) (level d):=by
 obtain⟨z,hz,hm⟩:=exists_max_image (azj x B u) (fun y=>(S \ marks r (g y)).card) hn
 have ht:∀y∈azj x B u,y∈t:=fun _ hy=>hs (mem_filter.mp hy).1
 have hh:∀y∈azj x B u,errors S (j4D d r B G) (x y)=S \ marks r (g y):=
  fun y hy=>j4p h hy (hg.degree y (ht y hy))
 have hmass:=hp _ (ht _ hz)
 obtain⟨H,hH,hc⟩:=exists_subset_card_eq hmass
 have he:(S \ marks r (g z)).card+178276≤S.card:=by
  have:=card_sdiff_add_card_inter S (marks r (g z))
  omega
 have hcount:(S \ marks r (g z)).card+d+(178276-d)≤S.card:=by omega
 have hsep:Disjoint H (errors S (j4D d r B G) (x z)):=by
  rw[hh _ hz]
  exact disjoint_left.mpr fun _ hi hj=>(mem_sdiff.mp hj).2 (mem_inter.mp (hH hi)).2
 obtain⟨q,hq,hq',hq''⟩:=aj0.cycle (c:=j4l ∘ r) (G:=G) (B:=B)
  j4I (fun i _=>j4J i)
  (congrArg Finset.card (hh z hz):(errors S (j4D d r B G) (x z)).card =
   (S \ marks r (g z)).card)
  (mem_filter.mp hz).2 (by decide:0<178276) (Nat.sub_le 178276 d) hcount hc
  (hH.trans inter_subset_left) hsep
 refine⟨_,he,z,hz,q,hq,hq',?_⟩
 intro y hy hne
 unfold j4D at hh
 refine hq'' (x y) (mem_filter.mp hy).2 ?_ ?_
 · rw[hh y hy]
   exact hm y hy
 rw[hh y hy]
 exact separate hg (ht y hy) (ht z hz) hne hH hc
theorem igi(hg:Packet r g t d)(hpres:j4i r g t S)(hd:d≤136304)(hs:u⊆t)
  (h:anN x g u B G d)(hn:(azj x B u).Nonempty)
  (hv:∀z, ∃y∈azj x B u,g y≠g z)
  (j:J)(hx:∀z,x z j=toGeneric (g z))
  (P:Ideal (h4A.Forms J))(hp:P.IsPrime)
  (hon:∀{q},q∈P→ ∀{z},z∈u→eval (x z) q=0):
  ∃e,e+178276≤S.card∧ ∃q:h4A.Forms J,q∉P∧(∀z∈u,q∈afE (x z) (level d)) ∧
   ∀(w:J→ℕ) m n,w j≤ m→abo w n B →
   (∀l≤d,abo w (m+l*n) (G l))→abo w (hEN d e m n) q:=by
 obtain⟨e,he,z,hz,q,hq,hw,hm⟩:=j4f.active hg hpres hd hs h hn
 let f:=(MvPolynomial.X j-C (x z j))*B
 refine⟨e,he,q*f^(level d), ?_, ?_, ?_⟩
 · intro ht'
   have hf:=hp.mem_of_pow_mem _ ((hp.mem_or_mem ht').resolve_left
    (fun hh=>hq (hon hh (mem_filter.mp hz).1)))
   obtain⟨y,hy,hy'⟩:=hv z
   have hyz:=hon hf (mem_filter.mp hy).1
   unfold f at hyz
   rw[map_mul,map_sub,eval_X,eval_C,hx,hx] at hyz
   exact hy' (j4w (sub_eq_zero.mp ((mul_eq_zero.mp hyz).resolve_right (mem_filter.mp hy).2)))
 · intro y hy
   by_cases hf:eval (x y) f=0
   · have hu:f∈afE (x y) 1:=by rw[afF,aeval_eq_eval,hf]
     exact Ideal.mul_mem_left _ _ (aoJ (x y) _ (Ideal.pow_mem_pow hu _))
   have ht':eval (x y) B≠0:=
    fun hb=>hf (by unfold f;rw[map_mul,hb,mul_zero])
   have hne:g y≠g z:=
    fun hh=>hf (by unfold f;rw[map_mul,map_sub,eval_X,eval_C,hx,hx,hh,sub_self,zero_mul])
   exact Ideal.mul_mem_right _ _ (hm y (mem_filter.mpr ⟨hy,ht'⟩) hne)
 intro w m n hj hb hG
 have hl:abo w m (MvPolynomial.X j-C (x z j)):=
  ((abo.var (w:=w) _).mono hj).sub ((abo.const _).mono (Nat.zero_le _))
 exact(hw w m n hb hG).mul ((hl.mul hb).pow _)
end
section
open j4j
variable{V:j4g g t}{i:j4j.J}{p:Series}
end
end abk.a5m.Orbit.j4j.j4f
end
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark abk.Protocol
open a6J.a6M (p σ dN5)
open scoped Classical
open cfN
variable{u:dNw}{f g:a5j}{s t:Finset K}
variable{w:K}{J:Finset I}
namespace j4j.j4f
local instance (priority:=high):DecidableEq I:=Classical.typeDecidableEq _
end j4j.j4f
end abk.a5m.Orbit
end
end
/- HemlockGrid71 -/
section
noncomputable section
namespace abk.a5m.Orbit.j4j.j4h
open Finset abk.Trim
theorem j4z:width 77 242 (count 77 185)=18068114:=by
 have hh:=j4m (W:=77) (B:=242) (m:=185)
 rw[show aid 77 (aDc 77 242 185)=36136228 by decide+kernel] at hh
 omega
theorem j4R:width 77 242 (abd (185*178276) 0)=10521633678920:=by
 have hh:=j4o (E:=185*178276) (d:=0) (by decide:77≤242) (by decide)
 rw[show aid 77 (amv 242 (185*178276) 0)=21043267357840 by decide+kernel] at hh
 omega
theorem j4A:width 77 242 (abd (185*178276) 1)=10521589139100:=by
 have hh:=j4o (E:=185*178276) (d:=1) (by decide:77≤242) (by decide)
 rw[show aid 77 (amv 242 (185*178276) 1)=21043178278200 by decide+kernel] at hh
 omega
theorem aTq(d:ℕ):
  10521633678920≤width 77 242 (abd (185*178276) d)+d*44539820:=by
 have hstep (i b c:ℕ) (hi:i+b+c≤185*178276):
   abd (185*178276) 0 i b c+d*abd (185*178276) 1 i b c ≤
    abd (185*178276) d i b c+d*abd (185*178276) 0 i b c:=by
  unfold abd
  rw[zero_mul,Nat.sub_zero,one_mul,Nat.mul_sub]
  have:=Nat.mul_le_mul_left d (by omega:i+b+c≤185*178276+(b+2*c))
  omega
 have hh:width 77 242 (abd (185*178276) 0)+d*width 77 242 (abd (185*178276) 1) ≤
   width 77 242 (abd (185*178276) d)+d*width 77 242 (abd (185*178276) 0):=by
  simp only[width,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro c hc
  apply sum_le_sum
  intro b hb
  apply sum_le_sum
  intro i hi
  have:=mem_range.mp hc
  have:=mem_range.mp hb
  have:=mem_range.mp hi
  exact hstep i b c (by omega)
 rw[j4R,j4A] at hh
 omega
theorem j4L{n d:ℕ}(hd:d≤135438)(hs:n+d≤382938):
  n*width 77 242 (count 77 185)<width 77 242 (abd (185*178276) d):=by
 rw[j4z]
 have:=aTq d
 omega
end abk.a5m.Orbit.j4j.j4h
end
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.Orbit.j4j.j4h
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark abk.Protocol
open scoped Polynomial Classical
local instance (priority:=high):DecidableEq I:=Classical.typeDecidableEq _
variable{r:I→K}{g:a5j}{t u:Finset K}{d:ℕ}{S:Finset I}
open j4f (j4i)
section
open j4j
attribute [local irreducible] Trim.width Trim.count Trim.abd
theorem j4K(h:Packet r g t d)(hm:j4i r g t S)
  (hd:127607≤d)(hu:d≤135438)(hs:S.card+d≤382938):
  ∃(V:j4g g t), ∃i p,Regular V i p:=by
 let x: ↥S→K:=fun i=>P1.node i.val
 let y: ↥S→K:=fun i=>r i.val
 have hx:Function.Injective x:=fun i j h=>Subtype.ext (P1.node.injective h)
 obtain⟨p,hp,hc,hv⟩:=Trim.equation (m:=185) (n:=178276) (d:=d) (W:=77) (B:=242)
  x y hx (by omega) (by decide) (by decide)
  (by rw[Fintype.card_coe];exact j4L hu hs)
 have hh:=j4r hc
 have ht (z:K) (hz:z∈t):eval (jet g z) p=0:=by
  let H:Finset ↥S:=univ.filter fun i=>i.val∈marks r (g z)
  apply hv _ (h.degree z hz) H
  · have ha:S ∩ marks r (g z)⊆H.image Subtype.val:=by
     intro i hi
     obtain⟨hi,hj⟩:=mem_inter.mp hi
     exact mem_image.mpr ⟨⟨i,hi⟩,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩
    exact(hm z hz).trans ((card_le_card ha).trans card_image_le)
  intro i hi
  exact(mem_filter.mp (mem_filter.mp hi).2).2
 obtain⟨V⟩:=sample h hp hh ht
 have he:gen p∈V.aPx:=by
  apply V.identity (hh.auA toGeneric) (by decide)
  intro z hz
  rw[j4P,ht z (V.sub hz),map_zero]
 exact⟨V,reduce V ((map_ne_zero_iff _ (MvPolynomial.map_injective _ j4w)).mpr hp)
  he hh _ le_rfl⟩
end
section
open h4A (anN azj j4D j4l j4I j4J)
open abk.aj0 (errors j4M span_le)
theorem j4C{e:ℕ}(he:e+178276≤S.card)
  (hd:127607≤d)(hu:d≤135438)(hs:S.card+d≤382938):
  j4f.hEN d e 18634 37268<j4j.budget*j4f.level d:=by
 have hr:3*(e+1)≤5*(178276-d):=by omega
 have ht:9*(e*e)+18*e+9≤25*j4f.level d:=by
  calc
   _=3*(e+1)*(3*(e+1)):=by ring
   _≤5*(178276-d)*(5*(178276-d)):=Nat.mul_le_mul hr hr
   _=25*j4f.level d:=by unfold j4f.level;ring
 have hh:=span_le e
 have hp:0<j4f.level d:=by
  unfold j4f.level
  exact Nat.mul_pos (by omega) (by omega)
 unfold j4f.hEN j4f.agx j4j.budget
 omega
end
section
open j4j
variable{V:j4g g t}{i:j4j.J}{p:Series}
theorem j4q(h:Regular V i p)(hg:Packet r g t d)(hp:j4i r g t S)
  (hd:127607≤d)(hu:d≤135438)(hs:S.card+d≤382938):False:=by
 let G:=fun j=>reader h j j
 have hv:h4A.anN (j4k g) g V.aaR (gate i p) G d:=
  fun _ hz _ hj=>j4E h le_rfl (hj.trans_lt (by omega)) hz
 have hx (z:K):j4k g z 0=toGeneric (g z):=by
  change toGeneric (jet g z 0)=_
  rw[f40]
 obtain⟨e,he,q,hn,hq,hw⟩:=j4f.igi hg hp (by omega) V.sub
  hv (j4u h) (j4Q h) 0 hx V.aPx V.prime (fun hy _ hz=>V.on hy hz)
 have hc:Bound (j4f.hEN d e 18634 37268) q:=by
  intro k
  exact hw (cost k) 18634 37268 (by unfold cost j4n;split<;>simp[wt]) (j4s h k)
   (fun _ _=>j4F h le_rfl k)
 obtain⟨Q,hQ,hgQ⟩:=j4x hc V.c
 have hm:=V.dense.j4t V.one_lt V.aaS Q
 rw[hgQ] at hm
 have hpos:0<j4f.level d:=by
  unfold j4f.level
  exact Nat.mul_pos (by omega) (by omega)
 apply hn
 have hr:Q∈V.P:=by
  refine V.dense.j4v V.j4B hpos hm ?_ ?_
  · intro x hu'
    obtain⟨z,hz,y,rfl,hh⟩:=V.labelled x hu'
    change pull wt V.c q∈(afE (j4G group y) (j4f.level d)).comap (j4y group)
    refine j4H (b:=group) (x:=y) (n:=j4f.level d) (j4N wt V.c y ?_)
    rw[hh]
    exact hq z hz
  · exact_mod_cast hQ.trans_lt (j4C he hd hu hs)
 change j4y group (pull wt V.c q)∈V.P
 simpa only[sub_sub_cancel] using V.P.sub_mem hr hm
theorem aSW(hg:Packet r g t d)(hp:j4i r g t S)
  (hd:127607≤d)(hu:d≤135438):382938<S.card+d:=by
 by_contra! hs
 obtain⟨V,i,p,h⟩:=j4K hg hp hd hu hs
 exact j4h.j4q h hg hp hd hu hs
end
end abk.a5m.Orbit.j4j.j4h
end
end
end
end
section
set_option Elab.async false
set_option linter.all false
set_option linter.unusedSectionVars false
section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option linter.constructorNameAsVariable false
/- Adapted from the Koala71 projection in Estuary001 of 39db4b51. -/
namespace ieH.Protocol
open Code CoreDefinitions LinearCode ToyProblem ieG ProximityPrize.Benchmark
open ieN.ieL ieN.ieF
open scoped NNReal
noncomputable section
abbrev A:ℕ:=178276
abbrev I:=P1.I
abbrev K:=P1.K
abbrev dNw:=P1.dNw
def ieZ:ℝ≥0:=ieI.radius
def radius:ℝ:=ieZ
abbrev ieS:ℕ:=274980728111395087
theorem threshold{s:ℕ}(h:(Fintype.card I:ℝ)*(1-radius)≤ s):A≤ s:=by
 rw[IRSProfile.card_index] at h
 exact ieI.threshold h
theorem ie0:(1-ieZ)^IRSProfile.repetitions≤claimedError 7120:=
 ieI.ie0
private theorem ieR(f w:I→ A16)(hd:(δᵣ(w,f):ℝ)≤radius):
  A≤ ieO f w:=by
 classical
 have hpos:0<Fintype.card I:=by rw[IRSProfile.card_index];decide
 have hposR:(0:ℝ)<Fintype.card I:=by exact_mod_cast hpos
 have hradius:radius=1-((Fintype.card I:ℝ)*(1-radius))/Fintype.card I:=by
  rw[mul_comm,mul_div_cancel_right₀ _ hposR.ne']
  ring
 have hagree:=(Code.relHammingDist_le_one_sub_div_iff hpos).mp
  (show(δᵣ(w,f):ℝ)≤1-((Fintype.card I:ℝ)*(1-radius))/Fintype.card I by
   rwa[←hradius])
 have hcard:Code.agree f w≤ ieO f w:=by
  unfold Code.agree ieO
  apply Finset.card_le_card
  intro i hi
  simp only[Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
  exact hi
 exact(threshold hagree).trans hcard
def ieV(U:ieN.C64.ieK):Finset K:=by
 classical
 exact Finset.univ.filter fun γ=>IsMCA (AffineLineGenerator K) IRSProfile.code γ U radius
theorem ieP{u:dNw}{γ:K}
  (hγ:IsMCA (AffineLineGenerator K) IRSProfile.baseCode γ u radius):
  Nonempty (P1.ieE A u γ):=by
 let:NeZero P1.k:=⟨by decide⟩
 obtain⟨S,hS,⟨P,hP,he⟩,hn⟩:=
  Principal.ieT P1.node u P1.k A radius (fun _ h=>threshold h) γ hγ
 exact⟨⟨S,P,hS,hP,he,hn⟩⟩
def ieJ(cap:ℕ):Prop:=
 ∀(u:dNw) (Γ:Finset K),(∀γ∈Γ,Nonempty (P1.ieE A u γ))→Γ.card≤cap
private theorem ieW{cap:ℕ}(agE:cap+1≤Fintype.card K)
  (bound:ieJ cap)(U:ieN.C64.ieK):(ieV U).card≤cap:=by
 classical
 apply ieN.C64.ie1 IRSProfile.baseCode (⊤ : ModuleCode I K K)
  radius cap agE (fun u _ Γ hΓ=>bound u Γ (fun γ hγ=>ieP (hΓ γ hγ)))
  U (by simp) (ieV U)
 intro γ hγ
 change γ∈Finset.univ.filter (fun z=>IsMCA (AffineLineGenerator K) IRSProfile.code z U radius) at hγ
 simp only[Finset.mem_filter,Finset.mem_univ,true_and] at hγ
 rw[ieN.C64.ieX] at hγ
 exact hγ
private theorem ieU{cap:ℕ}(agE:cap+1≤Fintype.card K)
  (bound:ieJ cap):
  mcaError (AffineLineGenerator K) IRSProfile.code radius ≤
   (cap:ENNReal)/(Fintype.card K:ENNReal):=by
 classical
 refine iSup_le fun U=> ?_
 rw[SampleableType.prEvent_uniformSample_eq_ofReal]
 change ENNReal.ofReal (((ieV U).card:ℝ)/Fintype.card K)≤_
 calc
  _≤ENNReal.ofReal ((cap:ℝ)/Fintype.card K):=by
   apply ENNReal.ofReal_le_ofReal
   exact div_le_div_of_nonneg_right (by exact_mod_cast ieW agE bound U) (by positivity)
  _=_:=by
   rw[ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_natCast,ENNReal.ofReal_natCast]
theorem ieQ{lCap mCap:ℕ}
  (budget:mCap+lCap≤ ieS)
  (hList:CJ0.ieM A lCap)(hMarks:ieJ mCap):
  ProtocolClaim 7120 191 597:=by
 have scalarRoom:mCap+1≤Fintype.card K:=by
  rw[ieN.C64.ieY]
  have h:mCap≤ ieS:=by omega
  exact(Nat.add_le_add_right h 1).trans (by decide+kernel)
 have listRoom:(lCap+1)^2≤Fintype.card K:=by
  rw[ieN.C64.ieY]
  have h:lCap≤ ieS:=by omega
  exact(pow_le_pow_left' (Nat.add_le_add_right h 1) 2).trans (by decide+kernel)
 have fieldBudget:(mCap+lCap)*2^128≤Fintype.card K:=by
  rw[ieN.C64.ieY]
  exact(Nat.mul_le_mul_right _ budget).trans (by decide+kernel)
 have hNat:=ENat.toNat_le_of_le_natCast (CJ0.ie3 hList listRoom radius ieR)
 have hL:((Code.Lambda (ie2:Set (I→ A16)) radius).toNat:ENNReal) /
   (Fintype.card K:ENNReal)≤(lCap:ENNReal)/Fintype.card K:=
  ENNReal.div_le_div_right (by exact_mod_cast hNat) _
 have hreal:((mCap+lCap:ℕ):ℝ)/Fintype.card K≤(1:ℝ)/2^128:=by
  apply(div_le_div_iff₀ (by positivity) (by positivity)).2
  norm_num only[one_mul]
  exact_mod_cast fieldBudget
 have hENN:((mCap+lCap:ℕ):ENNReal)/Fintype.card K≤(1:ENNReal)/2^128:=by
  have h:=ENNReal.ofReal_le_ofReal hreal
  rw[ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_natCast,
   ENNReal.ofReal_natCast,ENNReal.ofReal_div_of_pos (by positivity)] at h
  simpa using h
 refine⟨?_, ?_,ie0⟩
 · exact ieI.admissible
 · change ToyProblem.certifiedGammaError IRSProfile.code ieZ≤reductionTarget
   rw[←ENNReal.coe_le_coe,ToyProblem.coe_certifiedGammaError]
   calc
    _≤(mCap:ENNReal)/Fintype.card K+(lCap:ENNReal)/Fintype.card K:=
     add_le_add (ieU scalarRoom hMarks) hL
    _=((mCap+lCap:ℕ):ENNReal)/Fintype.card K:=by
     rw[←ENNReal.add_div,Nat.cast_add]
    _≤(1:ENNReal)/2^128:=hENN
    _=(reductionTarget:ENNReal):=by norm_num[reductionTarget,ProximityGap.prizeThreshold]
/-- The two remaining combinatorial estimates for the 71.11 profile. -/
theorem frontier
  (hl:CJ0.ieM 178276 9999999999999999)
  (hm:ieJ 250260728111395088):
  ProtocolClaim 7120 191 597:=
 ieQ (by decide+kernel) hl hm
end
end ieH.Protocol
end
end
section
set_option Elab.async false
set_option linter.all false
set_option linter.unusedSectionVars false
/- Adapted from the slope argument in Estuary001, 026, 027 and 029 at 39db4b51. -/
/- Slices71 -/
section
set_option autoImplicit false
section
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
namespace ieH.a5m
open Polynomial ProximityPrize.Benchmark ieG ieH.Protocol
noncomputable section
open scoped Classical
abbrev a5j:=K→ Polynomial K
def err(u:dNw)(f:a5j)(a:K)(i:I):K:=
 eval (P1.node i) (f a)-(u 0 i+a*u 1 i)
def zeros(u:dNw)(f:a5j)(a:K):Finset I:=
 Finset.univ.filter fun i=>err u f a i=0
structure Family(u:dNw) (f:a5j) (s:Finset K):Prop where
 deg:∀a∈s,(f a).degree<(P1.k:WithBot ℕ)
 mass:∀a∈s,A≤(zeros u f a).card
 bad:∀a∈s, ¬ (kW0 P1.node (u 0) P1.k (zeros u f a) ∧
           kW0 P1.node (u 1) P1.k (zeros u f a))
variable{u:dNw}{f:a5j}{s t:Finset K}
theorem npd(u:dNw)(s:Finset K)
  (h:∀a∈s,Nonempty (P1.ieE A u a)):
  ∃f,Family u f s:=by
 let f:a5j:=fun a=>if ha:a∈s then (h a ha).some.decoder else 0
 have hsub (a:K) (ha:a∈s):(h a ha).some.support⊆zeros u f a:=by
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,sub_eq_zero.mpr (by
   dsimp[f];rw[dite_eq_left ha];exact(h a ha).some.akt i hi)⟩
 refine⟨f, ?_,fun a ha=>(h a ha).some.lGs.trans (Finset.card_le_card (hsub a ha)), ?_⟩
 · intro a ha
   dsimp[f]
   rw[dite_eq_left ha]
   exact(h a ha).some.degree
 · rintro a ha ⟨⟨p,hp,ep⟩,⟨q,hq,eq⟩⟩
   exact(h a ha).some.lGC ⟨⟨p,hp,fun i hi=>ep i (hsub a ha hi)⟩,
    ⟨q,hq,fun i hi=>eq i (hsub a ha hi)⟩⟩
end
end ieH.a5m
end
section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark abk.Protocol
open a6J.a6M (p σ dN5)
open scoped Classical
variable{u:dNw}{f g h:a5j}{s t:Finset K}{a b n:ℕ}
open cfN
variable{P Q R:dNu}{z:K}{i:I}
variable{E:Type} [CommRing E]
open abk.Square
theorem uHN{m n:ℕ}(hs:173500000000000000≤ m)(hj:n≤83868):
  8+p*8+n*(1+p*1)≤ m-173316889118321015:=
 le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _)
   ((show 8+p*8+83868*(1+p*1)≤173500000000000000-173316889118321015 by decide+kernel).trans
    (Nat.sub_le_sub_right hs 173316889118321015))
end abk.a5m.Orbit
end
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark abk.Protocol
open a6J.a6M (p σ dN5)
open scoped Classical
variable{u:dNw}{f g h:a5j}{s t:Finset K}{a b n:ℕ}
open cfN
variable{P Q R:dNu}{z:K}{i:I}
variable{E:Type} [CommRing E]
open abk.Square
theorem npf(h₀:ieH.a5m.Family u f s)(hsize:173500000000000000≤ s.card):
  ∃t⊆s, ∃P Q R,173316889118321015≤t.card∧aAx u f t P Q R:=by
 have h:Family u f s:=
  ⟨h₀.deg,fun z hz=>(show 176547≤178276 by decide).trans (h₀.mass z hz),h₀.bad⟩
 obtain⟨e,he,hcard⟩:=Finset.exists_subset_card_eq
  (show lHM≤ s.card from le_trans Dp hsize)
 have hh:dNs u f e:=lHN (h.sub he) hcard
 obtain⟨G,P,Q,R,hg,hg',hr,he⟩:=cfN.dN9 hh h
 have hbase:=dOh (le_trans Dp hsize)
 obtain⟨v,hvsub,hv,h₁⟩:=dOa (b:=133021931750570104) (n:=8+p*8) h hg hg' hr he univ (fun i _↦mem_univ i)
  hbase le_rfl (fun i↦hr.cost u i s)
 obtain⟨z,hz⟩:=card_pos.mp (lt_of_lt_of_le Dp hv)
 let J:=univ \ zeros u f z
 have hj:J.card≤83868:=by
  unfold J
  rw[card_sdiff_of_subset (subset_univ _),card_univ,IRSProfile.card_index]
  have hv:178276≤(zeros u f z).card:=h₀.mass z (hvsub hz)
  exact(Nat.sub_le_sub_left hv 262144).trans (by decide+kernel)
 have hs (i:I) (hi:defect u P Q R i≠0):i∈J:=
  mem_sdiff.mpr ⟨mem_univ _,fun hm↦hi (h₁.aAN z hz i hm)⟩
 have hb:=uHN hsize hj
 obtain⟨t,ht,hm,hm'⟩:=dOa (b:=173316889118321015) (n:=1+p*1) h hg hg' hr he J hs hb Dp
  (fun i↦dN4 h₁ i s)
 exact⟨t,ht,P,Q,R,hm,hm'⟩
end abk.a5m.Orbit
end
end
section
set_option maxHeartbeats 1800000
/- HemlockLarge71 -/
section
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.Orbit.j4h
open Geometry Finset ProximityPrize.Benchmark abk.Protocol
open a6J.a6M (p)
open scoped Classical
open cfN abk.Polar Chord
local instance (priority:=high):DecidableEq I:=Classical.typeDecidableEq _
variable{g F:a5j}{t:Finset K}{a:ℕ}
variable{w:K}{B V:Polynomial K}{r:I→K}{S:Finset I}
theorem uHS{P:mFg K}{c:ℕ}{Y₀:Finset K}
  (h:kSb P c mFp t g)(hy:Y₀⊆mFp):kSb P c Y₀ t g:=by
 have hw:nodes Y₀∣nodes mFp:=prod_dvd_prod_of_subset _ _ _ hy
 exact⟨h.nonzero,h.free.of_isCoprime_of_dvd_right hw,h.first,h.second,h.clean,h.residue⟩
theorem bf2(h:Chord r g t B V F a w)
  (hp:∀z∈t,178276≤(S ∩ marks r (g z)).card)
  {Y₀ L:Finset K}(hy:S.image (P1.node:I→K)⊆Y₀)(hl:L⊆t):
  ∃U:Polynomial K,Instance Y₀ U g L 178276 (131071+B.natDegree-a):=by
 let U:=Lagrange.interpolate univ (P1.node:I→K) r
 refine⟨U,h.inj.mono hl,fun z hz=>h.degree z (hl hz),?_⟩
 intro z hz
 let T:=S ∩ marks r (g z)
 refine⟨T.image (P1.node:I→K),(image_mono _ (show T⊆S from inter_subset_left)).trans hy,?_,?_⟩
 · rw[card_image_of_injective _ P1.node.injective]
   exact hp z (hl hz)
 intro x hx
 obtain⟨j,hj,rfl⟩:=mem_image.mp hx
 exact(mem_filter.mp (mem_inter.mp hj).2).2.trans
  (Lagrange.eval_interpolate_at_node r P1.node.injective.injOn (mem_univ _)).symm
theorem uHO{e:ℕ}(h:Chord r g t B V F a w)
  (ht:173268438984718289≤t.card)
  (hp:∀z∈t,178276≤(S ∩ marks r (g z)).card)
  (hb:4368≤B.natDegree)(hb':B.natDegree+a≤15091)
  (hd:127607≤131071+B.natDegree-a)
  (he:e=0)
  (hs:S.card≤247500+a+e):False:=by
 have hi:S.image (P1.node:I→K)⊆mFp:=image_mono _ (subset_univ S)
 have hn:247500+a+e≤ mFp.card:=by rw[mGU];omega
 obtain⟨Y₀,hy,hy',hc⟩:=exists_subsuperset_card_eq hi (card_image_le.trans hs) hn
 obtain⟨L,hl,hcard⟩:=exists_subset_card_eq ht
 obtain⟨U,hU⟩:=bf2 h hp hy hl
 obtain⟨H,q,hq⟩:=gbX hb hb' hd he
 have hv:Fintype.card K=pxU.mFJ:=ieN.C64.ieY
 have hD:(mGM B V F w).D.natDegree=(primary B V F w).D.natDegree:=
  aNB _
 have hT:L.Nonempty:=card_pos.mp (by omega)
 have hq':pxV.Profile p (Fintype.card K) L.card Y₀.card
   (primary B V F w).D.natDegree 178276 (131071+B.natDegree-a)
   39 54 (39*178276+108*B.natDegree) H 600000000 q:=by
  rw[hv,hcard,hc]
  exact hq
 have hI:pxV.pxY K p:=pxV.impossible
 exact hI hU (uHS (h.mGn hl) hy')
  (uHS (h.mGO hl) hy') h.sep h.mGm h.mGN
  hD (by decide:0<54) hT hq'
end abk.a5m.Orbit.j4h
end
end
section
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark abk.Protocol
open a6J.a6M (p σ dN5)
open scoped Classical
open cfN
variable{u:dNw}{f g:a5j}{s t:Finset K}
variable{w:K}{J:Finset I}
/- HemlockFinal71 -/
section
namespace j4h
local instance (priority:=high):DecidableEq I:=Classical.typeDecidableEq _
theorem joint{r:I→K}{F:a5j}{B V:Polynomial K}{a:ℕ}
  (h:Chord r g t B V F a w)(ht:173268438984718289≤t.card)
  (hm:∀z∈t,178276≤(zeros u f z).card)
  (hx:∀z∈t,zeros u f z⊆marks r (g z))
  (ho:∀z∈t,zeros u f z⊆univ \ J):
  J.card+a≤14643∧B.natDegree+a≤15091:=by
 have hb:=h.mGL (by omega)
 have hd:127607≤131071+B.natDegree-a:=by have:=h.agx;omega
 have hp:j4j.j4f.j4i r g t (univ \ J):=by
  intro z hz
  exact(hm z hz).trans (card_le_card (subset_inter (ho z hz) (hx z hz)))
 refine⟨?_,hb⟩
 by_contra! hj
 have hlen:(univ \ J).card≤247500+a+0:=by
  rw[card_sdiff_of_subset (subset_univ _),card_univ,IRSProfile.card_index]
  omega
 by_cases hbig:4368≤B.natDegree
 · exact uHO (S:=univ \ J) h ht hp hbig hb hd rfl hlen
 have ht':=j4j.j4h.aSW h.toPacket hp hd (by omega)
 omega
end j4h
end
/- MereSlope71 -/
section
namespace j4h
local instance (priority:=high) uHP:DecidableEq I:=Classical.typeDecidableEq _
theorem uHR(hf:ieH.a5m.Family u f s)
  (hsize:250260728111395089≤ s.card):
  ∃S⊆s, ∃P Q R,aAx u f S P Q R ∧
   ∃U⊆S,250220000000000000≤U.card∧ ∀z∈U,Clear P Q z:=by
 obtain⟨s',hs',P,Q,R,hm,h₁⟩:=npf hf (by omega)
 obtain⟨t,ht,ht',hc⟩:=dNR h₁ hm
 obtain⟨w,hw⟩:=card_pos.mp (lt_of_lt_of_le Dp ht')
 let T:Tower u f s' t P Q R w:=
  ⟨h₁,ht,le_trans Dp ht',hc,hw,fun z hz=>
   (lJz h₁ (ht hz) (hc z hz) (fun c=>divide h₁ (ht hz) (hc z hz) c w)).some⟩
 obtain⟨T'⟩:=descend T
 obtain⟨C₁⟩:=conductor T'
 obtain⟨G,H⟩:=Kernel.minimum C₁
 obtain⟨D,hD⟩:=G.basis
 obtain⟨r,g,hp,he,hh⟩:=G.dNQ hD
 have hch:=G.bGl H hD hp he
 let J:=univ.filter fun i:I=>defect u P Q R i≠0
 have hJ (i:I) (h:defect u P Q R i≠0):i∈J:=mem_filter.mpr ⟨mem_univ _,h⟩
 have ho (z:K) (hz:z∈t):zeros u f z⊆univ \ J:=by
  intro i hi
  exact mem_sdiff.mpr ⟨mem_univ _,fun h=>(mem_filter.mp h).2 (h₁.aAN z (ht hz) i hi)⟩
 obtain⟨hj,hb⟩:=joint hch ht' (fun z hz=>hf.mass z (hs' (ht hz))) hh ho
 have amP:=G.lNm D
 have hj':J.card+dOk P Q≤33699:=by
  rw[lMI h₁]
  omega
 have h:Family u f s:=
  ⟨hf.deg,fun z hz=>(show 176547≤178276 by decide).trans (hf.mass z hz),hf.bad⟩
 obtain⟨S,hS,hcard,hmark⟩:=dNr.dOb h₁ h (by omega) hJ hj'
 obtain⟨U,hU,ad3,hgood⟩:=dNr.dNB G S
 refine⟨S,hS,P,Q,R,hmark,U,hU,?_,hgood⟩
 have h₀:J.card+(degreeOf 0 P-G.B.natDegree)≤14643:=by omega
 rw[show 1+p*1=2130706434 by decide+kernel] at hcard ad3
 omega
end j4h
theorem uHQ(h:ieH.a5m.Family u f s)
  (hsize:250260728111395089≤ s.card):
  ∃r g t B V F a w,Chord r g t B V F a w∧250220000000000000≤t.card ∧
   ∀z∈t,178276≤(marks r (g z)).card:=by
 obtain⟨s',hs',P,Q,R,h₁,t,ht,ht',hc⟩:=j4h.uHR h hsize
 obtain⟨w,hw⟩:=card_pos.mp (lt_of_lt_of_le Dp ht')
 let T:Tower u f s' t P Q R w:=
  ⟨h₁,ht,le_trans Dp ht',hc,hw,fun z hz=>
   (lJz h₁ (ht hz) (hc z hz) (fun c=>divide h₁ (ht hz) (hc z hz) c w)).some⟩
 obtain⟨T'⟩:=descend T
 obtain⟨C₁⟩:=conductor T'
 obtain⟨G,H⟩:=Kernel.minimum C₁
 obtain⟨D,hD⟩:=G.basis
 obtain⟨r,g,hp,he,hh⟩:=G.dNQ hD
 refine⟨_,_,_,_,_,_,_,_,G.bGl H hD hp he,ht',fun z hz=> ?_⟩
 exact(h.mass z (hs' (ht hz))).trans (card_le_card (hh z hz))
end
end abk.a5m.Orbit
end
end
end
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
section Upper7101
/- Full grid version of the quota estimate from Estuary007. -/
namespace abk.Polar.vue
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 22000
open Finset
def scan(u q:ℕ):Bool:=
 (List.range 45).all fun k=>(List.range (45-k)).all fun j=>
  decide (k*(k*262144+2*u*k+2*k*(30*178276-j*(131071-u))
   - k*k*(131071-u)-262144*pxW.ajE k (30-j))≤q)
theorem d3B{u q:ℕ}(h:scan u q=true):
  pxV.m5r 44 30 262144 u 178276 (131071-u) q:=by
 intro k j _ hkj
 have h₁:=List.all_eq_true.mp h k (List.mem_range.mpr (by omega))
 exact of_decide_eq_true (List.all_eq_true.mp h₁ j (List.mem_range.mpr (by omega)))
theorem below{u q b a:ℕ}(hu:b+a≤u)
  (hc:pxV.m5r 44 30 262144 u 178276 (131071-u) q):
  pxV.m5r 44 30 262144 b 178276 (131071+b-a-2*b) q:=by
 have hb:b≤u:=by omega
 have hd:131071-u≤131071+b-a-2*b:=by omega
 intro k j hk hkj
 refine le_trans ?_ (hc k j hk hkj)
 apply Nat.mul_le_mul_left
 have h₁:=Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2 hb)
 have h₂:=Nat.mul_le_mul_left (2*k)
  (Nat.sub_le_sub_left (Nat.mul_le_mul_left j hd) (30*178276))
 have h₃:=Nat.mul_le_mul_left (k*k) hd
 omega
theorem mHd(n H:ℕ):abe 44 H n 30 0=465*n*(H+1):=by
 rw[mHe,mul_zero,add_zero,show(∑i:Fin 30,(30-i.val))=465 by decide+kernel]
theorem mHf(b H p:ℕ)(h:44*p≤H):
  mFI 44 H b 44 p=990*b*(H+1)+15180*b*p:=
 mFE (t:=14190) h Kq Kq Kq
theorem mG7(E d H:ℕ):
  45*E*(H+1)≤abd 44 E d H+990*d*(H+1):=
 mG6 (M:=44) Kq E d H
theorem mGE(b a H:ℕ)
  (hh:44*2130706433≤H)
  (hc:465*262144*(H+1)+(990*b*(H+1)+15180*b*1+
    (990*b*(H+1)+15180*b*2130706433))+990*(131071+b-a)*(H+1) <
    45*(30*178276+2*44*b)*(H+1)):
  mFC 44 (30*178276+2*44*b) (131071+b-a) H 262144 30 b 44 1 b 2130706433:=by
 rw[mFC,mHd,mHf b H 1 (by omega),mHf b H _ hh]
 exact Nat.add_lt_add_iff_right.mp (hc.trans_le (mG7 ..))
theorem vuf:pxV.m5r 44 30 262144 11373 178276 (131071-11373) 1666565868:=
 d3B Kq
theorem vug:pxV.m5r 44 30 262144 11449 178276 (131071-11449) 1671283416:=
 d3B Kq
theorem pxX:pxV.m5r 44 30 262144 15091 178276 (131071-15091) 1898058296:=
 d3B Kq
theorem covers{b a:ℕ}(hl:11373≤b+a)(hu:b+a≤15091):
  ∃H q,pxV.Profile 2130706433 pxU.mFJ 250220000000000000 262144 b 178276
   (131071+b-a) 30 44 (30*178276+2*44*b) H 500000000 q:=by
 by_cases case11450:11450≤b+a
 · refine⟨1057601010533,1898058296,mGE _ _ _ (by decide) ?_,?_,?_,by decide,
    ?_,?_,by decide,?_,?_,below (by omega) pxX,by decide,?_,?_,?_,?_⟩ <;>
    (try simp only[pxU.mFJ])<;>omega
 by_cases case11374:11374≤b+a
 · refine⟨1337056936669,1671283416,mGE _ _ _ (by decide) ?_,?_,?_,by decide,
    ?_,?_,by decide,?_,?_,below (by omega) vug,by decide,?_,?_,?_,?_⟩ <;>
    (try simp only[pxU.mFJ])<;>omega
 refine⟨1343685419869,1666565868,mGE _ _ _ (by decide) ?_,?_,?_,by decide,
   ?_,?_,by decide,?_,?_,below (by omega) vuf,by decide,?_,?_,?_,?_⟩ <;>
   (try simp only[pxU.mFJ])<;>omega
end abk.Polar.vue
end Upper7101
section Reduction7101
/- Reduction of the 71.11 target to a scalar estimate and the remaining chord range. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.Orbit
open Finset ProximityPrize.Benchmark abk.Protocol
open a6J.a6M (p)
open scoped Classical
open cfN abk.Polar Chord
namespace j4h
local instance (priority:=high):DecidableEq I:=Classical.typeDecidableEq _
variable{g F:a5j}{t:Finset K}{a:ℕ}
variable{w:K}{B V:Polynomial K}{r:I→K}
theorem upper(h:Chord r g t B V F a w)
  (ht:250220000000000000≤t.card)
  (hm:∀z∈t,178276≤(marks r (g z)).card):
  B.natDegree+a≤11372:=by
 by_contra! hbig
 obtain⟨H,q,hq⟩:=vue.covers (by omega) (h.mGL (by omega))
 obtain⟨L,hl,hcard⟩:=exists_subset_card_eq ht
 have hp:∀z∈t,178276≤(univ ∩ marks r (g z)).card:=by simpa using hm
 obtain⟨U,hU⟩:=bf2 h hp (Y₀:=mFp) (by exact Subset.rfl) hl
 have hv:Fintype.card K=pxU.mFJ:=ieN.C64.ieY
 have hD:(mGM B V F w).D.natDegree=(primary B V F w).D.natDegree:=
  aNB _
 have hT:L.Nonempty:=card_pos.mp (by omega)
 have hc:pxV.Profile p (Fintype.card K) L.card mFp.card
   (primary B V F w).D.natDegree 178276 (131071+B.natDegree-a)
   30 44 (30*178276+2*44*B.natDegree) H 500000000 q:=by
  rw[hv,hcard,mGU]
  exact hq
 have hI:pxV.pxY K p:=pxV.impossible
 exact hI hU (h.mGn hl) (h.mGO hl) h.sep h.mGm h.mGN
  hD (by decide:0<44) hT hc
theorem positive(hl:CJ0.ieM 178276 9999999999999999)
  (h:Chord r g t B V F a w)(ht:250220000000000000≤t.card)
  (hm:∀z∈t,178276≤(marks r (g z)).card):
  a<B.natDegree:=by
 by_contra! he
 obtain⟨hf,hs⟩:=hl r
 have hi:t.image g⊆hf.toFinset:=by
  intro f hmem
  obtain⟨z,hz,rfl⟩:=mem_image.mp hmem
  refine hf.mem_toFinset.mpr ⟨?_,hm z hz⟩
  have hd:(g z).natDegree<131072:=by have:=h.degree z hz;omega
  exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hd)
 have hc:=card_le_card hi
 rw[card_image_of_injOn h.inj, ←Set.ncard_eq_toFinset_card _ hf] at hc
 omega
def vud:Prop:=
 ∀(r:I→K) (g:a5j) (t:Finset K) (B V:Polynomial K) (F:a5j)
  (a:ℕ)(w:K),Chord r g t B V F a w→250220000000000000≤t.card →
  (∀z∈t,178276≤(marks r (g z)).card) →
  a<B.natDegree→B.natDegree+a≤11372→False
theorem reduction(hl:CJ0.ieM 178276 9999999999999999)
  (hc:vud):ProtocolClaim 7120 191 597:=by
 apply ieH.Protocol.frontier hl
 intro u s hs
 by_contra! hcard
 obtain⟨f,hf⟩:=ieH.a5m.npd u s hs
 obtain⟨r,g,t,B,V,F,a,w,h,ht,hm⟩:=uHQ hf hcard
 exact hc r g t B V F a w h ht hm (positive hl h (by omega) hm) (upper h (by omega) hm)
end j4h
end abk.a5m.Orbit
end
end Reduction7101
end
section
set_option Elab.async false
set_option linter.all false
/- Adapted from eylonyogev’s 71.00 proof for the 178276 agreement threshold. -/
set_option linter.unusedSectionVars false
section
set_option autoImplicit false
section
set_option maxHeartbeats 900000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.Orbit.mVV
open Polynomial abk.Protocol
open scoped Classical
variable{r:I→K}{g F:a5j}{t:Finset K}{B V:Polynomial K}{a b c:ℕ}{w:K}
theorem primitive(U W:Polynomial K)(hn:U≠0):
  ∃R A D:Polynomial K,IsCoprime A D∧U=R*A∧W=R*D ∧
  R.natDegree+P0.lEz A D=P0.lEz U W:=by
 obtain⟨A,ha⟩:=gcd_dvd_left U W
 obtain⟨D,hd⟩:=gcd_dvd_right U W
 have hr:gcd U W≠0:=left_ne_zero_of_mul (ha ▸ hn:gcd U W*A≠0)
 have hA:A≠0:=right_ne_zero_of_mul (ha ▸ hn:gcd U W*A≠0)
 obtain⟨x,y,h⟩:=exists_gcd_eq_mul_add_mul U W
 refine⟨gcd U W,A,D,⟨x,y,?_⟩,ha,hd,?_⟩
 · apply mul_left_cancel₀ hr
   calc
    _=(gcd U W*A)*x+(gcd U W*D)*y:=by ring
    _=gcd U W*1:=by rw[←ha,←hd,←h,mul_one]
 unfold P0.lEz
 have he:U.natDegree=(gcd U W).natDegree+A.natDegree:=
  (congrArg natDegree ha).trans (natDegree_mul hr hA)
 by_cases hD:D=0
 · have hW:W=0:=hd.trans (by rw[hD,mul_zero])
   rw[he,hD,natDegree_zero,max_eq_left (Nat.zero_le _)]
   exact(max_eq_left (by rw[hW,natDegree_zero];omega)).symm
 have he':W.natDegree=(gcd U W).natDegree+D.natDegree:=
  (congrArg natDegree hd).trans (natDegree_mul hr hD)
 omega
variable(h:Chord r g t B V F a w)
include h
theorem lGt:
  ∃R A D:Polynomial K,IsCoprime A D∧F w=R*A∧F 1-F 0=R*D ∧
   R.natDegree+P0.lEz A D=a:=by
 have hn:F w≠0:=fun he=>h.safe _ h.anchor 0 (by rw[he,eval_zero])
 obtain⟨z,hz,hz'⟩:∃z∈t,z≠w:=by
  by_contra! hh
  have ht:=Finset.card_le_one.mpr (show ∀x∈t, ∀y∈t,x=y from
   fun x hx y hy=>(hh _ hx).trans (hh _ hy).symm)
  have:=h.aaS
  omega
 have he:C (z-w)*(F 1-F 0)=F z-F w:=by
  rw[h.affine z,h.affine w,map_sub]
  ring
 have hw:=natDegree_sub_le (F z) (F w)
 rw[←he,natDegree_C_mul (sub_ne_zero.mpr hz'),h.height _ hz,h.height _ h.anchor,max_self] at hw
 have hq:P0.lEz (F w) (F 1-F 0)=a:=by
  rw[P0.lEz,h.height _ h.anchor,max_eq_left hw]
 rw[←hq]
 exact primitive _ _ hn
end abk.a5m.Orbit.mVV
end
end
/- DualModel71 -/
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.Orbit.mVV
open Polynomial abk.Protocol
open scoped Classical
variable{r:I→K}{g F:a5j}{t:Finset K}{B V:Polynomial K}{a b c:ℕ}{w:K}
structure amh(r:I→K) (B V:Polynomial K) (F:a5j) (a:ℕ) (w:K)
  {u:dNw}(M:P1.lGq 11372 u ∅):Prop where
 start:M.shift=w
 plane₀:M.pencil₀=0
 plane₁:M.pencil₁=0
 word:M.word=r
 norm:M.E=normalize B
 residue:M.Q+M.E*(V/M.E)=V
 lGt:∀z,M.factor*M.lGt z=F z
 fee:M.factor.natDegree+P0.lEz M.A₀ M.A₁=a
theorem model(h:Chord r g t B V F a w)(hb:B.natDegree+a≤11372):
  ∃(u:dNw) (M:P1.lGq 11372 u ∅),amh r B V F a w M:=by
 obtain⟨R,A,D,hcop,hA,hD,hfee⟩:=lGt h
 let E:=normalize B
 let Q:=V%E
 have hn:E.Monic:=monic_normalize h.nonzero
 have hd:E∣B:=normalize_dvd_iff.mpr (dvd_refl B)
 have he:dNv E:=fun i hi=>h.agI i (eval_eq_zero_of_dvd_of_eval_eq_zero hd hi)
 have hR:R∣F w:=⟨A,hA⟩
 have hr:dNv R:=fun i hi=>h.safe _ h.anchor i (eval_eq_zero_of_dvd_of_eval_eq_zero hR hi)
 have hf:=(h.clean w h.anchor).of_isCoprime_of_dvd_left hd
 have hq:IsCoprime Q E:=by
  have hv:=h.slope.symm.of_isCoprime_of_dvd_right hd
  rw[←EuclideanDomain.mod_add_div V E] at hv
  exact hv.of_add_mul_left_left
 let u₁ (i:I):=(Q.eval (P1.node i)+R.eval (P1.node i)*D.eval (P1.node i)*r i) /
  E.eval (P1.node i)
 let u₀ (i:I):=(R.eval (P1.node i)*A.eval (P1.node i)*r i)/E.eval (P1.node i)-w*u₁ i
 let u:dNw:= ![u₀,u₁]
 have h₀:∀i,E.eval (P1.node i)*(u 0 i+w*u 1 i-(0:Polynomial K).eval (P1.node i)) =
   R.eval (P1.node i)*A.eval (P1.node i)*r i:=by
  intro i
  change _*(u₀ i+w*u₁ i-_)=_
  rw[eval_zero,sub_zero]
  unfold u₀
  rw[sub_add_cancel,mul_div_cancel₀ _ (he i)]
 have h₁:∀i,E.eval (P1.node i)*(u 1 i-(0:Polynomial K).eval (P1.node i)) =
   Q.eval (P1.node i)+R.eval (P1.node i)*D.eval (P1.node i)*r i:=by
  intro i
  change _*(u₁ i-_)=_
  rw[eval_zero,sub_zero]
  exact mul_div_cancel₀ _ (he i)
 have hE:E.natDegree=B.natDegree:=natDegree_normalize
 let M:P1.lGq 11372 u ∅ := {
  shift:=w,pencil₀:=0,pencil₁:=0
  pencil₀_degree:=by rw[degree_zero];exact WithBot.bot_lt_coe _
  pencil₁_degree:=by rw[degree_zero];exact WithBot.bot_lt_coe _
  E:=E,factor:=R,Q:=Q,A₀:=A,A₁:=D,word:=r
  lGL:=h.prime
  lGK:=fun i hi=>(Finset.notMem_empty i hi).elim
  lGl:=hn,lGm:=he,lGx:=fun i _=>hr i
  lGw:=hf.of_isCoprime_of_dvd_right hR
  lGD:=degree_mod_lt _ hn.ne_zero,lGE:=hq
  lGr:=(h.sep.of_isCoprime_of_dvd_left hd).of_isCoprime_of_dvd_right (_root_.map_dvd aNz hd)
  lGu:=hcop
  lGy:=hf.symm.of_isCoprime_of_dvd_left ⟨R,hA.trans (mul_comm ..)⟩
  lGB:=by omega
  lGz:=fun i _=>h₀ i,lGH:=fun i _=>h₁ i }
 refine⟨u,M,rfl,rfl,rfl,rfl,rfl,EuclideanDomain.mod_add_div _ _,?_,hfee⟩
 intro z
 change R*(A+C (z-w)*D)=F z
 calc
  _=F w+C (z-w)*(F 1-F 0):=by rw[hA,hD];ring
  _=F z:=by rw[h.affine z,h.affine w,map_sub];ring
end abk.a5m.Orbit.mVV
end
end
section
set_option maxHeartbeats 1100000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.Orbit.mVV
/- DualJoint71 -/
section
open Polynomial abk.Protocol ieG
open scoped Classical
variable{r:I→K}{g F:a5j}{t:Finset K}{B V:Polynomial K}{a b c:ℕ}{w:K}
variable{u:dNw}{M:P1.lGq 11372 u ∅}
theorem nUs{P:Polynomial K}(hp:P.degree<P0.k):P.natDegree≤131071:=by
 by_cases he:P=0
 · rw[he,natDegree_zero];decide
 exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt he).mpr hp)
theorem nUu(M:P1.lGq 11372 u ∅):M.Q.natDegree≤M.E.natDegree:=by
 by_cases he:M.Q=0
 · rw[he,natDegree_zero];exact Nat.zero_le _
 exact(natDegree_lt_natDegree he M.lGD).le
theorem nUt(H:amh r B V F a w M)(hb:0<B.natDegree)
  {S:Finset I}(hs:178276≤S.card):
  ¬(kW0 P1.node (u 0) P0.k S∧kW0 P1.node (u 1) P0.k S):=by
 rintro ⟨⟨P,hp,hx⟩,⟨Q,hq,hy⟩⟩
 let W:=M.A₀*Q-M.A₁*(P+C M.shift*Q)
 have hd:M.E*W=M.A₀*M.Q:=by
  apply sub_eq_zero.mp
  by_contra hn
  have hsz:S.card≤(M.E*W-M.A₀*M.Q).natDegree:=by
   apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hn P1.node.injective.injOn
   intro i hi
   have h0:=M.lGz i (Finset.notMem_empty _)
   have h1:=M.lGH i (Finset.notMem_empty _)
   rw[H.plane₀,eval_zero,sub_zero] at h0
   rw[H.plane₁,eval_zero,sub_zero] at h1
   simp only[W,eval_sub,eval_add,eval_mul,eval_C,hx i hi,hy i hi]
   linear_combination M.A₀.eval (P1.node i)*h1-M.A₁.eval (P1.node i)*h0
  have hmax:=M.lGB
  unfold P0.lEz at hmax
  have hc:(P+C M.shift*Q).natDegree≤131071:=
   (natDegree_add_le ..).trans (max_le (nUs hp) ((natDegree_C_mul_le ..).trans (nUs hq)))
  have hW:W.natDegree≤142443:=by
   apply(natDegree_sub_le ..).trans
   exact max_le (natDegree_mul_le.trans (by have:=nUs hq;omega))
    (natDegree_mul_le.trans (by omega))
  have hq':=nUu M
  have hu:(M.E*W-M.A₀*M.Q).natDegree≤153815:=by
   apply(natDegree_sub_le ..).trans
   exact max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega))
  omega
 have he:=(M.lGy.mul_left M.lGE).symm.isUnit_of_dvd
  (show M.E∣M.A₀*M.Q from ⟨W,hd.symm⟩)
 have hz:=natDegree_eq_zero_of_isUnit he
 rw[H.norm,natDegree_normalize] at hz
 omega
end
/- DualMark71 -/
section
open Polynomial abk.Protocol
open scoped Classical
variable{r:I→K}{g F:a5j}{t:Finset K}{B V:Polynomial K}{a b c:ℕ}{w z:K}
variable{u:dNw}{M:P1.lGq 11372 u ∅}
variable(h:Chord r g t B V F a w)(H:amh r B V F a w M)
include H in
theorem gfZ:M.gfZ=(B.natDegree:ℤ)-a:=by
 have:=H.fee
 rw[P1.lGq.gfZ,H.norm,natDegree_normalize]
 omega
include h H
theorem quotient(hz:z∈t):
  ∃P:Polynomial K,M.E*P=C (M.label z)*M.Q+M.factor*M.lGt z*g z ∧
   P.degree<P0.k:=by
 have hd:M.E∣C (M.label z)*M.Q+M.factor*M.lGt z*g z:=by
  rw[H.lGt,P1.lGq.label,H.start]
  have h₀:M.E∣C (z-w)*V+F z*g z:=by rw[H.norm];exact normalize_dvd_iff.mpr (h.residue z hz)
  have h₁:M.E∣C (z-w)*(M.E*(V/M.E)):=
   dvd_mul_of_dvd_right (dvd_mul_right ..) _
  convert dvd_sub h₀ h₁ using 1
  linear_combination C (z-w)*H.residue
 obtain⟨P,hP⟩:=hd
 refine⟨P,hP.symm,?_⟩
 by_cases hn:P=0
 · rw[hn,degree_zero];exact WithBot.bot_lt_coe _
 have he:M.E.natDegree=B.natDegree:=by rw[H.norm,natDegree_normalize]
 have hq:=(natDegree_C_mul_le (M.label z) M.Q).trans (nUu M)
 have h₀:(M.factor*M.lGt z*g z).natDegree≤131071+B.natDegree:=by
  rw[H.lGt]
  apply natDegree_mul_le.trans
  rw[h.height z hz]
  have:=h.agx
  have:=h.degree z hz
  omega
 have hm:=natDegree_add_le (C (M.label z)*M.Q) (M.factor*M.lGt z*g z)
 rw[hP,natDegree_mul M.lGl.ne_zero hn] at hm
 apply(natDegree_lt_iff_degree_lt hn).mp
 change P.natDegree<131072
 omega
theorem aqL(hz:z∈t)(hm:178276≤(marks r (g z)).card):
  Nonempty (P1.lGp (A:=178276) M z (g z)):=by
 obtain⟨P,hP,hk⟩:=quotient h H hz
 have hh (i:I) (hi:i∈marks r (g z)):(g z).eval (P1.node i)=M.word i:=by
  rw[H.word]
  exact(Finset.mem_filter.mp hi).2
 have hh' (i:I) (hi:i∈marks r (g z)):P.eval (P1.node i)=u 0 i+z*u 1 i:=by
  apply mul_left_cancel₀ (M.lGm i)
  have he:=congrArg (fun T:Polynomial K=>T.eval (P1.node i)) hP
  simp only[P1.lGq.lGt,P1.lGq.label,eval_mul,eval_add,eval_C,hh i hi] at he
  have h0:=M.lGz i (Finset.notMem_empty _)
  have h1:=M.lGH i (Finset.notMem_empty _)
  rw[H.plane₀,eval_zero,sub_zero] at h0
  rw[H.plane₁,eval_zero,sub_zero] at h1
  linear_combination he-h0-(z-M.shift)*h1
 let bad:P1.ieE 178276 u z:=⟨marks r (g z),P,hm,hk,hh',nUt H h.width hm⟩
 refine⟨bad,by simp,h.fixed z hz,Or.inr ?_,hh,?_,?_⟩
 · rw[gfZ H]
   change _≤(131072:ℤ)-1+_
   have:=h.degree _ hz
   have:=h.agx
   omega
 · have he:=(h.clean z hz).symm.of_isCoprime_of_dvd_right
    (show M.E∣B from H.norm.symm ▸ normalize_dvd_iff.mpr (dvd_refl B))
   rw[←H.lGt] at he
   exact he.of_mul_left_right
 · rw[P1.lGq.decoder,H.plane₀,H.plane₁,mul_zero,sub_zero,sub_zero]
   change M.E*P-_=_
   rw[hP,add_sub_cancel_left]
end
end abk.a5m.Orbit.mVV
end
end
end
noncomputable section
namespace abk.a5m.Orbit.mVV
open abk.Protocol
open scoped Classical
variable{r:I→K}{g F:a5j}{t:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
theorem family(h:Chord r g t B V F a w)(hb:B.natDegree+a≤11372)
  (hm:∀z∈t,178276≤(marks r (g z)).card):
  ∃(u:dNw) (M:P1.lGq 11372 u ∅) (U:P1.lGn 178276 M t),
  amh r B V F a w M∧M.E.natDegree=B.natDegree ∧
  M.gfZ=(B.natDegree:ℤ)-a∧U.scalar=g∧M.word=r:=by
 obtain⟨u,M,H⟩:=model h (by omega)
 let U:P1.lGn 178276 M t:=
  ⟨g,fun z hz=>(aqL h H hz (hm z hz)).some,h.inj⟩
 exact⟨u,M,U,H,by rw[H.norm,Polynomial.natDegree_normalize],gfZ H,rfl,H.word⟩
end abk.a5m.Orbit.mVV
end
end
