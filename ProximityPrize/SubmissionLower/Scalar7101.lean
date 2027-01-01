import ProximityPrize.SubmissionLower.LegacyPart214
import ProximityPrize.SubmissionLower.LegacyPart146
import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.LegacyPart115
import ProximityPrize.SubmissionLower.LegacyPart155
import ProximityPrize.SubmissionLower.BevelInterpolation
import ProximityPrize.SubmissionLower.ScalarGrid
import ProximityPrize.SubmissionLower.HarvestFive18
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
set_option Elab.async false
set_option linter.all false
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
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
namespace Box71
def fieldSize73:=(2130706433:ℕ)^6
def listSize73:=137259514797812246
def limitX(b:ℕ):=17*178469+50*b
def limitR(b a:ℕ):=25*(262144+limitX b)+25*limitX b-625*(131071+b-a)
theorem toll_c(n H:ℕ):toll 25 H n 17 0=153*n*(H+1):=by
 rw[toll_formula,mul_zero,add_zero,show(∑i:Fin 17,(17-i.val))=153 by decide+kernel]
theorem toll_p(b H p:ℕ)(h:25*p≤H):feeFast 25 H b 25 p=325*b*(H+1)+2925*b*p:=by
 exact fast_exact (t:=2600) h Kq Kq Kq
theorem supply_lower(E d H:ℕ):
  26*E*(H+1)≤ supply 25 E d H+325*d*(H+1):=
 supply_floor (M:=25) Kq E d H
theorem room_enough(b a H:ℕ)
  (hh:25*2130706433≤H)
  (hc:153*262144*(H+1)+(325*b*(H+1)+2925*b*1+
    (325*b*(H+1)+2925*b*2130706433))+325*(131071+b-a)*(H+1)<26*limitX b*(H+1)):
  fastSpace 25 (limitX b) (131071+b-a) H 262144 17 b 25 1 b 2130706433:=by
 rw[fastSpace,toll_c,toll_p b H 1 (by omega),toll_p b H _ hh]
 exact Nat.add_lt_add_iff_right.mp (hc.trans_le (supply_lower ..))
def Covers(b a H:ℕ):=
  ScaleProfile 2130706433 fieldSize73 listSize73 262144 b 178469
   (131071+b-a) 17 25 25 (limitX b) H (limitR b a)
theorem upper{b a:ℕ}(hl:12246≤b+a)(hu:b+a≤15091):
  ∃H,Covers b a H:=by
 by_cases h12500:12500≤b+a
 · refine⟨400000000000,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only[fieldSize73,listSize73,limitX,limitR,priceTag]<;>omega
 by_cases h12300:12300≤b+a
 · refine⟨460000000000,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only[fieldSize73,listSize73,limitX,limitR,priceTag]<;>omega
 by_cases h12266:12266≤b+a
 · refine⟨480000000000,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only[fieldSize73,listSize73,limitX,limitR,priceTag]<;>omega
 by_cases h12250:12250≤b+a
 · refine⟨485000000000,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only[fieldSize73,listSize73,limitX,limitR,priceTag]<;>omega
 by_cases h12247:12247≤b+a
 · refine⟨485500000000,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only[fieldSize73,listSize73,limitX,limitR,priceTag]<;>omega
 refine⟨485700000000,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,?_,?_,?_,?_,?_,?_⟩ <;>
   simp only[fieldSize73,listSize73,limitX,limitR,priceTag]<;>omega
end Box71
end Koala73.Polar
end
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
open Twin Koala73.Polar
variable{g:Decoders}{t:Finset K}{a b:ℕ}
variable{w:K}{B V:Polynomial K}{r:I→K}{F:Decoders}
namespace Chord
theorem ns2l(h:Chord r g t B V F a w)(hm:∀z∈t,178469≤(marks r (g z)).card){s:Finset K}(hs:s⊆t):∃u:Polynomial K,
  Instance arena u g s 178469 (131071+B.natDegree-a):=by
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
theorem nv7H(h:Chord r g t B V F a w)(hmass:∀z∈t,178469≤(marks r (g z)).card)(hl:137259514797812248≤t.card)
  {m s M E H e:ℕ}
  (hc:ScaleProfile 2130706433 Box71.fieldSize73 137259514797812246 262144
   B.natDegree 178469 (131071+B.natDegree-a) m s M E H e):False:=by
 obtain⟨u,hu,he⟩:=Finset.exists_subset_card_eq (show 137259514797812246≤t.card by omega)
 obtain⟨U,ht⟩:=h.ns2l hmass hu
 have hv:Fintype.card K=Box71.fieldSize73:=Sol1.C64.native_field_card
 have hm:(secondary B V F w).D.natDegree=(primary B V F w).D.natDegree:=
  turn_degree _
 have hq:ScaleProfile p (Fintype.card K) u.card arena.card
   (primary B V F w).D.natDegree 178469 (131071+B.natDegree-a) m s M E H e:=by
  rw[size_arena,hv,he]
  exact hc
 exact scale_impossible ht (h.primary_works hu) (h.secondary_works hu) h.sep
  h.primary_fast h.secondary_fast hm hq
theorem nEC6(h:Chord r g t B V F a w)(hl:137259514797812248≤t.card)
  (hm:∀z∈t,178469≤(marks r (g z)).card):B.natDegree+a≤12245:=by
 by_contra! hb
 obtain⟨H,hc⟩:=Box71.upper hb (h.scale_joint hl)
 exact h.nv7H hm hl hc
end Chord
end Koala73.Slices.Orbit
end
end
section
set_option maxHeartbeats 950000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.ScaleBoard
open Polynomial Finset
open scoped Polynomial Classical
/- ScaleBoardDet73 -/
section
variable{m t:ℕ}{R:Type*} [CommRing R]{π:R}{P Q:R[X]}
def cost(m t:ℕ)(j:Fin (m+m)):ℕ:=
 j.addCases (fun l:Fin m=>t-l.val) (fun l:Fin m=>t-l.val)
theorem cost_sum(ht:t≤ m): ∑j,cost m t j=t*(t+1):=by
 rw[Fin.sum_univ_add]
 simp only[cost,Fin.addCases_left,Fin.addCases_right,←mul_two]
 exact Tangent.triangle ht
def exponent(m t:ℕ)(σ:Equiv.Perm (Fin (m+m)))(j:Fin (m+m)):ℕ:=
 2*t-(σ j).val-cost m t j
theorem total(ht:t≤ m)(σ:Equiv.Perm (Fin (m+m))):
  t^2≤ ∑j,exponent m t σ j:=by
 have he: ∑j,(2*t-(σ j).val)≤ ∑j,(exponent m t σ j+cost m t j):=
  sum_le_sum fun _ _=>by unfold exponent;omega
 rw[Equiv.sum_comp σ (fun i=>2*t-i.val),sum_add_distrib,cost_sum ht] at he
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
theorem translated(q:Polynomial (Polynomial A))(y:A):
  taylor (C y) (byCoeff (speed A) q)=byCoeff (speed A) (taylor (C y) q):=by
 let:Differential A[X]:=⟨speed A⟩
 have hc (b:A[X]):byCoeff (speed A) (C b)=C (speed A b):=
  Differential.mapCoeffs_C b
 have hx:byCoeff (speed A) Polynomial.X=0:=Differential.mapCoeffs_X
 have he:=rule (e:=byCoeff (speed A)) (d:=speed A) hc q (Polynomial.X+C (C y))
 rw[map_add,hx,hc,speed_eq,derivative_C,map_zero,add_zero,mul_zero,add_zero] at he
 rw[taylor_apply,taylor_apply]
 simpa only[algebraMap_eq,eval_map,comp] using he.symm
theorem x_contact(hp:∀i,π^(t-i)∣(taylor (C y) q).coeff i)(j:ℕ):
  π^(t-j-1)∣(taylor (C y) (byCoeff (speed A) q)).coeff j:=by
 rw[translated,byCoeff_at,speed_eq]
 exact pow_sub_one_dvd_derivative_of_pow_dvd (hp j)
theorem y_contact(hp:∀i,π^(t-i)∣(taylor (C y) q).coeff i)(j:ℕ):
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
theorem lifted{B:Type*} [CommRing B]{p:B[X]}{v b:B}(j:ℕ)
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
 exact dvd_add (dvd_add (lifted j (ha j)) (dvd_mul_of_dvd_left (lifted j (hb j)) _))
  (dvd_mul_of_dvd_left (lifted j (hc j)) _)
theorem local_charge[IsDomain A](he:q.natDegree=m)(hm:0< m)(ht:t≤ m)
  (hl:π∣l)(hu:π∣C y-U)(hp:∀i,π^(t-i)∣(taylor (C y) q).coeff i):
  C (π^(t^2))∣seed m l U q:=by
 have hd:=natDegree_derivative_le q
 rw[he] at hd
 have he':=(natDegree_map_eq_of_injective C_injective q).trans he
 have hc:(cubic ((Polynomial.X-C U)*derivative q) (C l*byCoeff (speed A) q)
   (C l*derivative q) 0).natDegree≤ m:=by
  apply cubic_le
  · apply natDegree_mul_le.trans
    rw[natDegree_X_sub_C]
    omega
  · exact(natDegree_C_mul_le ..).trans ((byCoeff_le _ _).trans_eq he)
  · exact(natDegree_C_mul_le ..).trans (hd.trans (Nat.sub_le ..))
  simp
 rw[seed,probe,output,←Tangent.shift he' hc (C (C y)),map_pow]
 exact square ht (fun j=>lifted j (hp j))
  (rows (target hu (y_contact hp)) (restore hl (x_contact hp)) (restore hl (y_contact hp)))
end
end Koala73.Polar.ScaleBoard
end
end
/- ScaleBoardContent73 -/
section
set_option maxHeartbeats 290000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.ScaleBoard
open Polynomial Finset
open scoped Polynomial Classical
variable{F:Type*} [Field F]{m t:ℕ}{x y:F}{S:Finset F}
  {U:F[X]}{q:Polynomial (Polynomial (Polynomial F))}
theorem at_site(he:q.natDegree=m)(hm:0< m)(ht:t≤ m)
  (hx:x∈S)(hy:U.eval x=y)
  (hp:∀j,(Polynomial.X-C (C x))^(t-j)∣(taylor (C (C y)) q).coeff j):
  (Polynomial.X-C (C x))^(t^2)∣(board m S U q).content:=by
 have hl:Polynomial.X-C x∣nodes S:=dvd_prod_of_mem (fun i=>Polynomial.X-C i) hx
 have hu:Polynomial.X-C x∣C y-U:=by
  apply dvd_iff_isRoot.mpr
  rw[IsRoot.def,eval_sub,eval_C,hy,sub_self]
 have hl':=_root_.map_dvd (mapRingHom (C (R:=F))) hl
 have hu':=_root_.map_dvd (mapRingHom (C (R:=F))) hu
 rw[coe_mapRingHom,Polynomial.map_sub,map_X,map_C] at hl' hu'
 rw[Polynomial.map_sub,map_C] at hu'
 exact dvd_content_iff_C_dvd.mpr (local_charge he hm ht hl' hu' hp)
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
  (divisor T u w).map C∣(board m S U q).content:=by
 rw[divisor,←coe_mapRingHom,map_prod]
 simp only[coe_mapRingHom,Polynomial.map_pow,Polynomial.map_sub,map_X,map_C]
 apply prod_dvd_of_coprime
 · intro i hi₁ j hi₂ h
   exact(coprime (x:=u i) (y:=u j) (fun h'=>h (hi hi₁ hi₂ h'))).pow
 exact fun i h=>at_site he hm (ht i h) (hx i h) (hy i h) (hp i h)
theorem charge(he:q.natDegree=m)(hm:0< m)
  (hn:board m S U q≠0)
  (hi:Set.InjOn u ↑T)(hx:∀i∈T,u i∈S)(hy:∀i∈T,U.eval (u i)=v i)
  (ht:∀i∈T,w i≤ m)
  (hp:∀i∈T, ∀j,(Polynomial.X-C (C (u i)))^(w i-j)∣(taylor (C (C (v i))) q).coeff j):
  ∑i∈T,w i^2≤(board m S U q).content.natDegree:=by
 have hb:=natDegree_le_of_dvd (product he hm hi hx hy ht hp) (mt content_eq_zero_iff.mp hn)
 rwa[natDegree_map_eq_of_injective C_injective,degree] at hb
end Koala73.Polar.ScaleBoard
end
end
/- ScaleBoardBill73 -/
section
set_option maxHeartbeats 950000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.ScaleBoard
open Polynomial Finset
open scoped Polynomial Classical
open Koala73.Square
variable{F:Type*} [Field F]{m p d n E e H c M A:ℕ}{s S:Finset F}
  {P q:Polynomial (Polynomial (Polynomial F))}{U:F[X]}{f:F→F[X]}
theorem split_saving(hp:P≠0)(hx:∀i,(P.coeff i).natDegree≤e)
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
theorem bill(hc:ScaleCap F p M n E e d)(hn:S.card≤n)(hu:U.natDegree≤n)
  (ht:Instance S U f s A d)(hr:Rooted q s f)
  (he:q.natDegree=m)(hm:0< m)(hM:m≤M)
  (hx:Fit q E d)(hz:∀i,narrow (q.coeff i) H)
  (hy:resultant q (derivative q) m m≠0)(hb:resultant q (fleck q) m m≠0)
  (hi:Top q s f d)
  (hsave:board m S U q≠0→c≤(board m S U q).content.natDegree):
  s.card*(A-d)≤priceTag M (e-c) (A-d)*H:=by
 let P:=board m S U q
 let v:=fun z:F=>(cert q m).map (evalRingHom z)=0
 let a:=s.filter v
 let b:=s.filter fun z=> ¬v z
 have ha:a.card≤(4*M+1)*H:=
  ((cert_narrow hz).few (cert_ne he hm hy hb) s).trans
   (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hM) _))
 have hp:b.card*(A-d)≤2*(e-c)*(2*M*H):=by
  by_cases hv:b.Nonempty
  · obtain⟨z,hz'⟩:=hv
    have hz₀:(cert q m).map (evalRingHom z)≠0:=(mem_filter.mp hz').2
    obtain⟨hdeg,hsep,_⟩:=spec_deg he hm hz₀
    have hP:P≠0:=by
     have hw:specialize P z≠0:=by
      rw[show P=board m S U q from rfl,read_board,←seed_eq]
      exact seed_ne (U:=U) hdeg hm (nodes_ne S) hsep
     exact fun h=>hw (by rw[h,specialize,Polynomial.map_zero])
    have hPx (i:ℕ):(P.coeff i).natDegree≤e:=
     seed_graded (A:=Polynomial F) (n:=n) (m:=m) (P:=q) (E:=E) (e:=e) (d:=d) (l:=(nodes S).map C) (U:=U.map C) hx
      (natDegree_map_le.trans ((nodes_deg S).le.trans hn))
      (natDegree_map_le.trans hu) (scale_bridge hc.bound hc.expr hM) i
    have hPz (i:ℕ):narrow (P.coeff i) (2*M*H):=
     ((Size.deg F).lift.lift.up
      (seed_height (m:=m) (H:=H) (q:=q) (Size.deg F) (constant_height (nodes S)) (constant_height U) hz)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hM))) i
    obtain⟨hd,_,hz''⟩:=split_bounds hP hPx hPz
    have hx':=split_saving hP hPx (hsave hP)
    have hww:P.primPart.natDegree≤2*M:=by
     rw[natDegree_primPart]
     exact(seed_width (m:=m) (q:=q) (l:=(nodes S).map C) (U:=U.map C)).trans (Nat.mul_le_mul_left 2 hM)
    apply Koala73.Polar.total (isPrimitive_primPart P) hx' hz''
     ((Nat.mul_le_mul (Nat.sub_le e c) hww).trans_lt hc.large)
    intro w hw
    obtain⟨hw',hc'⟩:=mem_filter.mp hw
    obtain⟨T,hT,hA,ht'⟩:=ht.rich w hw'
    obtain⟨h₁,h₂⟩:=due (hM.trans_lt hc.fac) he hm hy
     (hd.trans_lt hc.characteristic) (show P=board m S U q from rfl) (z:=w) hc'
     hT ht' (hr w hw') (hi w hw' (by rwa[he]))
    exact⟨h₁,Nat.sub_le_iff_le_add.mpr (hA.trans h₂)⟩
  simp[not_nonempty_iff_eq_empty.mp hv]
 have hcard:a.card+b.card=s.card:=card_filter_add_card_filter_not ..
 rw[←hcard,add_mul,add_comm,priceTag,add_mul]
 exact Nat.add_le_add (by rwa[mul_assoc (2*(e-c))]) (by
  rw[mul_right_comm]
  exact Nat.mul_le_mul_right _ ha)
end Koala73.Polar.ScaleBoard
end
end
/- ScaleAssignOrd73 -/
section
set_option maxRecDepth 16000
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.ScaleProfile
open Polynomial Finset
open scoped Polynomial Classical
variable{A:Type*} [CommRing A][IsDomain A]{π y:A}{P Q:Polynomial A}{u m:ℕ}
def ord(π y:A)(u:ℕ)(P:Polynomial A):=
 multiplicity (C π) ((taylor y P).comp (C (π^u)*Polynomial.X))
theorem ord_nonzero(hp:Prime π)(hP:P≠0):
  (taylor y P).comp (C (π^u)*Polynomial.X)≠0:=by
 rwa[Ne,comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero
  (pow_ne_zero u hp.ne_zero)),taylor_eq_zero]
theorem ord_mul[UniqueFactorizationMonoid A](hp:Prime π)(hP:P≠0)(hQ:Q≠0):
  ord π y u (P*Q)= ord π y u P+ord π y u Q:=by
 have h:Prime (C π):=prime_C_iff.mpr hp
 rw[ord,taylor_mul,mul_comp]
 exact multiplicity_mul h (FiniteMultiplicity.of_prime_left h
  (mul_ne_zero (ord_nonzero hp hP) (ord_nonzero hp hQ)))
theorem ord_coeff(hp:Prime π)(j:ℕ):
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
theorem le_ord[UniqueFactorizationMonoid A](hp:Prime π)(hP:P≠0)
  (hv:∀j,π^(m-j*u)∣(taylor y P).coeff j):m≤ord π y u P:=by
 have h:Prime (C π):=prime_C_iff.mpr hp
 apply(FiniteMultiplicity.of_prime_left h (ord_nonzero (y:=y) (u:=u) hp hP)).le_multiplicity_of_pow_dvd
 rw[←map_pow,C_dvd_iff_dvd_coeff]
 intro j
 rw[comp_C_mul_X_coeff,←pow_mul,mul_comm u j]
 apply dvd_trans (pow_dvd_pow π (show m≤ m-j*u+j*u by omega))
 rw[pow_add]
 exact mul_dvd_mul (hv j) (dvd_refl _)
theorem ord_lead(hp:Prime π):
  π^(ord π y u P-P.natDegree*u)∣P.leadingCoeff:=by
 have h:=ord_coeff (P:=P) (y:=y) (u:=u) hp (taylor y P).natDegree
 rwa[coeff_natDegree,natDegree_taylor,leadingCoeff_taylor] at h
theorem ord_le(hp:Prime π)(hP:P.IsPrimitive):
  ord π y u P≤P.natDegree*u:=by
 by_contra! ht
 have hh:C π∣taylor y P:=by
  apply(C_dvd_iff_dvd_coeff _ _).mpr
  intro j
  by_cases hj:j≤P.natDegree
  · have hl:=Nat.mul_le_mul_right u hj
    exact dvd_trans (dvd_pow_self π (show ord π y u P-j*u≠0 by omega)) (ord_coeff hp j)
  rw[coeff_eq_zero_of_natDegree_lt (by rw[natDegree_taylor];omega)]
  exact dvd_zero _
 obtain⟨G,hG⟩:=hh
 have hc:=congrArg (taylor (-y)) hG
 rw[taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_C] at hc
 exact hp.not_isUnit (hP π ⟨_,hc⟩)
end Koala73.Polar.ScaleProfile
end
end
/- ScaleBoardOrd73 -/
section
set_option maxHeartbeats 950000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.ScaleBoard
open Polynomial Finset
open scoped Polynomial Classical
open ScaleProfile
open Koala73.Square
variable{F:Type*} [Field F]{m p d n E e H M A:ℕ}{s S:Finset F}
  {q:Polynomial (Polynomial (Polynomial F))}{U:F[X]}{f:F→F[X]}
variable{ι:Type*}{T:Finset ι}{u v:ι→F}
def contact(q:Polynomial (Polynomial (Polynomial F)))(x y:F):=
 ord (Polynomial.X-C (C x)) (C (C y)) 1 q
variable[Fintype F][CharP F p]
end Koala73.Polar.ScaleBoard
end
end
section
set_option maxHeartbeats 1100000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.ScaleBoard
open Polynomial Finset Koala73.Square
open scoped Polynomial Classical
variable{F:Type*} [Field F]
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
variable{M n E e p A d H k m h j W B L:ℕ}
variable{S s:Finset F}{U:F[X]}{f:F→F[X]}{q b r:Polynomial (Polynomial (Polynomial F))}
/- FairSum71 -/
section
def Fee(A d B L:ℕ)(S:Finset F)(U:F[X])(q:Aj):Prop:=
 ∀{s:Finset F} {f:F→F[X]},Instance S U f s A d→Rooted q s f→s.card≤L →
  s.card*(A-d)≤B*highZ q+q.natDegree*(A-d)
theorem fee_const(hm:q.natDegree=0)(hn:q≠0)(hp:A-d≤B):Fee A d B L S U q:=by
 intro s f ht hr _
 apply(Nat.mul_le_mul_right _ (constant_label hn hm hr)).trans
 rw[mul_comm]
 exact(Nat.mul_le_mul_right _ hp).trans (Nat.le_add_right _ _)
theorem fee_fixed(hm:highZ q=0)(hn:q≠0):Fee A d B L S U q:=by
 intro s f ht hr _
 exact(Nat.mul_le_mul_right _ (fixed_label hn hm ht hr)).trans (Nat.le_add_left _ _)
theorem fee_mul(hb:Fee A d B L S U b)(hq:Fee A d B L S U q)
  (hn:b*q≠0):Fee A d B L S U (b*q):=by
 intro s f ht hr hL
 obtain⟨hb',hq'⟩:=mul_ne_zero_iff.mp hn
 let P₁:=fun z=>(specialize b z).eval (f z)=0
 let a:=s.filter P₁
 let v:=s.filter fun z=> ¬P₁ z
 have ha:a⊆s:=filter_subset _ _
 have hv:v⊆s:=filter_subset _ _
 have h₁:Rooted b a f:=fun z hz=>(mem_filter.mp hz).2
 have h₂:Rooted q v f:=by
  intro z hz
  have h:=hr z (hv hz)
  rw[specialize,Polynomial.map_mul,eval_mul] at h
  exact(mul_eq_zero.mp h).resolve_left (mem_filter.mp hz).2
 have hx:=hb (ht.subset ha) h₁ ((card_le_card ha).trans hL)
 have hy:=hq (ht.subset hv) h₂ ((card_le_card hv).trans hL)
 have hs:a.card+v.card=s.card:=card_filter_add_card_filter_not ..
 rw[←hs,add_mul,highZ_mul hb' hq',mul_add,natDegree_mul hb' hq',add_mul]
 omega
theorem fee_all(hp:A-d≤B)(hn:q≠0)
  (h:∀b:Aj,b∣q→Irreducible b→0<b.natDegree→0<highZ b →
   Fee A d B L S U b):Fee A d B L S U q:=by
 induction q using WfDvdMonoid.induction_on_irreducible with
 | zero=>exact False.elim (hn rfl)
 | unit u hu=>
  obtain⟨x,_,rfl⟩:=Polynomial.isUnit_iff.mp hu
  exact fee_const (natDegree_C _) hn hp
 | mul a i ha hi ih=>
  have hi':Fee A d B L S U i:=by
   by_cases hy:i.natDegree=0
   · exact fee_const hy hi.ne_zero hp
   by_cases hz:highZ i=0
   · exact fee_fixed hz hi.ne_zero
   exact h i (dvd_mul_right _ _) hi (Nat.pos_of_ne_zero hy) (Nat.pos_of_ne_zero hz)
  intro s f ht hr hL
  exact fee_mul hi' (ih ha fun b hb=>h b (hb.trans (dvd_mul_left a i))) hn ht hr hL
end
/- FairPull71 -/
/- Frobenius pullback saves a factor p in the label degree. Adapted from ScalePrice73. -/
section
def tollRate(M B g:ℕ):=4*B+(4*M+1)*g
theorem price_small(hk:k≤M)(hb:k*e≤B):
  priceTag k e h≤tollRate M B h:=by
 rw[priceTag,tollRate,show 2*e*(2*k)=4*(k*e) by ring]
 exact Nat.add_le_add (Nat.mul_le_mul_left _ hb)
  (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hk) _))
theorem flat_rate(h₁:M*e≤p*B)(h₂:p*k≤H)(h₃:k≤H):
  priceTag M e h*k≤tollRate M B h*H:=by
 unfold priceTag tollRate
 rw[Nat.add_mul _ _ k,Nat.add_mul _ _ H]
 apply Nat.add_le_add _ (Nat.mul_le_mul_left _ h₃)
 calc
  _=4*(M*e)*k:=by ring
  _≤4*(p*B)*k:=Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 h₁)
  _=4*B*(p*k):=by ring
  _≤_:=Nat.mul_le_mul_left _ h₂
variable[Fintype F][CharP F p][Fact p.Prime]
theorem fee_fleck(hc:ScaleCap F p M n E e d)(hn:S.card≤n)
  (hs:n+4*M*E+L*E<Fintype.card F)(hq:M*e≤p*B)
  (hne:q≠0)(hM:q.natDegree≤M)(hw:Fit q E d)
  (hz:0<highZ q)(hflat:fleck q=0):
  Fee A d (tollRate M B (A-d)) L S U q:=by
 intro t g ht hr hL
 have hp:p.Prime:=Fact.out
 obtain⟨b,hb⟩:=pull_back hflat hp.ne_zero
 have hh:highZ b*p≤highZ q:=by
  apply(Nat.le_div_iff_mul_le hp.pos).mp
  apply highZ_le.mpr
  intro i j
  apply(Nat.le_div_iff_mul_le hp.pos).mpr
  have hv:=highZ_le.mp (le_refl (highZ q)) i j
  conv at hv=>lhs;rw[←hb,coeff_map,coe_mapRingHom,coeff_map]
  exact(natDegree_expand p ((b.coeff i).coeff j)).ge.trans hv
 obtain⟨hwb,hdb⟩:=pull_fit hb hp.pos hw
 have hnb:b≠0:=by
  intro h
  rw[h,Polynomial.map_zero] at hb
  exact hne hb.symm
 let u:=frobenius F p
 have hi:Function.Injective u:=frobenius_inj F p
 have htu:=ht.relabel u hi
 have hrt:Rooted b (t.image u) (g ∘ Function.invFun u):=by
  intro z hzt
  obtain⟨x,hx,rfl⟩:=mem_image.mp hzt
  rw[Function.comp_apply,Function.leftInverse_invFun hi]
  change eval (g x) (specialize b (x^p))=0
  rw[pull_eval hb]
  exact hr x hx
 have hcard:n+4*M*E+(t.image u).card*E<Fintype.card F:=by
  rw[card_image_of_injective _ hi]
  exact(Nat.add_le_add_left (Nat.mul_le_mul_right E hL) _).trans_lt hs
 have hu:=scale_cost hc hn (le_refl (highZ b)) hnb (hdb.le.trans hM) hwb htu hrt hcard
 rw[card_image_of_injective _ hi,hdb] at hu
 rw[mul_comm] at hh
 exact hu.trans (Nat.add_le_add_right (flat_rate hq hh (pull_cost hb hp.one_lt hz).le) _)
end
end Koala73.Polar.ScaleBoard
end
end
section
set_option maxHeartbeats 950000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.ScaleBoard
/- OrbitMove71 -/
section
open Polynomial Finset ScaleProfile
open scoped Polynomial Classical
section
variable{A:Type*} [CommRing A]
  {E d:ℕ}{q:Polynomial (Polynomial A)}{c:A}
theorem fit_hasse(hf:Fit q E d)(j:ℕ):
  Fit (hasseDeriv j q) (E-j*d) d:=by
 intro i hi
 rw[hasseDeriv_coeff] at hi ⊢
 have h:=hf (i+j) (right_ne_zero_of_mul hi)
 rw[Nat.add_mul] at h
 rw[←C_eq_natCast]
 exact(Nat.add_le_add_right (natDegree_C_mul_le ..) _).trans (by omega)
theorem shift_hasse(j:ℕ):
  hasseDeriv j (shift E d c q)=shift (E-j*d) d c (hasseDeriv j q):=by
 ext i:2
 rw[hasseDeriv_coeff,coeff_shift,coeff_shift,hasseDeriv_coeff,Nat.add_mul,
  Nat.sub_sub,add_comm (i*d),←C_eq_natCast,warp_const]
theorem shift_taylor(hf:Fit q E d)(j:ℕ){g:A[X]}(hg:g.natDegree≤d):
  (taylor (warp d c g) (shift E d c q)).coeff j =
   warp (E-j*d) c ((taylor g q).coeff j):=by
 rw[taylor_coeff,taylor_coeff,shift_hasse,(fit_hasse hf j).eval_shift hg]
end
section
variable{A:Type*} [CommRing A][IsDomain A]{π y z:A}
  {P:Polynomial A}{m:ℕ}
theorem change_ord[UniqueFactorizationMonoid A](hp:Prime π)(hn:P≠0)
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
  (ord_nonzero (y:=z) (u:=1) hp hn)).le_multiplicity_of_pow_dvd
 rw[he]
 obtain⟨T,hT⟩:=hb
 rw[hT,taylor_mul,taylor_pow,taylor_C]
 exact dvd_mul_right _ _
theorem warp_power_dvd{E:ℕ}{f:A[X]}{x c:A}
  (hf:f.natDegree≤E)(hd:(Polynomial.X-C x)^m∣f)
  {π':A[X]}(hw:π'∣warp 1 c (Polynomial.X-C x)):
  π'^m∣warp E c f:=by
 by_cases hn:f=0
 · rw[hn,warp_zero]
   exact dvd_zero _
 obtain⟨g,hg⟩:=hd
 rw[hg,natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _))
  (right_ne_zero_of_mul (hg ▸ hn)),natDegree_pow,natDegree_X_sub_C] at hf
 have hh:=warp_mul (c:=c) (f:=(Polynomial.X-C x)^m) (E:=m*1)
  (by rw[natDegree_pow,natDegree_X_sub_C]) (show g.natDegree≤E-m from by omega)
 rw[mul_one,Nat.add_sub_of_le (show m≤E by omega)] at hh
 have h₀:=warp_pow (c:=c) (show(Polynomial.X-C x).natDegree≤1 from (natDegree_X_sub_C _).le) m
 rw[mul_one] at h₀
 rw[hg,hh,h₀]
 exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hw m) _
end
section
variable{F:Type*} [Field F]{q:Polynomial (Polynomial (Polynomial F))}
  {E d:ℕ}{x y c:F}
theorem moved_value(hx:x≠c){p:F[X]}(hp:p.natDegree≤d):
  eval (C ((x-c)⁻¹)) (warp d (C c) (p.map C))=C (p.eval x/(x-c)^d):=by
 have hv:(warp d c p).eval ((x-c)⁻¹)=p.eval x/(x-c)^d:=
  (eq_div_iff (pow_ne_zero d (sub_ne_zero.mpr hx))).mpr (warp_at hp hx)
 rw[←warp_map,eval_map_apply,hv]
theorem contact_shift(hx:x≠c)(hf:Fit q E d)(hq:q≠0):
  contact q x y≤contact (shift E d (C c) q) ((x-c)⁻¹) (y/(x-c)^d):=by
 have hn:shift E d (C c) q≠0:=by
  intro hz
  apply hq
  apply support_eq_empty.mp
  rw[←shift_support (E:=E) (d:=d) (c:=C c),hz,support_zero]
 have hp:=prime_X_sub_C (C ((x-c)⁻¹))
 have hb:Polynomial.X-C (C ((x-c)⁻¹)) ∣
   (C (C (y/(x-c)^d))-warp d (C c) (C (C y))):=by
  have ha:=moved_value hx (show(C y).natDegree≤d by simp)
  rw[map_C,eval_C] at ha
  rw[dvd_iff_isRoot,IsRoot.def,eval_sub,eval_C,ha,sub_self]
 have ht:Polynomial.X-C (C ((x-c)⁻¹)) ∣
   warp 1 (C c) (Polynomial.X-C (C x)):=by
  have ha:=moved_value hx (show(Polynomial.X-C x).natDegree≤1 from
   (natDegree_X_sub_C _).le)
  rw[Polynomial.map_sub,Polynomial.map_X,map_C,eval_sub,eval_X,eval_C,sub_self,
   zero_div,map_zero] at ha
  rwa[dvd_iff_isRoot,IsRoot.def]
 refine le_trans ?_ (change_ord hp hn hb)
 apply le_ord hp hn
 intro j
 have hg:(C (C y)).natDegree≤d:=by simp
 rw[shift_taylor hf j hg]
 apply warp_power_dvd _ _ ht
 · rw[taylor_coeff]
   exact(fit_hasse hf j).eval_le hg
 exact ord_coeff (prime_X_sub_C (C x)) j
end
end
/- OrbitFlat71 -/
section
open Polynomial Finset Module ScaleProfile Koala73.Square
open scoped Polynomial Classical
variable{F:Type*} [Field F]{m p d n E e H M A:ℕ}{s S:Finset F}
  {q:Polynomial (Polynomial (Polynomial F))}{U:F[X]}{f:F→F[X]}{c:F}
theorem move_exact(h:Instance S U f s A d)(hc:c∉S):
  ∃S':Finset F, ∃U':F[X],S'.card=S.card∧U'.natDegree≤S.card ∧
   (∀x∈S,(x-c)⁻¹∈S')∧(∀x∈S,U'.eval ((x-c)⁻¹)=U.eval x/(x-c)^d) ∧
   Instance S' U' (fun z=>warp d c (f z)) s A d:=by
 let x:=fun t:F=>(t-c)⁻¹
 have hi:Function.Injective x:=by
  intro u v huv
  exact sub_left_inj.mp (inv_injective huv)
 let w:=fun t=>U.eval t/(t-c)^d
 let u:=Lagrange.interpolate S x w
 have hu (t:F) (ht:t∈S):u.eval (x t)=w t:=
  Lagrange.eval_interpolate_at_node w hi.injOn ht
 refine⟨S.image x,u,card_image_of_injective _ hi,?_,fun _ ht=>mem_image_of_mem x ht,
  hu,?_,fun z hz=>warp_deg (h.deg z hz),?_⟩
 · by_cases he:u=0
   · simp[he]
   exact((natDegree_lt_iff_degree_lt he).mpr (Lagrange.degree_interpolate_lt w hi.injOn)).le
 · intro z hz y hy he
   exact h.diff hz hy (warp_inj _ _ he)
 intro z hz
 obtain⟨T,hT,ht,ha⟩:=h.rich z hz
 refine⟨T.image x,image_mono x hT,by rwa[card_image_of_injective _ hi],?_⟩
 intro a ha'
 obtain⟨t,h₁,rfl⟩:=mem_image.mp ha'
 have htc:t≠c:=by intro he;exact hc (he ▸ hT h₁)
 rw[hu _ (hT h₁)]
 apply(eq_div_iff (pow_ne_zero d (sub_ne_zero.mpr htc))).mpr
 exact(warp_at (h.deg z hz) htc).trans (ha t h₁)
theorem charge_move{S':Finset F}{U':F[X]}
  (hc:c∉S)(he:q.natDegree=m)(hm:0< m)
  (hx:Fit q E d)(hprim:q.IsPrimitive)
  (hs:∀x∈S,(x-c)⁻¹∈S')(hu:∀x∈S,U'.eval ((x-c)⁻¹)=U.eval x/(x-c)^d)
  (hn:board m S' U' (shift E d (C c) q)≠0):
  ∑x∈S,contact q x (U.eval x)^2 ≤
   (board m S' U' (shift E d (C c) q)).content.natDegree:=by
 have hq:q≠0:=by
  intro h
  rw[h,natDegree_zero] at he
  exact hm.ne he
 have hi:Function.Injective (fun x:F=>(x-c)⁻¹):=by
  intro x y h
  exact sub_left_inj.mp (inv_injective h)
 refine charge (w:=fun x=>contact q x (U.eval x)) (shift_deg.trans he) hm hn
  hi.injOn hs hu ?_ ?_
 · intro x _
   simpa only[contact,he,mul_one] using
    ord_le (y:=C (C (U.eval x))) (u:=1) (prime_X_sub_C (C x)) hprim
 intro x h j
 have hs':=contact_shift (y:=U.eval x) (show x≠c by intro hh;exact hc (hh ▸ h)) hx hq
 apply dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_right hs' j))
 simpa only[contact,mul_one] using
  ord_coeff (P:=shift E d (C c) q) (u:=1) (y:=C (C (U.eval x/(x-c)^d)))
   (prime_X_sub_C (C ((x-c)⁻¹))) j
variable[Fintype F][CharP F p]
theorem contact_flat(hc:ScaleCap F p M n E e d)(hn:S.card≤n)
  (ht:Instance S U f s A d)(hr:Rooted q s f)
  (he:q.natDegree=m)(hm:0< m)(hM:m≤M)
  (hx:Fit q E d)(hz:∀i,narrow (q.coeff i) H)
  (hy:resultant q (derivative q) m m≠0)(hb:resultant q (fleck q) m m≠0)
  (hcard:n+4*M*E+s.card*E<Fintype.card F)(hprim:q.IsPrimitive):
  s.card*(A-d)≤priceTag M (e - ∑x∈S,contact q x (U.eval x)^2) (A-d)*H:=by
 let t:=resultant q (derivative q) m m*resultant q (fleck q) m m
 have ht':t.natDegree≤4*M*E:=by
  let v:=Size.deg F[X]
  have hq:v.lift.ok q E:=hx.limit
  have h₁:=v.res m m hq (v.der_ok hq)
  have h₂:=v.res m m hq (show v.lift.ok (fleck q) E from hx.fleck_ok.limit)
  apply le_trans (v.mul h₁ h₂)
  rw[show m*E+m*E+(m*E+m*E)=4*m*E by ring]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hM)
 have hw (z:F) (hz:z∈s):(slope q f z).natDegree≤E:=by
  have hk:Fit (specialize q z) E d:=hx.mapping (evalRingHom z)
  exact(hk.dy.eval_le (ht.deg z hz)).trans (Nat.sub_le _ _)
 obtain⟨c,hcs,hc₁,hc₂⟩:=choose_point t (s:=s) (slope q f) (mul_ne_zero hy hb)
  ht' hw (S:=S) (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn _) _) hcard)
 obtain⟨S',U',hS',hU',hs',hu',htm⟩:=move_exact ht hcs
 have hp:(speed F) (C c)=0:=by rw[speed_eq,derivative_C]
 have hv:=hx.shifting (C c)
 have hz':∀i,narrow ((shift E d (C c) q).coeff i) H:=
  (Size.deg F).shift_ok (q:=q) (E:=E) (d:=d) (c:=C c) (natDegree_C _).le hz
 dsimp only[t] at hc₁
 rw[eval_mul] at hc₁
 refine ScaleBoard.bill hc (hS'.le.trans hn) (hU'.trans hn) htm (hr.move hx ht.deg c)
  (shift_deg.trans he) hm hM hv hz' ?_ ?_
  (make_top hx (hm.trans_eq he.symm) hr ht.deg hc₂) (charge_move hcs he hm hx hprim hs' hu')
 · intro h
   apply(left_ne_zero_of_mul hc₁)
   rw[←shift_sep (c:=C c) hx,h,eval_zero]
 intro h
 apply(right_ne_zero_of_mul hc₁)
 rw[fleck,←shift_check hx hp]
 rw[fleck] at h
 rw[h,eval_zero]
end
end Koala73.Polar.ScaleBoard
end
end
section
set_option maxRecDepth 16000
section
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.ScaleProfile
open Polynomial Finset
open scoped Polynomial Classical
/- ScaleAssignMass73 -/
section
variable{F:Type*} [Field F]{ι κ:Type*}{S T:Finset ι}{J:Finset κ}
variable{x r:ι→F}{π y:κ→F[X]}{u:κ→ℕ}{P Q:(F[X])[X]}
variable{f g:F[X]}{m b d M:ℕ}
local notation "τ" => (Polynomial.X : F[X])
structure Separate(S:Finset ι) (x:ι→F) (J:Finset κ) (π:κ→F[X]):Prop where
 inj:Set.InjOn x S
 prime:∀i∈J,Prime (π i)
 pair:∀i∈J, ∀j∈J,i≠j→IsCoprime (π i) (π j)
 cross:∀i∈S, ∀j∈J,IsCoprime (τ-C (x i)) (π j)
theorem Separate.degree(h:Separate S x J π){t:ι→ℕ}{p:κ→ℕ}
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
def adjust(α:A)(P:A[X]):=
 ∑j∈P.support,C (P.coeff j*α^(P.natDegree-j))*Polynomial.X^j
theorem adjust_coeff(α:A)(P:A[X])(j:ℕ):
  (adjust α P).coeff j=P.coeff j*α^(P.natDegree-j):=by
 rw[adjust,finsetSum_coeff,sum_eq_single j]
 · rw[coeff_C_mul_X_pow,ite_eq_left rfl]
 · intro i _ hi
   rw[coeff_C_mul_X_pow,ite_eq_right (Ne.symm hi)]
 intro hj
 rw[notMem_support_iff.mp hj,zero_mul,map_zero,zero_mul,coeff_zero]
theorem adjust_degree(α:A)(P:A[X]):(adjust α P).natDegree=P.natDegree:=by
 apply le_antisymm
 · rw[natDegree_le_iff_coeff_eq_zero]
   intro j hj
   rw[adjust_coeff,coeff_eq_zero_of_natDegree_lt hj,zero_mul]
 by_cases hP:P=0
 · rw[hP,natDegree_zero]
   exact Nat.zero_le _
 apply le_natDegree_of_ne_zero
 rw[adjust_coeff,tsub_self,pow_zero,mul_one,coeff_natDegree]
 exact leadingCoeff_ne_zero.mpr hP
theorem adjust_lead(α:A)(P:A[X]):(adjust α P).leadingCoeff=P.leadingCoeff:=by
 rw[←coeff_natDegree,adjust_degree,adjust_coeff,tsub_self,pow_zero,mul_one,coeff_natDegree]
theorem adjust_ne(α:A)(hP:P≠0):adjust α P≠0:=
 leadingCoeff_ne_zero.mp (by rw[adjust_lead];exact leadingCoeff_ne_zero.mpr hP)
theorem adjust_comp(α:A)(P:A[X]):
  (adjust α P).comp (C α*Polynomial.X)=C (α^P.natDegree)*P:=by
 ext i
 rw[comp_C_mul_X_coeff,adjust_coeff,coeff_C_mul]
 by_cases hi:i≤P.natDegree
 · rw[mul_assoc,←pow_add,Nat.sub_add_cancel hi,mul_comm]
 rw[coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hi),zero_mul,zero_mul,mul_zero]
variable[IsDomain A]
theorem adjust_mul(hα:α≠0)(hP:P≠0)(hQ:Q≠0):
  adjust α (P*Q)=adjust α P*adjust α Q:=by
 apply sub_eq_zero.mp
 apply(comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero hα)).mp
 rw[sub_comp,mul_comp,adjust_comp,adjust_comp,adjust_comp,natDegree_mul hP hQ,pow_add,map_mul]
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
def grade(d:ℕ)(P:Tri):=(Bivariate.swap (Polar.scaled d P)).natDegree
theorem grade_fit(d:ℕ)(P:Tri):Fit P (grade d P) d:=weight_iff.mpr le_rfl
theorem grade_mul(hp:P≠0)(hq:Q≠0):
  grade d (P*Q)=grade d P+grade d Q:=by
 rw[grade,Polar.scaled,mul_comp,map_mul]
 exact natDegree_mul
  ((map_ne_zero_iff Bivariate.swap Bivariate.swap.injective).mpr (Polar.scaled_ne hp))
  ((map_ne_zero_iff Bivariate.swap Bivariate.swap.injective).mpr (Polar.scaled_ne hq))
theorem lift_prime(hp:Prime g):Prime (g.map C):=by
 rw[←MulEquiv.prime_iff Bivariate.swap,Bivariate.swap_map_C,prime_C_iff]
 exact hp
theorem lift_column{G:Bi}{p:ℕ}(hd:(g.map C)^p∣G)(i:ℕ):
  g^p∣(Bivariate.swap G).coeff i:=by
 have hh:=_root_.map_dvd Bivariate.swap hd
 rw[map_pow,Bivariate.swap_map_C,←map_pow] at hh
 exact(C_dvd_iff_dvd_coeff _ _).mp hh i
theorem Separate.lift_degree(h:Separate S x J π){t:ι→ℕ}{p:κ→ℕ}{G:Bi}
  (hg:G≠0)(hs:∀i∈S,(ξ-C (C (x i)))^(t i)∣G)
  (hp:∀j∈J,((π j).map C)^(p j)∣G):
  (∑i∈S,t i) + ∑j∈J,(π j).natDegree*p j≤G.natDegree:=by
 let a:=(Bivariate.swap G).natDegree
 have hn:(Bivariate.swap G).coeff a≠0:=by
  rw[show a=_ from rfl,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr ((map_ne_zero_iff _ Bivariate.swap.injective).mpr hg)
 have hh:((Bivariate.swap G).coeff a).natDegree≤G.natDegree:=by
  apply(axis_bound (q:=Bivariate.swap G)).mp
  exact le_of_eq (congrArg natDegree (Bivariate.swap.symm_apply_apply G))
 apply le_trans _ hh
 refine h.degree hn ?_ (fun j hj=>lift_column (hp j hj) a)
 intro i hi
 apply lift_column
 rw[Polynomial.map_sub,map_X,map_C]
 exact hs i hi
def siteValue(x r:ι→F)(P:Tri)(i:ι):=
 ord (ξ-C (C (x i))) (C (C (r i))) 1 P
def contactMass(J:Finset κ)(π:κ→F[X])(α β:κ→Bi)(u:κ→ℕ)(P:Tri):=
 ∑i∈J,(π i).natDegree*ord ((π i).map C) (β i) (u i) (adjust (α i) P)
end
/- ScaleAssignLead73 -/
section
theorem contactMass_mul(hp:∀j∈J,Prime (π j))
  (ha:∀j∈J, ¬ (π j).map C∣α j)(hP:P≠0)(hQ:Q≠0):
  contactMass J π α β u (P*Q)=contactMass J π α β u P+contactMass J π α β u Q:=by
 rw[contactMass,contactMass,contactMass,←sum_add_distrib]
 apply sum_congr rfl
 intro j hj
 have hx:α j≠0:=by
  intro hz
  apply ha j hj
  rw[hz]
  exact dvd_zero _
 rw[adjust_mul hx hP hQ,ord_mul (lift_prime (hp j hj)) (adjust_ne _ hP) (adjust_ne _ hQ),
  Nat.mul_add]
theorem contactMass_ge(hp:∀j∈J,Prime (π j))(hn:Q≠0)
  (hc:∀j∈J, ∀i,(π j).map C^(M*u j-i*u j) ∣
   (taylor (β j) (adjust (α j) Q)).coeff i):
  (∑j∈J,(π j).natDegree*u j)*M≤contactMass J π α β u Q:=by
 rw[contactMass,sum_mul]
 apply sum_le_sum
 intro j hj
 rw[mul_assoc,mul_comm (u j)]
 exact Nat.mul_le_mul_left _ (le_ord (lift_prime (hp j hj)) (adjust_ne _ hn) (hc j hj))
theorem Separate.lift_cost(h:Separate S x J π)
  (hπ:(∑j∈J,(π j).natDegree*u j)=2*b)(hP:P≠0):
  contactMass J π α β u P+P.natDegree*d+(∑i∈S,(siteValue x r P i-P.natDegree)) ≤
   grade (d+2*b) P:=by
 let p:=fun j=>ord ((π j).map C) (β j) (u j) (adjust (α j) P)-P.natDegree*u j
 have hl:(∑i∈S,(siteValue x r P i-P.natDegree)) +
   (∑j∈J,(π j).natDegree*p j)≤P.leadingCoeff.natDegree:=by
  apply h.lift_degree (leadingCoeff_ne_zero.mpr hP)
  · intro i _
    simpa only[siteValue,mul_one] using
     ord_lead (π:=ξ-C (C (x i))) (y:=C (C (r i))) (P:=P) (u:=1) (prime_X_sub_C _)
  intro j hj
  simpa only[adjust_lead,adjust_degree,p] using ord_lead (P:=adjust (α j) P)
   (y:=β j) (u:=u j) (lift_prime (h.prime j hj))
 have hp:contactMass J π α β u P≤(∑j∈J,(π j).natDegree*p j)+P.natDegree*(2*b):=by
  rw[←hπ,mul_sum,contactMass,←sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw[mul_left_comm P.natDegree,←mul_add]
  exact Nat.mul_le_mul_left _ (by unfold p;omega)
 have hw:=grade_fit (d+2*b) P P.natDegree
  (by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr hP)
 rw[coeff_natDegree,mul_add] at hw
 omega
end
/- ScaleAssignRead73 -/
section
theorem ord_image{A B:Type*} [CommRing A][IsDomain A][CommRing B]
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
theorem adjust_value(P:Tri)(B:Bi)(z:F)(f:F[X]):
  (specialize (adjust B P) z).eval (B.map (evalRingHom z)*f) =
   B.map (evalRingHom z)^P.natDegree*(specialize P z).eval f:=by
 have hh:=congrArg (fun G:Tri=>(specialize G z).eval f) (adjust_comp B P)
 simpa only[specialize,Polynomial.map_comp,Polynomial.map_mul,map_X,map_C,
  eval_comp,eval_mul,eval_C,eval_X,map_pow,Polynomial.map_pow,eval_pow,coe_mapRingHom] using hh
theorem pin_value{A B:Bi}{e:ℕ}
  (hi:IsCoprime g (A.map (evalRingHom z)))
  (hr:g^e∣A.map (evalRingHom z)*f-B.map (evalRingHom z)):
  g^ord (g.map C) B e (adjust A P)∣(specialize P z).eval f:=by
 apply(show IsCoprime (g^ord (g.map C) B e (adjust A P))
  (A.map (evalRingHom z)^P.natDegree) from hi.pow).dvd_of_dvd_mul_left
 rw[←adjust_value]
 have h:=ord_image (mapRingHom (evalRingHom z)) (D:=g.map C) (y:=B) (adjust A P)
  (n:=e) (c:=A.map (evalRingHom z)*f) (by rwa[coe_mapRingHom,fixed_desc])
 rw[coe_mapRingHom,fixed_desc] at h
 exact h
end
/- ScaleAssignTri73 -/
section
theorem Separate.clean(h:Separate S x J π)
  (hi:∀j∈J,IsCoprime (π j) ((α j).map (evalRingHom z))):
  ∀j∈J, ¬ (π j).map C∣α j:=by
 intro j hj hd
 have ht:=_root_.map_dvd (mapRingHom (evalRingHom z)) hd
 rw[coe_mapRingHom,fixed_desc] at ht
 exact(h.prime j hj).irreducible.coprime_iff_not_dvd.mp (hi j hj) ht
end
end
end Koala73.Polar.ScaleProfile
/- Complement71 -/
section
namespace Koala73.Polar.ScaleBoard
open Polynomial Finset ScaleProfile
open scoped Polynomial Classical
variable{F:Type*} [Field F]{m E d:ℕ}{S:Finset F}{U:F[X]}
variable{q r T:Polynomial (Polynomial (Polynomial F))}
local notation "ξ" => (Polynomial.X : (F[X])[X])
theorem complement(h:T=q*r)(hn:T≠0)(ht:Fit T E d)
  (ho:∀x∈S,m≤contact T x (U.eval x)):
  ∃W,Fit q W d∧W+r.natDegree*d +
   (∑x∈S,(m-r.natDegree-contact q x (U.eval x)))≤E:=by
 subst T
 have hq:=left_ne_zero_of_mul hn
 have hr:=right_ne_zero_of_mul hn
 let w (x:F):=m-r.natDegree-contact q x (U.eval x)
 have hd:(∏x∈S,(ξ-C (C x))^(w x))∣r.leadingCoeff:=by
  apply Finset.prod_dvd_of_coprime
  · intro x _ y _ hxy
    exact(coprime hxy).pow
  intro x hx
  have hh:=ho x hx
  unfold contact at hh
  rw[ord_mul (prime_X_sub_C (C x)) hq hr] at hh
  apply dvd_trans _ (ord_lead (P:=r) (y:=C (C (U.eval x))) (u:=1)
   (prime_X_sub_C (C x)))
  apply pow_dvd_pow
  unfold w contact
  rw[mul_one]
  omega
 have hl:=natDegree_le_of_dvd hd (leadingCoeff_ne_zero.mpr hr)
 rw[natDegree_prod _ _ (fun _ _=>pow_ne_zero _ (X_sub_C_ne_zero _))] at hl
 simp only[natDegree_pow,natDegree_X_sub_C,mul_one] at hl
 have hw:=grade_fit d r r.natDegree (by
  rw[coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr hr)
 rw[coeff_natDegree] at hw
 have hb:ScaleProfile.grade d (q*r)≤E:=weight_iff.mp ht
 rw[grade_mul hq hr] at hb
 refine⟨ScaleProfile.grade d q,grade_fit d q,?_⟩
 change ScaleProfile.grade d q+r.natDegree*d+(∑x∈S,w x)≤E
 omega
end Koala73.Polar.ScaleBoard
end
end
end
/- FairCost71 -/
section
set_option maxHeartbeats 800000
noncomputable section
namespace Koala73.Polar.ScaleBoard
open Finset
theorem site_floor{k a v:ℕ}(hv:v≤k):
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
 have hv:=sum_le_sum (s:=S) (fun x hx=>site_floor (a:=m-j) (hl x hx))
 rw[sum_const,smul_eq_mul,sum_add_distrib, ←Finset.mul_sum] at hv
 have hw:W+(∑x∈S,(m-j-v x))≤E-j*d:=by omega
 have hh:=Nat.mul_le_mul_left (2*k) hw
 rw[Nat.mul_add] at hh
 rw[show k*(S.card+W)+k*W=k*S.card+2*k*W by ring]
 omega
variable{F:Type*} [Field F]{p M n E e d k W:ℕ}
theorem cap_factor[Fintype F](hc:ScaleCap F p M n E e d)(hw:W≤E)
  (hk:k≤M)(hd:k*d≤W):
  ScaleCap F p k n W (k*(n+W)+k*W-k*k*d) d:=by
 have h₁:=scale_bridge hc.bound hc.expr hk
 have h₂:k*(n+W)+k*W≤k*(n+E)+k*E:=by gcongr
 have he:k*(n+W)+k*W-k*k*d≤e:=by omega
 refine⟨hk.trans_lt hc.fac, ?_, ?_,he.trans_lt hc.characteristic, ?_⟩
 · rw[mul_assoc];omega
 · omega
 · exact(Nat.mul_le_mul he (Nat.mul_le_mul_left 2 hk)).trans_lt hc.large
end Koala73.Polar.ScaleBoard
end
end
end
/- QuotaTable71 -/
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Quota71
open Finset
def loss(k t:ℕ):ℕ:=(min k t)^2+2*k*(t-k)
def Quota(M m n E d q:ℕ):Prop:=
 ∀k j:ℕ,1≤k→k+j≤M →
  k*(k*n+2*k*(E-j*d)-k*k*d-n*loss k (m-j))≤q
structure Profile(p N L n b A d m s M E H e q:ℕ):Prop where
 available:fastSpace M E d H n m b s 1 b p
 adequate:E≤ m*A+(s*b+s*b)
 live:0<E
 degree:M<p
 bound:2*M*d≤n+2*E
 expression:M*(n+E)+M*E≤e+M*M*d
 char:e<p
 field:e*(2*M)<N
 sites:n+4*M*E+L*E<N
 quota:Quota M m n E d q
 flat:M*e≤p*q
 tight:(4*q+(4*M+1)*(A-d))*H+M*(A-d)<L*(A-d)
def scan(u q:ℕ):Bool:=
 (List.range 36).all fun k=>(List.range (36-k)).all fun j=>
  decide (k*(k*262144+2*k*(24*178469+70*u-j*(131071+u))
   - k*k*(131071+u)-262144*loss k (24-j))≤q)
theorem of_scan{u q:ℕ}(h:scan u q=true):
  Quota 35 24 262144 (24*178469+70*u) (131071+u) q:=by
 intro k j _ hkj
 have h₁:=List.all_eq_true.mp h k (List.mem_range.mpr (by omega))
 exact of_decide_eq_true (List.all_eq_true.mp h₁ j (List.mem_range.mpr (by omega)))
theorem first:Quota 35 24 262144 (24*178469+70*11498) (131071+11498) 1441875968:=
 of_scan Kq
theorem middle:Quota 35 24 262144 (24*178469+70*11525) (131071+11525) 1444696064:=
 of_scan Kq
theorem last:Quota 35 24 262144 (24*178469+70*12245) (131071+12245) 1519898624:=
 of_scan Kq
theorem below{u q b a:ℕ}(hl:11498≤b+a)(hu:b+a≤u)(hu':u≤12245)
  (hc:Quota 35 24 262144 (24*178469+70*u) (131071+u) q):
  Quota 35 24 262144 (24*178469+70*b) (131071+b-a) q:=by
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
end Koala73.Polar.Quota71
end
end
/- FairPrime71 -/
section
set_option maxHeartbeats 1100000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.ScaleBoard
open Polynomial Finset Koala73.Square
open scoped Polynomial Classical
variable{F:Type*} [Field F]
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
variable{M n E e p A d H k m h j W B L:ℕ}
variable{S s:Finset F}{U:F[X]}{f:F→F[X]}{q b r:Polynomial (Polynomial (Polynomial F))}
variable[Fintype F][CharP F p][Fact p.Prime]
theorem fee_prime(hc:ScaleCap F p M S.card E e d)
  (hs:S.card+4*M*E+L*E<Fintype.card F)(hb:M*e≤p*B)
  (hq:Quota71.Quota M m S.card E d B)
  (hn:q*r≠0)(hm:(q*r).natDegree≤M)(hw:Fit (q*r) E d)
  (ho:∀x∈S,m≤contact (q*r) x (U.eval x))
  (hi:Irreducible q)(hy:0<q.natDegree)(hz:0<highZ q):
  Fee A d (tollRate M B (A-d)) L S U q:=by
 rw[natDegree_mul hi.ne_zero (right_ne_zero_of_mul hn)] at hm
 have hk:q.natDegree≤M:=by omega
 intro t g ht hr hL
 by_cases hflat:fleck q=0
 · exact fee_fleck hc le_rfl hs hb hi.ne_zero hk (hw.factor hn (dvd_mul_right _ _)) hz hflat
    ht hr hL
 obtain⟨W,hfit,hprice⟩:=complement rfl hn hw ho
 have hw':W≤E:=by omega
 have hd:q.natDegree*d≤W:=
  (Nat.le_add_left _ _).trans (hfit _ (mt leadingCoeff_eq_zero.mp hi.ne_zero))
 have hp:=cap_factor hc hw' hk hd
 have hprim:=hi.isPrimitive hy.ne'
 let v:=fun x=>contact q x (U.eval x)
 have hl (x:F) (_:x∈S):v x≤q.natDegree:=by
  simpa only[v,contact,mul_one] using
   ScaleProfile.ord_le (y:=C (C (U.eval x))) (u:=1) (prime_X_sub_C (C x)) hprim
 have he:=(Nat.mul_le_mul_left q.natDegree (effective v hl hprice)).trans
  (hq q.natDegree r.natDegree hy hm)
 have hcard:S.card+4*q.natDegree*W+t.card*W<Fintype.card F:=by
  apply lt_of_le_of_lt _ hs
  gcongr
 have hx:=contact_flat hp le_rfl ht hr rfl hy le_rfl hfit (highZ_le.mp le_rfl)
  (test_y hi hy hp.fac) (test_z hi hy hflat) hcard hprim
 exact hx.trans ((Nat.mul_le_mul_right _ (price_small hk he)).trans (Nat.le_add_right _ _))
end Koala73.Polar.ScaleBoard
end
end
/- ScaleAssignSource73 -/
section
set_option maxRecDepth 16000
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.ScaleProfile
open Polynomial Finset
open scoped Polynomial Classical
open Koala73.Square
variable{F:Type*} [Field F]{ι κ:Type*}{S T:Finset ι}{J:Finset κ}
variable{x r:ι→F}{π:κ→F[X]}{α β:κ→(F[X])[X]}{u:κ→ℕ}
variable{P Q:Polynomial (Polynomial (Polynomial F))}{z:F}
variable{f g:F[X]}{m b d M:ℕ}
local notation "τ" => (Polynomial.X : F[X])
local notation "ξ" => (Polynomial.X : (F[X])[X])
local notation "Bi" => Polynomial (Polynomial F)
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
variable{E H w:ℕ}{v:Source F M E d H}{A B:Bi}
theorem bend_eq(v:Source F M E d H)(A:Bi):
  bend v A=C (A^(M-(relation v).natDegree))*adjust A (relation v):=by
 have hm:=(relation_small (v:=v)).1
 ext i:2
 rw[coeff_C_mul,adjust_coeff]
 have hh:(bend v A).coeff i=(relation v).coeff i*A^(M-i):=by
  by_cases hi:i<M+1
  · rw[bend,relation,ofFn_coeff_eq_val_of_lt _ hi,ofFn_coeff_eq_val_of_lt _ hi]
  rw[bend,relation,ofFn_coeff_eq_zero_of_ge _ (not_lt.mp hi),
   ofFn_coeff_eq_zero_of_ge _ (not_lt.mp hi),zero_mul]
 rw[hh]
 by_cases hi:i≤(relation v).natDegree
 · rw[mul_left_comm,←pow_add,show M-(relation v).natDegree+((relation v).natDegree-i)=M-i by omega]
 rw[coeff_eq_zero_of_natDegree_lt (not_le.mp hi),zero_mul,zero_mul,mul_zero]
theorem mark_eq(v:Source F M E d H)(A B:Bi)(i:ℕ):
  mark v A B i=A^(M-(relation v).natDegree)*(taylor B (adjust A (relation v))).coeff i:=by
 rw[mark,bend_eq,taylor_mul,taylor_C,coeff_C_mul]
theorem pin_of_marks{p D:F[X]}{t:ℕ}{v:Source F M E d H}{a c:Bi}(hp:Prime p)
  (ha:¬ p.map (C:F →+* F[X])∣a)
  (hd:p^t∣D)(hh:∀i:ℕ,i<M→(D^(M-i)).map (C:F →+* F[X])∣mark v a c i)(i:ℕ):
  (p.map (C:F →+* F[X]))^(M*t-i*t)∣(taylor c (adjust a (relation v))).coeff i:=by
 rw[←Nat.sub_mul]
 by_cases hi:i<M
 · have h:=_root_.map_dvd (mapRingHom (C (R:=F))) (pow_dvd_pow_of_dvd hd (M-i))
   rw[coe_mapRingHom,←pow_mul,mul_comm t,Polynomial.map_pow] at h
   have h':=h.trans (hh i hi)
   rw[mark_eq] at h'
   exact(lift_prime hp).pow_dvd_of_dvd_mul_left _ (fun hx=>ha ((lift_prime hp).dvd_of_dvd_pow hx)) h'
 rw[Nat.sub_eq_zero_of_le (not_lt.mp hi),zero_mul,pow_zero]
 exact one_dvd _
theorem shift_coeff{R:Type*} [CommRing R][IsDomain R][UniqueFactorizationMonoid R]
  {D a c:R}{G:R[X]}(hd:Prime D)(hg:G≠0)(hc:D∣c-a)
  (hh:∀i,D^(m-i)∣(taylor a G).coeff i)(j:ℕ):
  D^(m-j)∣(taylor c G).coeff j:=by
 obtain⟨L,hL⟩:=hc
 have hu:m≤ord D a 1 G:=le_ord hd hg (by simpa only[mul_one] using hh)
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
theorem slots_coeff{S:Finset F}{U:F[X]}(hn:v≠0)
  (hs:slots S U M E d H m v=0)(x:F)(hx:x∈S)(j:ℕ):
  (ξ-C (C x))^(m-j)∣(taylor (C (C (U.eval x))) (relation v)).coeff j:=by
 have hc:τ-C x∣C (U.eval x)-U:=by
  rw[dvd_iff_isRoot,IsRoot.def,eval_sub,eval_C,sub_self]
 have hu:=_root_.map_dvd (mapRingHom (C (R:=F))) hc
 rw[coe_mapRingHom,Polynomial.map_sub,map_X,map_C,Polynomial.map_sub,map_C] at hu
 apply shift_coeff (prime_X_sub_C _) (relation_ne hn) hu _ j
 intro i
 by_cases hi:i< m
 · have hd:τ-C x∣nodes S:=dvd_prod_of_mem (fun i=>τ-C i) hx
   have hd':=_root_.map_dvd (mapRingHom (C (R:=F))) (pow_dvd_pow_of_dvd hd (m-i))
   rw[coe_mapRingHom,Polynomial.map_pow,Polynomial.map_sub,map_X,map_C] at hd'
   have hh:=hd'.trans (read_block (nodes_ne S) (show narrow (1:Bi) 0 from
    (Size.deg F).lift.one) (constant_height U) hs hi)
   have he:bend v 1=relation v:=by
    ext t:2
    rw[bend_eq,coeff_C_mul,adjust_coeff,one_pow,one_pow,mul_one,one_mul]
   rwa[mark,he] at hh
 rw[Nat.sub_eq_zero_of_le (not_lt.mp hi),pow_zero]
 exact one_dvd _
end Koala73.Polar.ScaleProfile
end
end
/- FairGenerate71 -/
section
set_option maxHeartbeats 1100000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.ScaleBoard
open Polynomial Finset Koala73.Square
open scoped Polynomial Classical
variable{F:Type*} [Field F]
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
variable{M n E e p A d H k m h j W B L:ℕ}
variable{S s:Finset F}{U:F[X]}{f:F→F[X]}{q b r:Polynomial (Polynomial (Polynomial F))}
variable{P Q:Post F}{l w w':ℕ}{t:Finset F}{g:F→F[X]}
theorem generate_contacts(ht:Instance S U g t A d)(hp:Works P w S t g)
  (hq:Works Q w' S t g)(hc:IsCoprime P.D Q.D)
  (hF:Fast P.D P.α P.β w)(hG:Fast Q.D Q.α Q.β w')
  (h:fastSpace M E d H S.card m P.D.natDegree l w Q.D.natDegree w')
  (he:E≤ m*A+(l*P.D.natDegree+l*Q.D.natDegree))(he':0<E):
  ∃q:Aj,q≠0∧q.natDegree≤M∧Fit q E d ∧
   (∀i,narrow (q.coeff i) H)∧(∀x∈S,m≤contact q x (U.eval x))∧Rooted q t g:=by
 obtain⟨v,hv,h₁,h₂,h₃⟩:=kernel_fast h U
 obtain⟨hM,hf,hh⟩:=relation_small (v:=v)
 refine⟨relation v,relation_ne hv,hM,fun i hi=>
  (hf i hi).trans (Nat.sub_le _ _),hh,?_,?_⟩
 · intro x hx
   unfold contact
   apply ScaleProfile.le_ord (prime_X_sub_C _) (relation_ne hv)
   intro j
   rw[mul_one]
   exact ScaleProfile.slots_coeff hv h₁ x hx j
 intro z hz
 obtain⟨T,hs,hA,hu⟩:=ht.rich z hz
 have hd:=forces_fast hp hq hc hF hG hz hs hu h₁ h₂ h₃
 have hw:Fit (specialize (relation v) z) (E-1) d:=hf.mapping (evalRingHom z)
 have hj:=hw.eval_le (ht.deg z hz)
 by_contra hn
 have hk:=(natDegree_le_of_dvd hd hn).trans hj
 rw[natDegree_mul (pow_ne_zero _ (nodes_ne T))
   (mul_ne_zero (pow_ne_zero _ hp.nonzero) (pow_ne_zero _ hq.nonzero)),
  natDegree_mul (pow_ne_zero _ hp.nonzero) (pow_ne_zero _ hq.nonzero),
  natDegree_pow,nodes_deg,natDegree_pow,natDegree_pow] at hk
 have:=Nat.mul_le_mul_left m hA
 omega
end Koala73.Polar.ScaleBoard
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
namespace Koala73.Polar.ScaleProfile
open Polynomial Finset
open scoped Polynomial Classical
section
open UniqueFactorizationMonoid
variable{F:Type*} [Field F]{S T t:Finset F}
variable{U D:F[X]}{P Q:Post F}{z:F}{g:F→F[X]}
variable{m b d M E H w w' A:ℕ}
local notation "τ" => (Polynomial.X : F[X])
local notation "ξ" => (Polynomial.X : (F[X])[X])
local notation "Bi" => Polynomial (Polynomial F)
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
def poles(D:F[X]):=(normalizedFactors D).toFinset
def depth(D:F[X])(p:F[X]):=(normalizedFactors D).count p
def side(P Q:Post F)(p:F[X]):=if p∣P.D then P else Q
theorem poles_sep(hD:D≠0)(hc:IsCoprime D (nodes S)):
  Separate S id (poles D) id:=by
 have hx (p:F[X]) (hp:p∈poles D):p∈normalizedFactors D:=Multiset.mem_toFinset.mp hp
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
theorem packed(hD:D≠0):
  Associated (∏p∈poles D,p^depth D p) D:=by
 rw[poles]
 unfold depth
 rw[←Finset.prod_multiset_count]
 exact prod_normalizedFactors hD
theorem depth_sum(hD:D≠0):
  ∑p∈poles D,p.natDegree*depth D p=D.natDegree:=by
 have h:=(packed hD)
 have ht:(∏p∈poles D,p^depth D p).natDegree=D.natDegree:=
  le_antisymm (natDegree_le_of_dvd h.dvd hD)
   (natDegree_le_of_dvd h.symm.dvd (h.ne_zero_iff.mpr hD))
 rw[natDegree_prod _ _ (prod_ne_zero_iff.mp (h.ne_zero_iff.mpr hD))] at ht
 simpa only[natDegree_pow,Nat.mul_comm] using ht
theorem depth_dvd{p:F[X]}(hD:D≠0)(hp:p∈poles D):
  p^depth D p∣D:=
 dvd_trans (dvd_prod_of_mem (fun j=>j^depth D j) hp) (packed hD).dvd
theorem side_dvd(hP:P.D≠0)(hQ:Q.D≠0)(h:IsCoprime P.D Q.D)
  {p:F[X]}(hp:p∈poles (P.D*Q.D)):
  p^depth (P.D*Q.D) p∣(side P Q p).D:=by
 have ht:=depth_dvd (mul_ne_zero hP hQ) hp
 have hx:Prime p:=prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp)
 unfold side
 split
 next hl=>exact(h.of_isCoprime_of_dvd_left hl).pow_left.dvd_of_dvd_mul_right ht
 next hr=>exact(hx.irreducible.coprime_iff_not_dvd.mpr hr).pow_left.dvd_of_dvd_mul_left ht
end
/- ScaleAssignPair73 -/
section
open Koala73.Square
variable{F:Type*} [Field F]{S T t:Finset F}
variable{U D:F[X]}{P Q:Post F}{z:F}{g:F→F[X]}
variable{m b d M E H w w' A:ℕ}
local notation "τ" => (Polynomial.X : F[X])
local notation "ξ" => (Polynomial.X : (F[X])[X])
local notation "Bi" => Polynomial (Polynomial F)
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
def mass(P Q:Post F)(R:Tri):=
 contactMass (poles (P.D*Q.D)) id (fun j=>(side P Q j).α) (fun j=>(side P Q j).β)
  (depth (P.D*Q.D)) R
variable{v:Source F M E (d+2*b) H}
end
end Koala73.Polar.ScaleProfile
end
end
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Pin71
open Finset Polynomial
open scoped Polynomial Classical
/- PinRead71 -/
section
variable{F:Type*} [Field F]{s:Finset F}{q:ℕ}
local notation "τ" => (Polynomial.X : F[X])
def key(s:Finset F)(z:ℕ)(i:F):=(Lagrange.basis s id i).coeff z
theorem key_apply(hq:q<s.card)(z:ℕ):
  (τ^q).coeff z= ∑i∈s,i^q*key s z i:=by
 have h:(τ^q).degree<s.card:=degree_le_natDegree.trans_lt (by
  rw[natDegree_X_pow]
  exact_mod_cast hq)
 have e:=congrArg (fun g:Polynomial F=>g.coeff z)
  (Lagrange.eq_interpolate (v:=id) (Set.injOn_id _) h)
 rw[Lagrange.interpolate_apply,finsetSum_coeff] at e
 simpa only[eval_pow,eval_X,coeff_C_mul,id_eq,key] using e
theorem decode_coeff(D:Polynomial (Polynomial F))(hd:D.natDegree<s.card)(z:ℕ):
  D.coeff z= ∑i∈s,eval (C i) D*C (key s z i):=by
 simp_rw [eval_eq_sum_range' hd,sum_mul]
 rw[sum_comm]
 conv_lhs=>rw[D.as_sum_range_C_mul_X_pow' hd,finsetSum_coeff]
 refine sum_congr rfl fun j hj=> ?_
 rw[coeff_C_mul,coeff_X_pow]
 simp_rw [mul_assoc,←map_pow,←map_mul]
 rw[←mul_sum,←map_sum,←key_apply (mem_range.mp hj),coeff_X_pow]
 split<;>simp
theorem interpolate_dvd{D:Polynomial (Polynomial F)}{p:F[X]}
  (hd:D.natDegree<s.card)
  (h:∀b∈s,p∣eval (C b) D)(z:ℕ):p∣D.coeff z:=by
 rw[decode_coeff D hd]
 exact dvd_sum fun j hj=>dvd_mul_of_dvd_left (h j hj) _
open ScaleProfile
variable{A B:Polynomial (Polynomial F)}{u:ℕ}
variable{P:Polynomial (Polynomial (Polynomial F))}{z:F}{f π:F[X]}
theorem pin_coeff(hn:π≠0)(hi:IsCoprime π (A.map (evalRingHom z)))
  (hr:π^u∣A.map (evalRingHom z)*f-B.map (evalRingHom z))
  (hk:P.natDegree<s.card)(j:ℕ):
  π^(ord (π.map C) B u (adjust A P)-j*u)∣(taylor f (specialize P z)).coeff j:=by
 let D:=(taylor f (specialize P z)).comp (C (π^u)*Polynomial.X)
 let v:=ord (π.map C) B u (adjust A P)
 have hd:D.natDegree<s.card:=by
  unfold D
  rw[natDegree_comp,natDegree_taylor,natDegree_C_mul (pow_ne_zero u hn),natDegree_X,mul_one]
  exact natDegree_map_le.trans_lt hk
 have h (c:F) (_:c∈s):π^v∣eval (C c) D:=by
  unfold D
  rw[eval_comp,eval_mul,eval_C,eval_X,taylor_eval]
  apply pin_value hi
  rw[mul_add,add_sub_assoc]
  exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) hr
 have hh:=interpolate_dvd hd h j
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
def rowStart(k v u:ℕ)(j:Fin (k+k)):ℕ:=
 j.addCases (fun l:Fin k=>v+l.val*u) (fun l:Fin k=>v+l.val*u)
def rowLoss(k u:ℕ)(j:Fin (k+k)):ℕ:=
 j.addCases (fun _:Fin k=>u) (fun _:Fin k=>0)
def expRow(v u:ℕ)(σ:Equiv.Perm (Fin (k+k)))(j:Fin (k+k)):ℕ:=
 rowStart k v u j-((σ j).val*u+rowLoss k u j)
theorem signed_sum(v u:ℕ)(σ:Equiv.Perm (Fin (k+k))):
  2*k*v-k*(k+1)*u≤ ∑j,expRow v u σ j:=by
 have hh: ∑j,rowStart k v u j ≤
   ∑j,(expRow v u σ j+((σ j).val*u+rowLoss k u j)):=
  sum_le_sum fun _ _=>by unfold expRow;omega
 rw[sum_add_distrib,sum_add_distrib,Equiv.sum_comp σ (fun j=>j.val*u),
  Fin.sum_univ_add (fun j:Fin (k+k)=>j.val*u),
  Fin.sum_univ_add (rowStart k v u),Fin.sum_univ_add (rowLoss k u)] at hh
 simp only[rowStart,rowLoss,Fin.addCases_left,Fin.addCases_right,Fin.val_natAdd,
  Fin.val_castAdd,Nat.add_mul,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
  smul_eq_mul] at hh
 apply Nat.sub_le_iff_le_add.mpr
 linarith only[hh]
theorem entry_power
  (hp:∀i,π^(v-i*u)∣P.coeff i)
  (hq:∀i,π^(v-u-i*u)∣Q.coeff i)
  (σ:Equiv.Perm (Fin (k+k)))(j:Fin (k+k)):
  π^(expRow v u σ j)∣P.sylvester Q k k (σ j) j:=by
 induction j using Fin.addCases with
 | left l=>
  simp only[sylvester,Matrix.of_apply,Fin.addCases_left,Set.mem_Icc,
   expRow,rowStart,rowLoss]
  split
  next h=>
   refine dvd_trans (pow_dvd_pow π ?_) (hq _)
   have:=Nat.mul_le_mul_right u h.1
   rw[Nat.sub_mul]
   omega
  exact dvd_zero _
 | right l=>
  simp only[sylvester,Matrix.of_apply,Fin.addCases_right,Set.mem_Icc,
   expRow,rowStart,rowLoss]
  split
  next h=>
   refine dvd_trans (pow_dvd_pow π ?_) (hp _)
   have:=Nat.mul_le_mul_right u h.1
   rw[Nat.sub_mul]
   omega
  exact dvd_zero _
theorem weighted_resultant
  (hp:∀i,π^(v-i*u)∣P.coeff i)
  (hq:∀i,π^(v-u-i*u)∣Q.coeff i)(k:ℕ):
  π^(2*k*v-k*(k+1)*u)∣resultant P Q k k:=by
 rw[resultant,Matrix.det_apply]
 apply dvd_sum
 intro σ _
 have hd: ∏j,π^(expRow v u σ j)∣ ∏j,P.sylvester Q k k (σ j) j:=
  prod_dvd_prod_of_dvd _ _ fun j _=>entry_power hp hq σ j
 rw[prod_pow_eq_pow_sum] at hd
 have hu:=(pow_dvd_pow π (signed_sum v u σ)).trans hd
 rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hh | hh<;>simpa[hh] using hu
end
/- PinSeed71 -/
section
open ScaleBoard
variable{A:Type*} [CommRing A]{π U l:A[X]}{y:A[X]}
  {q:Polynomial (Polynomial A)}{t m u:ℕ}
theorem translated(q:Polynomial (Polynomial A))(y:A[X]):
  byCoeff (speed A) (taylor y q) =
   taylor y (byCoeff (speed A) q)+taylor y (derivative q)*C (speed A y):=by
 let:Differential A[X]:=⟨speed A⟩
 have hc (b:A[X]):byCoeff (speed A) (C b)=C (speed A b):=
  Differential.mapCoeffs_C b
 have hx:byCoeff (speed A) Polynomial.X=0:=Differential.mapCoeffs_X
 have he:=rule (e:=byCoeff (speed A)) (d:=speed A) hc q (Polynomial.X+C y)
 rw[map_add,hx,hc,zero_add] at he
 simp only[taylor_apply]
 simpa only[algebraMap_eq,eval_map,comp] using he
theorem y_contact(hp:∀i,π^(t-i*u)∣(taylor y q).coeff i)(j:ℕ):
  π^(t-u-j*u)∣(taylor y (derivative q)).coeff j:=by
 have he:taylor y (derivative q)=derivative (taylor y q):=by
  rw[taylor_apply,taylor_apply,Polynomial.derivative_comp,derivative_add,derivative_X,
   derivative_C,add_zero,one_mul]
 rw[he,coeff_derivative]
 refine dvd_mul_of_dvd_left ((pow_dvd_pow π ?_).trans (hp (j+1))) _
 rw[Nat.succ_mul]
 omega
theorem x_contact(hu:0<u)(hp:∀i,π^(t-i*u)∣(taylor y q).coeff i)(j:ℕ):
  π^(t-u-j*u)∣(taylor y (byCoeff (speed A) q)).coeff j:=by
 rw[eq_sub_iff_add_eq.mpr (translated q y).symm,coeff_sub,byCoeff_at,speed_eq,coeff_mul_C]
 exact dvd_sub ((pow_dvd_pow π (by omega:t-u-j*u≤t-j*u-1)).trans
  (pow_sub_one_dvd_derivative_of_pow_dvd (hp j))) (dvd_mul_of_dvd_left (y_contact hp j) _)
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
theorem lifted{B:Type*} [CommRing B]{p:B[X]}{v b:B}(j:ℕ)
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
 exact dvd_add (dvd_add (lifted j (ha j)) (dvd_mul_of_dvd_left (lifted j (hb j)) _))
  (dvd_mul_of_dvd_left (lifted j (hc j)) _)
theorem local_charge[IsDomain A](he:q.natDegree=m)(hm:0< m)(hu:0<u)
  (hp:∀i,π^(t-i*u)∣(taylor y q).coeff i):
  C (π^(2*m*t-m*(m+1)*u))∣seed m l U q:=by
 have hd:=natDegree_derivative_le q
 rw[he] at hd
 have he':=(natDegree_map_eq_of_injective C_injective q).trans he
 have hc:(cubic ((Polynomial.X-C U)*derivative q) (C l*byCoeff (speed A) q)
   (C l*derivative q) 0).natDegree≤ m:=by
  apply cubic_le
  · apply natDegree_mul_le.trans
    rw[natDegree_X_sub_C]
    omega
  · exact(natDegree_C_mul_le ..).trans ((byCoeff_le _ _).trans_eq he)
  · exact(natDegree_C_mul_le ..).trans (hd.trans (Nat.sub_le ..))
  simp
 rw[seed,probe,output,←Tangent.shift he' hc (C y),map_pow]
 exact weighted_resultant (fun j=>lifted j (hp j))
  (rows (target (y_contact hp)) (restore (x_contact hu hp)) (restore (y_contact hp))) m
end
end Koala73.Polar.Pin71
end
end
/- PinWarp71 -/
section
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Pin71
open Polynomial ScaleBoard
open scoped Polynomial Classical
variable{F:Type*} [Field F]{q:Polynomial (Polynomial F)}{c:F}
  {E d s:ℕ}{f π τ:F[X]}
theorem warp_dvd_power(hn:π≠0)(hf:f.natDegree≤E)(hh:π^s∣f):
  (warp π.natDegree c π)^s∣warp E c f:=by
 by_cases hz:f=0
 · rw[hz,warp_zero]
   exact dvd_zero _
 obtain⟨g,hg⟩:=hh
 have hgn:g≠0:=right_ne_zero_of_mul (hg ▸ hz)
 rw[hg,natDegree_mul (pow_ne_zero s hn) hgn,natDegree_pow] at hf
 have hx:=warp_mul (c:=c) (f:=π^s) (E:=s*π.natDegree)
  (by rw[natDegree_pow]) (show g.natDegree≤E-s*π.natDegree by omega)
 rw[Nat.add_sub_of_le (by omega:s*π.natDegree≤E),warp_pow le_rfl] at hx
 rw[hg,hx]
 exact dvd_mul_right _ _
theorem warp_contact(hn:π≠0)(hq:Fit q E d)(hf:f.natDegree≤d)
  (i:ℕ)(hh:π^s∣(taylor f q).coeff i):
  (warp π.natDegree c π)^s∣(taylor (warp d c f) (shift E d c q)).coeff i:=by
 rw[shift_taylor hq i hf]
 apply warp_dvd_power hn _ hh
 rw[taylor_coeff]
 exact(fit_hasse hq i).eval_le hf
theorem warp_top(hc:eval c π≠0):
  (warp π.natDegree c π).natDegree=π.natDegree:=by
 refine le_antisymm (warp_deg le_rfl) ?_
 apply le_natDegree_of_ne_zero
 rwa[warp_lead]
theorem warp_origin(hπ:π≠0)(c:F):
  IsCoprime (warp π.natDegree c π) (Polynomial.X:F[X]):=by
 apply IsCoprime.symm
 apply prime_X.coprime_iff_not_dvd.mpr
 rw[ X_dvd_iff,warp,coeff_reflect,revAt_le (Nat.zero_le _),Nat.sub_zero]
 have hn:taylor c π≠0:=fun hz=>hπ (taylor_injective c (hz.trans (map_zero _).symm))
 have ha:=leadingCoeff_ne_zero.mpr hn
 rwa[leadingCoeff,natDegree_taylor] at ha
theorem warp_sep(hπ:π≠0)(hτ:τ≠0)(hh:IsCoprime π τ)(c:F):
  IsCoprime (warp π.natDegree c π) (warp τ.natDegree c τ):=by
 obtain⟨a,b,he⟩:=hh
 let N:=max (a*π).natDegree (b*τ).natDegree
 have hn:IsCoprime (warp π.natDegree c π) (warp N c 1):=by
  rw[show warp N c 1=Polynomial.X^N by rw[warp,taylor_one,map_one,reflect_one]]
  exact(warp_origin hπ c).pow_right
 have h₁:warp π.natDegree c π∣warp N c (a*π):=by
  simpa only[pow_one] using warp_dvd_power (s:=1) (c:=c) (E:=N) (f:=a*π) hπ
   (le_max_left _ _) (by rw[pow_one];exact dvd_mul_left _ _)
 have h₂:warp τ.natDegree c τ∣warp N c (b*τ):=by
  simpa only[pow_one] using warp_dvd_power (s:=1) (c:=c) (E:=N) (f:=b*τ) hτ
   (le_max_right _ _) (by rw[pow_one];exact dvd_mul_left _ _)
 obtain⟨u,hu⟩:=h₁
 obtain⟨v,hv⟩:=h₂
 rw[←he,warp_add,hu,hv] at hn
 exact hn.of_mul_add_left_right.of_mul_right_left
end Koala73.Polar.Pin71
end
end
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Pin71
open Finset Polynomial
open scoped Polynomial Classical
open ScaleBoard ScaleProfile Koala73.Square
variable{F:Type*} [Field F]{m p d n E e H M A k:ℕ}{s S t:Finset F}
  {q:Polynomial (Polynomial (Polynomial F))}{U:F[X]}{f g:F→F[X]}{c:F}
  {P Q:Post F}{w w':ℕ}
/- PinLift71 -/
section
theorem swap_eval(R:Polynomial (Polynomial F))(z:F):
  eval (C z) (Bivariate.swap R)=R.map (evalRingHom z):=by
 induction R using Polynomial.induction_on' with
 | add p q hp hq=>rw[map_add,eval_add,hp,hq,Polynomial.map_add]
 | monomial n p=>
  rw[Bivariate.swap_monomial,eval_mul,eval_C,eval_map,map_monomial,coe_evalRingHom]
  simp[eval₂_at_apply,←C_mul_X_pow_eq_monomial]
theorem fixed_polynomial{R:Polynomial (Polynomial F)}{D:F[X]}
  (hh:narrow R H)(hs:H<s.card)(hd:∀z∈s,D∣R.map (evalRingHom z)):
  D.map C∣R:=by
 suffices h:Bivariate.swap (D.map C)∣Bivariate.swap R by
  obtain⟨G,hG⟩:=h
  exact⟨Bivariate.swap.symm G,Bivariate.swap.injective (by rw[map_mul,
   AlgEquiv.apply_symm_apply,hG])⟩
 rw[Bivariate.swap_map_C,C_dvd_iff_dvd_coeff]
 apply interpolate_dvd ((axis_bound.mpr hh).trans_lt hs)
 simpa only[swap_eval] using hd
theorem content_of_specialization{π:F[X]}
  (he:q.natDegree=k)(hk:0<k)
  (hh:∀i,narrow (q.coeff i) H)(hs:(2*k+1)*H<t.card)
  (hd:∀z∈t,(specialize q z).natDegree=k →
   C π∣seed k (nodes S) U (specialize q z)):
  π.map C∣(board k S U q).content:=by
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
 have hz:∀i,narrow ((board k S U q).coeff i) (2*k*H):=
  seed_height (m:=k) (Size.deg F) (constant_height (nodes S)) (constant_height U) hh
 apply dvd_content_iff_C_dvd.mpr
 apply(C_dvd_iff_dvd_coeff _ _).mpr
 intro i
 apply fixed_polynomial (hz i) hcard
 intro z hz'
 obtain⟨ht,hn⟩:=mem_filter.mp hz'
 have hkn':(specialize q z).natDegree=k:=by
  apply le_antisymm (natDegree_map_le.trans_eq he)
  apply le_natDegree_of_ne_zero
  rw[coeff_map]
  exact hn
 have h:C π∣specialize (board k S U q) z:=by
  rw[read_board,←seed_eq]
  exact hd z ht hkn'
 have hi:=(C_dvd_iff_dvd_coeff _ _).mp h i
 rw[specialize,coeff_map] at hi
 exact hi
end
/- PinBoard71 -/
section
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
def exponent(P Q:Post F)(q:Tri)(k:ℕ)(j:F[X]):=
 2*k*ord (j.map C) (side P Q j).β (depth (P.D*Q.D) j) (adjust (side P Q j).α q)
  - k*(k+1)*depth (P.D*Q.D) j
theorem at_pole{S':Finset F}{U' j:F[X]}
  (hp:Works P w S t g)(hq:Works Q w' S t g)(hc:IsCoprime P.D Q.D)
  (hg:∀z∈t,(g z).natDegree≤d)
  (he:q.natDegree=k)(hk:0<k)(ht:k<t.card)
  (hfit:Fit q E d)(hh:∀i,narrow ((shift E d (C c) q).coeff i) H)
  (hs:(2*k+1)*H<t.card)(hj:j∈poles (P.D*Q.D)):
  ((warp j.natDegree c j).map C)^(exponent P Q q k j) ∣
   (board k S' U' (shift E d (C c) q)).content:=by
 let u:=depth (P.D*Q.D) j
 have hu:0<u:=Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hj)
 have hj':=side_dvd hp.nonzero hq.nonzero hc hj
 have hj'':j∣(side P Q j).D:=(dvd_pow_self _ hu.ne').trans hj'
 have hjn:j≠0:=((poles_sep (mul_ne_zero hp.nonzero hq.nonzero)
   (hp.free.mul_left hq.free)).prime j hj).ne_zero
 have hsides:∃w,Works (side P Q j) w S t g:=by
  unfold side
  split
  · exact⟨_,hp⟩
  exact⟨_,hq⟩
 obtain⟨w,hw⟩:=hsides
 rw[←Polynomial.map_pow]
 apply content_of_specialization (shift_deg.trans he) hk hh hs
 intro z hz hdeg
 apply local_charge (y:=warp d c (g z)) hdeg hk hu
 intro i
 rw[specialize,shift_map,coe_evalRingHom,eval_C]
 apply warp_contact hjn (hfit.mapping (evalRingHom z)) (hg z hz)
 exact pin_coeff hjn ((hw.clean z hz).of_isCoprime_of_dvd_left hj'')
  (hj'.trans (hw.residue z hz)) (he.trans_lt ht) i
end
end Koala73.Polar.Pin71
end
end
/- PinDegree71 -/
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Pin71
open Finset
open Polynomial ScaleProfile
open scoped Polynomial Classical
variable{F:Type*} [Field F]{S:Finset F}{c:F}{J:Finset F[X]}
 {t:F→ℕ}{p:F[X]→ℕ}{G:Polynomial (Polynomial F)}
local notation "τ" => (Polynomial.X : F[X])
theorem warp_cross{i:F}{j:F[X]}(hi:i≠c)
  (h:IsCoprime (τ-C i) j):
  IsCoprime (τ-C ((i-c)⁻¹)) (warp j.natDegree c j):=by
 apply(prime_X_sub_C _).coprime_iff_not_dvd.mpr
 intro hd
 have hz:eval ((i-c)⁻¹) (warp j.natDegree c j)=0:=dvd_iff_isRoot.mp hd
 apply(prime_X_sub_C _).coprime_iff_not_dvd.mp h
 apply dvd_iff_isRoot.mpr
 change eval i j=0
 rw[←warp_at le_rfl hi,hz,zero_mul]
theorem warp_polynomial{g:F[X]}(h:Separate S id J id)(hc:c∉S)
  (hv:∀j∈J,eval c j≠0)(hg:g≠0)
  (hs:∀i∈S,(τ-C ((i-c)⁻¹))^(t i)∣g)
  (hp:∀j∈J,(warp j.natDegree c j)^(p j)∣g):
  (∑i∈S,t i) + ∑j∈J,j.natDegree*p j≤g.natDegree:=by
 have hl:IsCoprime (∏i∈S,(τ-C ((i-c)⁻¹))^(t i))
   (∏j∈J,(warp j.natDegree c j)^(p j)):=
  IsCoprime.prod_left fun i hi=>IsCoprime.prod_right fun j hj=>
   (warp_cross (i:=i) (c:=c) (j:=j) (fun e=>hc (e ▸ hi)) (h.cross i hi j hj)).pow
 have hx:(∏i∈S,(τ-C ((i-c)⁻¹))^(t i))∣g:=by
  refine Finset.prod_dvd_of_coprime ?_ hs
  intro i _ k _ hne
  have hij:(i-c)⁻¹≠(k-c)⁻¹:=fun he=>
   hne (sub_left_injective (inv_injective he))
  exact(isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hij).isUnit).pow
 have hy:(∏j∈J,(warp j.natDegree c j)^(p j))∣g:=
  Finset.prod_dvd_of_coprime (fun i hi j hj hn=>
   (warp_sep (h.prime i hi).ne_zero (h.prime j hj).ne_zero (h.pair i hi j hj hn) c).pow) hp
 have hu:=natDegree_le_of_dvd (hl.mul_dvd hx hy) hg
 have hs' (i) (_:i∈S):=pow_ne_zero (t i) (X_sub_C_ne_zero ((i-c)⁻¹))
 have hp' (j) (hj:j∈J):(warp j.natDegree c j)^(p j)≠0:=
  pow_ne_zero _ (fun he=>(h.prime j hj).ne_zero
   (warp_inj _ _ (he.trans (warp_zero c j.natDegree).symm)))
 rw[natDegree_mul (prod_ne_zero_iff.mpr hs') (prod_ne_zero_iff.mpr hp'),
  natDegree_prod _ _ hs',natDegree_prod _ _ hp'] at hu
 refine le_trans ?_ hu
 apply Nat.add_le_add
 · exact sum_le_sum (fun i _=>by rw[natDegree_pow,natDegree_X_sub_C,mul_one])
 exact sum_le_sum (fun j hj=>by rw[natDegree_pow,warp_top (hv j hj),mul_comm])
theorem warp_degree(h:Separate S id J id)(hc:c∉S)
  (hv:∀j∈J,eval c j≠0)(hg:G≠0)
  (hs:∀i∈S,(Polynomial.X-C (C ((i-c)⁻¹)))^(t i)∣G)
  (hp:∀j∈J,((warp j.natDegree c j).map C)^(p j)∣G):
  (∑i∈S,t i) + ∑j∈J,j.natDegree*p j≤G.natDegree:=by
 let a:=(Bivariate.swap G).natDegree
 have hn:(Bivariate.swap G).coeff a≠0:=by
  rw[show a=_ from rfl,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr ((map_ne_zero_iff _ Bivariate.swap.injective).mpr hg)
 have hh:((Bivariate.swap G).coeff a).natDegree≤G.natDegree:=by
  apply(axis_bound (q:=Bivariate.swap G)).mp
  exact le_of_eq (congrArg natDegree (Bivariate.swap.symm_apply_apply G))
 apply le_trans _ hh
 refine warp_polynomial h hc hv hn ?_ (fun j hj=>lift_column (hp j hj) a)
 intro i hi
 apply lift_column
 rw[Polynomial.map_sub,map_X,map_C]
 exact hs i hi
end Koala73.Polar.Pin71
end
end
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Pin71
open Finset Polynomial
open scoped Polynomial Classical
open ScaleBoard ScaleProfile Koala73.Square
variable{F:Type*} [Field F]{m p d n E e H M A k:ℕ}{s S t:Finset F}
  {q:Polynomial (Polynomial (Polynomial F))}{U:F[X]}{f g:F→F[X]}{c:F}
  {P Q:Post F}{w w':ℕ}
/- PinCharge71 -/
section
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
def charge(S:Finset F)(U:F[X])(P Q:Post F)(q:Tri)(k:ℕ):=
 (∑x∈S,ScaleBoard.contact q x (U.eval x)^2) +
  ∑j∈poles (P.D*Q.D),j.natDegree*exponent P Q q k j
theorem charge_mass(hp:P.D≠0)(hq:Q.D≠0)(he:Q.D.natDegree=P.D.natDegree):
  (∑x∈S,ScaleBoard.contact q x (U.eval x)^2)+2*k*ScaleProfile.mass P Q q ≤
   charge S U P Q q k+2*P.D.natDegree*k*(k+1):=by
 have hd:=depth_sum (mul_ne_zero hp hq)
 rw[natDegree_mul hp hq,he,←two_mul] at hd
 rw[charge,add_assoc,←hd,ScaleProfile.mass,contactMass,mul_sum,sum_mul,sum_mul,←sum_add_distrib]
 apply Nat.add_le_add_left
 apply sum_le_sum
 intro j hj
 simp only[id_eq]
 rw[mul_left_comm (2*k),mul_assoc j.natDegree _ k,mul_assoc j.natDegree _ (k+1),←mul_add]
 apply Nat.mul_le_mul_left
 rw[exponent,mul_assoc (depth (P.D*Q.D) j),mul_comm (depth (P.D*Q.D) j)]
 omega
theorem charge_move{S':Finset F}{U':F[X]}
  (hp:Works P w S t g)(hq:Works Q w' S t g)(hcop:IsCoprime P.D Q.D)
  (hg:∀z∈t,(g z).natDegree≤d)
  (hh:∀i,narrow ((shift E d (C c) q).coeff i) H)
  (hroom:(2*k+1)*H<t.card)(ht:k<t.card)
  (hv:eval c (P.D*Q.D)≠0)
  (hc:c∉S)(he:q.natDegree=k)(hm:0<k)
  (hx:Fit q E d)(hprim:q.IsPrimitive)
  (hs:∀x∈S,(x-c)⁻¹∈S')(hu:∀x∈S,U'.eval ((x-c)⁻¹)=U.eval x/(x-c)^d)
  (hn:board k S' U' (shift E d (C c) q)≠0):
  charge S U P Q q k≤(board k S' U' (shift E d (C c) q)).content.natDegree:=by
 have hq':q≠0:=by
  intro h
  rw[h,natDegree_zero] at he
  exact hm.ne he
 have hgood (j:F[X]) (hj:j∈poles (P.D*Q.D)):eval c j≠0:=by
  obtain⟨r,hr⟩:=UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors
   (Multiset.mem_toFinset.mp hj)
  rw[hr,eval_mul] at hv
  exact left_ne_zero_of_mul hv
 unfold charge
 apply warp_degree (t:=fun i=>ScaleBoard.contact q i (U.eval i)^2) (p:=exponent P Q q k) (poles_sep (mul_ne_zero hp.nonzero hq.nonzero) (hp.free.mul_left hq.free))
  hc hgood (mt content_eq_zero_iff.mp hn)
 · intro x h
   refine at_site (shift_deg.trans he) hm ?_ (hs x h) (hu x h) ?_
   · simpa only[ScaleBoard.contact,he,mul_one] using
      ord_le (y:=C (C (U.eval x))) (u:=1) (prime_X_sub_C (C x)) hprim
   intro j
   have hs':=contact_shift (y:=U.eval x) (show x≠c by intro h';exact hc (h' ▸ h)) hx hq'
   apply dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_right hs' j))
   simpa only[ScaleBoard.contact,mul_one] using
    ord_coeff (P:=shift E d (C c) q) (u:=1) (y:=C (C (U.eval x/(x-c)^d)))
     (prime_X_sub_C (C ((x-c)⁻¹))) j
 exact fun j hj=>at_pole hp hq hcop hg he hm ht hx hh hroom hj
end
/- PinFlat71 -/
section
variable[Fintype F][CharP F p]
theorem contact_flat(h₁:Works P w S t g)(h₂:Works Q w' S t g)
  (hcop:IsCoprime P.D Q.D)(hdeg:Q.D.natDegree=P.D.natDegree)
  (hg:∀z∈t,(g z).natDegree≤d)(hroom:(2*m+1)*H<t.card)(ht':m<t.card)
  (hc:ScaleCap F p M n E e d)(hn:S.card≤n)
  (ht:Instance S U f s A d)(hr:Rooted q s f)
  (he:q.natDegree=m)(hm:0< m)(hM:m≤M)
  (hx:Fit q E d)(hz:∀i,narrow (q.coeff i) H)
  (hy:resultant q (derivative q) m m≠0)(hb:resultant q (fleck q) m m≠0)
  (hcard:n+2*P.D.natDegree+4*M*E+s.card*E<Fintype.card F)(hprim:q.IsPrimitive):
  s.card*(A-d)≤priceTag M (e-charge S U P Q q m) (A-d)*H:=by
 let R:=resultant q (derivative q) m m*resultant q (fleck q) m m
 have hR:R.natDegree≤4*M*E:=by
  let v:=Size.deg F[X]
  have hq:v.lift.ok q E:=hx.limit
  have h₁:=v.res m m hq (v.der_ok hq)
  have h₂:=v.res m m hq (show v.lift.ok (fleck q) E from hx.fleck_ok.limit)
  apply le_trans (v.mul h₁ h₂)
  rw[show m*E+m*E+(m*E+m*E)=4*m*E by ring]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hM)
 have hw (z:F) (hz:z∈s):(slope q f z).natDegree≤E:=by
  have hk:Fit (specialize q z) E d:=hx.mapping (evalRingHom z)
  exact(hk.dy.eval_le (ht.deg z hz)).trans (Nat.sub_le _ _)
 let D:=P.D*Q.D
 have hD:D≠0:=mul_ne_zero h₁.nonzero h₂.nonzero
 have hd:D.roots.toFinset.card≤2*P.D.natDegree:=by
  apply Multiset.toFinset_card_le _ |>.trans
  apply(card_roots' _).trans
  rw[show D=P.D*Q.D from rfl,natDegree_mul h₁.nonzero h₂.nonzero,hdeg,two_mul]
 have hsize:=(card_union_le S D.roots.toFinset).trans (Nat.add_le_add hn hd)
 obtain⟨c,hbad,hc₁,hc₂⟩:=choose_point R (s:=s) (slope q f) (mul_ne_zero hy hb)
  hR hw (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hsize _) _) hcard)
 have hcs:c∉S:=fun h=>hbad (mem_union_left _ h)
 have hcd:eval c (P.D*Q.D)≠0:=fun h=>hbad (mem_union_right _
  (Multiset.mem_toFinset.mpr ((mem_roots hD).mpr h)))
 obtain⟨S',U',hS',hU',hs',hu',htm⟩:=move_exact ht hcs
 have hp:(speed F) (C c)=0:=by rw[speed_eq,derivative_C]
 have hv:=hx.shifting (C c)
 have hz':∀i,narrow ((shift E d (C c) q).coeff i) H:=
  (Size.deg F).shift_ok (q:=q) (E:=E) (d:=d) (c:=C c) (natDegree_C _).le hz
 dsimp only[R] at hc₁
 rw[eval_mul] at hc₁
 refine ScaleBoard.bill hc (hS'.le.trans hn) (hU'.trans hn) htm (hr.move hx ht.deg c)
  (shift_deg.trans he) hm hM hv hz' ?_ ?_
  (make_top hx (hm.trans_eq he.symm) hr ht.deg hc₂) (charge_move h₁ h₂ hcop hg hz' hroom ht'
   hcd hcs he hm hx hprim hs' hu')
 · intro h
   apply(left_ne_zero_of_mul hc₁)
   rw[←shift_sep (c:=C c) hx,h,eval_zero]
 intro h
 apply(right_ne_zero_of_mul hc₁)
 rw[fleck,←shift_check hx hp]
 rw[fleck] at h
 rw[h,eval_zero]
end
end Koala73.Polar.Pin71
end
end
/- PinCost71 -/
section
set_option maxRecDepth 16000
set_option maxHeartbeats 800000
noncomputable section
namespace Koala73.Polar.Pin71
open Finset
theorem effective {ι : Type*} {S : Finset ι} (v : ι → ℕ) {k j W A d b m P «Z» : ℕ}
  (hl:∀x∈S,v x≤k)
  (hc:W+j*(d-2*b)+(∑x∈S,(m-j-v x))≤ m*A+P)
  (hd:2*b≤d)(he:j*(d-2*b)≤ m*A)
  (hz : (∑ x ∈ S, v x ^ 2) + 2*k*P ≤ «Z» + 2*b*k*(k+1)) :
  k*(S.card+W)+k*W-k*k*d-«Z» ≤
   k*S.card+2*b*k+2*k*(m*A-j*(d-2*b))-k*k*(d-2*b)-S.card*Quota71.loss k (m-j):=by
 have hv:=sum_le_sum (s:=S) (fun x hx=>ScaleBoard.site_floor (a:=m-j) (hl x hx))
 rw[sum_const,smul_eq_mul,sum_add_distrib, ←Finset.mul_sum] at hv
 have hw:W+(∑x∈S,(m-j-v x))≤ m*A-j*(d-2*b)+P:=by omega
 have hh:=Nat.mul_le_mul_left (2*k) hw
 rw[Nat.mul_add,Nat.mul_add (2*k) _ P] at hh
 have hcost:k*k*d=k*k*(d-2*b)+2*b*k*k:=by
  rw[show 2*b*k*k=k*k*(2*b) by ring, ←Nat.mul_add,Nat.sub_add_cancel hd]
 rw[Nat.mul_add _ k 1,Nat.mul_one] at hz
 rw[show k*(S.card+W)+k*W=k*S.card+2*k*W by ring,Quota71.loss]
 omega
end Koala73.Polar.Pin71
end
end
/- PinQuotaTable71 -/
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Pin71
open Finset
def Quota(M m n b A d₀ q:ℕ):Prop:=
 ∀k j:ℕ,1≤k→k+j≤M →
  k*(k*n+2*b*k+2*k*(m*A-j*d₀)-k*k*d₀-n*Quota71.loss k (m-j))≤q
structure Profile(p N L n b A d m M E H e q:ℕ):Prop where
 available:fastSpace M E d H n m b M 1 b p
 adequate:E≤ m*A+(M*b+M*b)
 live:0<E
 degree:M<p
 bound:2*M*d≤n+2*E
 expression:M*(n+E)+M*E≤e+M*M*d
 char:e<p
 field:e*(2*M)<N
 sites:n+2*b+4*M*E+L*E<N
 quota:Quota M m n b A (d-2*b) q
 flat:M*e≤p*q
 tight:(4*q+(4*M+1)*(A-d))*H+M*(A-d)<L*(A-d)
 base:2*b≤d
 low:M*(d-2*b)≤ m*A
 room:(2*M+1)*H<L
def scan(u q:ℕ):Bool:=
 (List.range 42).all fun k=>(List.range (42-k)).all fun j=>
  decide (k*(k*262144+2*u*k+2*k*(28*178469-j*(131071-u))
   - k*k*(131071-u)-262144*Quota71.loss k (28-j))≤q)
theorem of_scan{u q:ℕ}(h:scan u q=true):
  Quota 41 28 262144 u 178469 (131071-u) q:=by
 intro k j _ hkj
 have h₁:=List.all_eq_true.mp h k (List.mem_range.mpr (by omega))
 exact of_decide_eq_true (List.all_eq_true.mp h₁ j (List.mem_range.mpr (by omega)))
theorem first:Quota 41 28 262144 11306 178469 (131071-11306) 1375361469:=
 of_scan (by decide+kernel)
theorem middle:Quota 41 28 262144 11317 178469 (131071-11317) 1375921732:=
 of_scan (by decide+kernel)
theorem last:Quota 41 28 262144 11497 178469 (131071-11497) 1385089672:=
 of_scan (by decide+kernel)
theorem below{u q b a:ℕ}(hu:b+a≤u)
  (hc:Quota 41 28 262144 u 178469 (131071-u) q):
  Quota 41 28 262144 b 178469 (131071+b-a-2*b) q:=by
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
end Koala73.Polar.Pin71
end
end
/- PinPrime71 -/
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Pin71
open Finset Polynomial
open scoped Polynomial Classical
open ScaleBoard ScaleProfile Koala73.Square
variable{F:Type*} [Field F]{m p d n E e H M A k:ℕ}{s S t:Finset F}
  {q:Polynomial (Polynomial (Polynomial F))}{U:F[X]}{f g:F→F[X]}{c:F}
  {P Q:Post F}{w w':ℕ}
variable{B:ℕ}{r:Polynomial (Polynomial (Polynomial F))}
variable[Fintype F][CharP F p][Fact p.Prime]
theorem fee_prime(h:Profile p (Fintype.card F) t.card S.card P.D.natDegree A d m M E H e B)
  (h₁:Works P w S t g)(h₂:Works Q w' S t g)
  (hcop:IsCoprime P.D Q.D)(hdeg:Q.D.natDegree=P.D.natDegree)
  (hg:∀z∈t,(g z).natDegree≤d)
  (hn:q*r≠0)(hm:(q*r).natDegree≤M)(hw:Fit (q*r) E d)(hh:highZ (q*r)≤H)
  (ho:ScaleProfile.grade d q+r.natDegree*(d-2*P.D.natDegree) +
     (∑x∈S,(m-r.natDegree-ScaleBoard.contact q x (U.eval x))) ≤
      m*A+ScaleProfile.mass P Q q)
  (hi:Irreducible q)(hy:0<q.natDegree)(hz:0<highZ q):
  Fee A d (tollRate M B (A-d)) t.card S U q:=by
 have hc:ScaleCap F p M S.card E e d:=
  ⟨h.degree,h.bound,h.expression,h.char,h.field⟩
 rw[natDegree_mul hi.ne_zero (right_ne_zero_of_mul hn)] at hm
 rw[highZ_mul hi.ne_zero (right_ne_zero_of_mul hn)] at hh
 have hk:q.natDegree≤M:=by omega
 intro s f ht hr hL
 by_cases hflat:fleck q=0
 · have hs:S.card+4*M*E+t.card*E<Fintype.card F:=by have:=h.sites;omega
   exact fee_fleck hc le_rfl hs h.flat hi.ne_zero hk (hw.factor hn (dvd_mul_right _ _))
    hz hflat ht hr hL
 let W:=ScaleProfile.grade d q
 have hfit:=grade_fit d q
 have hw':W≤E:=weight_iff.mp (hw.factor hn (dvd_mul_right _ _))
 have hd:q.natDegree*d≤W:=
  (Nat.le_add_left _ _).trans (hfit _ (mt leadingCoeff_eq_zero.mp hi.ne_zero))
 have hp:=cap_factor hc hw' hk hd
 have hprim:=hi.isPrimitive hy.ne'
 let v:=fun x=>ScaleBoard.contact q x (U.eval x)
 have hl (x:F) (_:x∈S):v x≤q.natDegree:=by
  simpa only[v,ScaleBoard.contact,mul_one] using
   ScaleProfile.ord_le (y:=C (C (U.eval x))) (u:=1) (prime_X_sub_C (C x)) hprim
 have he':r.natDegree*(d-2*P.D.natDegree)≤ m*A:=
  (Nat.mul_le_mul_right _ (show r.natDegree≤M by omega)).trans h.low
 have he:=(Nat.mul_le_mul_left q.natDegree (effective v hl ho h.base he'
  (charge_mass h₁.nonzero h₂.nonzero hdeg))).trans
  (h.quota q.natDegree r.natDegree hy hm)
 have hcard:S.card+2*P.D.natDegree+4*q.natDegree*W+s.card*W<Fintype.card F:=by
  apply lt_of_le_of_lt _ h.sites
  gcongr
 have hroom:(2*q.natDegree+1)*highZ q<t.card:=by
  apply lt_of_le_of_lt _ h.room
  gcongr
  omega
 have hkt:q.natDegree<t.card:=by
  apply lt_of_le_of_lt _ hroom
  exact(show q.natDegree≤2*q.natDegree+1 by omega).trans (Nat.le_mul_of_pos_right _ hz)
 have hx:=contact_flat h₁ h₂ hcop hdeg hg hroom hkt hp le_rfl ht hr rfl hy le_rfl
  hfit (highZ_le.mp le_rfl) (test_y hi hy hp.fac) (test_z hi hy hflat) hcard hprim
 exact hx.trans ((Nat.mul_le_mul_right _ (price_small hk he)).trans (Nat.le_add_right _ _))
end Koala73.Polar.Pin71
end
end
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Pin71
open Polynomial Finset Koala73.Square ScaleProfile
open scoped Polynomial Classical
variable{F:Type*} [Field F]
/- PinGenerateMass71 -/
section
variable{M E A d H m w w':ℕ}{S t:Finset F}{U:F[X]}{g:F→F[X]}
variable{P Q:Post F}{q b r:Polynomial (Polynomial (Polynomial F))}
theorem companion_cost
  (sep:Separate S id (poles (P.D*Q.D)) id)
  (ha:∀j∈poles (P.D*Q.D), ¬ j.map C∣(side P Q j).α)
  (hπ:(P.D*Q.D).natDegree=2*P.D.natDegree)
  (hn:q≠0)(hb:2*P.D.natDegree≤d)
  (hq:ScaleProfile.grade d q≤ m*A+ScaleProfile.mass P Q q)
  (ho:∀x∈S,m≤ScaleBoard.contact q x (U.eval x))
  (hne:P.D*Q.D≠0)(he:q=b*r):
  ScaleProfile.grade d b+r.natDegree*(d-2*P.D.natDegree) +
   (∑x∈S,(m-r.natDegree-ScaleBoard.contact b x (U.eval x)))≤ m*A+ScaleProfile.mass P Q b:=by
 subst q
 have hn₁:=left_ne_zero_of_mul hn
 have hn₂:=right_ne_zero_of_mul hn
 have hD: ∑j∈poles (P.D*Q.D),(id j).natDegree*depth (P.D*Q.D) j
   = 2*P.D.natDegree:=(depth_sum hne).trans hπ
 have hcost:=sep.lift_cost (d:=d-2*P.D.natDegree) (r:=fun x=>U.eval x)
  (α:=fun j=>(side P Q j).α) (β:=fun j=>(side P Q j).β) hD hn₂
 rw[Nat.sub_add_cancel hb] at hcost
 change ScaleProfile.mass P Q r+r.natDegree*(d-2*P.D.natDegree) +
  (∑x∈S,(ScaleBoard.contact r x (U.eval x)-r.natDegree))≤ScaleProfile.grade d r at hcost
 have hsum:
   (∑x∈S,(m-r.natDegree-ScaleBoard.contact b x (U.eval x))) ≤
   ∑x∈S,(ScaleBoard.contact r x (U.eval x)-r.natDegree):=by
  apply sum_le_sum
  intro x hx
  have hr:ScaleBoard.contact (b*r) x (U.eval x) =
    ScaleBoard.contact b x (U.eval x)+ScaleBoard.contact r x (U.eval x):=
   ord_mul (prime_X_sub_C _) hn₁ hn₂
  have:=ho x hx
  omega
 have hmass:ScaleProfile.mass P Q (b*r)=ScaleProfile.mass P Q b+ScaleProfile.mass P Q r:=
  contactMass_mul sep.prime ha hn₁ hn₂
 rw[grade_mul hn₁ hn₂,hmass] at hq
 omega
end
/- PinGenerate71 -/
section
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
variable{M E A d H m w w':ℕ}{S t:Finset F}{U:F[X]}{g:F→F[X]}
variable{P Q:Post F}
theorem generate_contacts(ht:Instance S U g t A d)(hp:Works P w S t g)
  (hq:Works Q w' S t g)(hc:IsCoprime P.D Q.D)
  (hF:Fast P.D P.α P.β w)(hG:Fast Q.D Q.α Q.β w')
  (h:fastSpace M E d H S.card m P.D.natDegree M w Q.D.natDegree w')
  (he:E≤ m*A+(M*P.D.natDegree+M*Q.D.natDegree))(he':0<E)
  (hT:t.Nonempty)(hh:Q.D.natDegree=P.D.natDegree)
  (hb:2*P.D.natDegree≤d):
  ∃q:Aj,q≠0∧q.natDegree≤M∧Fit q E d ∧
   (∀i,narrow (q.coeff i) H)∧Rooted q t g ∧
   ∀b r:Aj,q=b*r →
    ScaleProfile.grade d b+r.natDegree*(d-2*P.D.natDegree) +
     (∑x∈S,(m-r.natDegree-ScaleBoard.contact b x (U.eval x))) ≤
      m*A+ScaleProfile.mass P Q b:=by
 obtain⟨v,hv,h₁,h₂,h₃⟩:=kernel_fast h U
 obtain⟨hM,hf,hz⟩:=relation_small (v:=v)
 have hrel:=relation_ne hv
 refine⟨relation v,hrel,hM,fun i hi=>(hf i hi).trans (Nat.sub_le _ _),hz,?_,?_⟩
 · intro z hz'
   obtain⟨T,hs,hA,hu⟩:=ht.rich z hz'
   have hd:=forces_fast hp hq hc hF hG hz' hs hu h₁ h₂ h₃
   have hw:Fit (specialize (relation v) z) (E-1) d:=hf.mapping (evalRingHom z)
   have hj:=hw.eval_le (ht.deg z hz')
   by_contra hn
   have hk:=(natDegree_le_of_dvd hd hn).trans hj
   rw[natDegree_mul (pow_ne_zero _ (nodes_ne T))
     (mul_ne_zero (pow_ne_zero _ hp.nonzero) (pow_ne_zero _ hq.nonzero)),
    natDegree_mul (pow_ne_zero _ hp.nonzero) (pow_ne_zero _ hq.nonzero),
    natDegree_pow,nodes_deg,natDegree_pow,natDegree_pow] at hk
   have:=Nat.mul_le_mul_left m hA
   omega
 obtain⟨z,hz'⟩:=hT
 have hn:=mul_ne_zero hp.nonzero hq.nonzero
 have sep:=poles_sep hn (hp.free.mul_left hq.free)
 let J:=poles (P.D*Q.D)
 let u:=depth (P.D*Q.D)
 let α:=fun p=>(side P Q p).α
 let β:=fun p=>(side P Q p).β
 have hπ:(P.D*Q.D).natDegree=2*P.D.natDegree:=by
  rw[natDegree_mul hp.nonzero hq.nonzero,hh,two_mul]
 have hsides (j:F[X]):∃w,Works (side P Q j) w S t g ∧
   Fast (side P Q j).D (α j) (β j) w∧(side P Q j).exam M E d H M w v=0:=by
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
   exact(dvd_pow_self j hm).trans (side_dvd hp.nonzero hq.nonzero hc hj)
  exact(h.clean z hz').of_isCoprime_of_dvd_left hj'
 have ha:=sep.clean hi
 have hpins (j:F[X]) (hj:j∈J) (i:ℕ):
   (id j).map C^(M*u j-i*u j)∣(taylor (β j) (adjust (α j) (relation v))).coeff i:=by
  obtain⟨w,h,f,r⟩:=hsides j
  exact pin_of_marks (sep.prime j hj) (ha j hj) (side_dvd hp.nonzero hq.nonzero hc hj)
   (fun _ hi=>read_latch h.nonzero h.first h.second f r hi) i
 have hm:=contactMass_ge sep.prime hrel hpins
 change (∑j∈poles (P.D*Q.D),j.natDegree*depth (P.D*Q.D) j)*M ≤
  ScaleProfile.mass P Q (relation v) at hm
 rw[depth_sum hn,hπ,two_mul,add_mul,mul_comm P.D.natDegree] at hm
 have hgrade:ScaleProfile.grade d (relation v)≤ m*A+ScaleProfile.mass P Q (relation v):=by
  rw[hh] at he
  exact le_trans (weight_iff.mp hf) (by omega)
 have ho (x:F) (hx:x∈S):m≤ScaleBoard.contact (relation v) x (U.eval x):=by
  apply le_ord (prime_X_sub_C _) hrel
  intro j
  rw[mul_one]
  exact slots_coeff hv h₁ x hx j
 exact fun _ _ heq=>companion_cost sep ha hπ hrel hb hgrade ho hn heq
end
end Koala73.Polar.Pin71
end
end
/- PinChord71 -/
section
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Pin71
open Polynomial Finset
open scoped Polynomial Classical
def Impossible(F:Type*)[Field F][Fintype F](p:ℕ):Prop:=
 ∀{S t:Finset F} {U:F[X]} {g:F→F[X]} {P Q:Post F}
  {A d m M E H e B:ℕ},
  Instance S U g t A d→ Works P 1 S t g→ Works Q p S t g→IsCoprime P.D Q.D →
  Fast P.D P.α P.β 1→Fast Q.D Q.α Q.β p→Q.D.natDegree=P.D.natDegree →
  0<M→t.Nonempty →
  Profile p (Fintype.card F) t.card S.card P.D.natDegree A d m M E H e B→False
end Koala73.Polar.Pin71
end
end
/- PinImpossible71 -/
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Pin71
open Finset Polynomial
open scoped Polynomial Classical
open ScaleBoard ScaleProfile Koala73.Square
variable{F:Type*} [Field F]{m p d n E e H M A k:ℕ}{s S t:Finset F}
  {q:Polynomial (Polynomial (Polynomial F))}{U:F[X]}{f g:F→F[X]}{c:F}
  {P Q:Post F}{w w':ℕ}
variable{B:ℕ}{r:Polynomial (Polynomial (Polynomial F))}
variable[Fintype F][CharP F p][Fact p.Prime]
theorem impossible:Pin71.Impossible F p:=by
 intro S t U g P Q A d m M E H e B ht hp hq hc hF hG hh hM hT h
 obtain⟨q,hn,hm,hf,hz,hr,ho⟩:=generate_contacts (m:=m) (M:=M) (E:=E) (H:=H)
  ht hp hq hc hF hG (by rw[hh];exact h.available) (by rw[hh];exact h.adequate)
  h.live hT hh h.base
 have hpay:Fee A d (tollRate M B (A-d)) t.card S U q:=by
  apply fee_all _ hn
  · intro b he hi hy hZ
    obtain⟨r,rfl⟩:=he
    intro t' g' h₁ h₂ h₃
    exact fee_prime h hp hq hc hh ht.deg hn hm hf (highZ_le.mpr hz) (ho b r rfl)
     hi hy hZ h₁ h₂ h₃
  unfold tollRate
  exact(Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_add_left _ _)
 exact h.tight.not_ge ((hpay ht hr le_rfl).trans (Nat.add_le_add
  (Nat.mul_le_mul_left _ (highZ_le.mpr hz)) (Nat.mul_le_mul_right _ hm)))
end Koala73.Polar.Pin71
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
namespace Koala73.Slices.Orbit.Hemlock7101
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
section
open Koala73.Polar
def scan(b u q:ℕ):Bool:=
 (List.range 55).all fun k=>(List.range (55-k)).all fun j=>
  decide (k*(k*(247500+(u-4368))+2*b*k+2*k*(39*178286-j*(131071-u))
   - k*k*(131071-u)-247500*Quota71.loss k (39-j))≤q)
theorem below{b a e v u q:ℕ}(hl:4368≤b)(hb:b≤v)
  (ht:b+a+e≤u)(h:scan v u q=true):
  Pin71.Quota 54 39 (247500+a+e) b 178286 (131071+b-a-2*b) q:=by
 have hd:131071-u≤131071+b-a-2*b:=by omega
 intro k j _ hkj
 have h₁:=List.all_eq_true.mp h k (List.mem_range.mpr (by omega))
 refine le_trans ?_ (of_decide_eq_true (List.all_eq_true.mp h₁ j (List.mem_range.mpr (by omega))))
 apply Nat.mul_le_mul_left
 have hz:=Nat.mul_le_mul_left k (show 247500+a+e≤247500+(u-4368) by omega)
 have hx:=Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2 hb)
 have hy:=Nat.mul_le_mul_left (2*k)
  (Nat.sub_le_sub_left (Nat.mul_le_mul_left j hd) (39*178286))
 have hw:=Nat.mul_le_mul_left (k*k) hd
 have hn:=Nat.mul_le_mul_right (Quota71.loss k (39-j)) (show 247500≤247500+a+e by omega)
 omega
theorem scan15091:scan 15091 15091 3977093349=true :=Kq
end
/- HemlockRate71 -/
section
open Finset Koala73.Polar
theorem toll_c(n H:ℕ):toll 54 H n 39 0=780*n*(H+1):=by
 rw[toll_formula,mul_zero,add_zero,show(∑i:Fin 39,(39-i.val))=780 by decide+kernel]
theorem toll_p(b H p:ℕ)(h:54*p≤H):
  feeFast 54 H b 54 p=1485*b*(H+1)+27720*b*p:=
 fast_exact (t:=26235) h Kq Kq Kq
theorem supply_lower(E d H:ℕ):
  55*E*(H+1)≤ supply 54 E d H+1485*d*(H+1):=
 supply_floor (M:=54) Kq E d H
theorem room_enough(b a e H:ℕ)
  (hh:54*2130706433≤H)
  (hc:780*(247500+a+e)*(H+1)+(1485*b*(H+1)+27720*b*1+
    (1485*b*(H+1)+27720*b*2130706433))+1485*(131071+b-a)*(H+1) <
    55*(39*178286+108*b)*(H+1)):
  fastSpace 54 (39*178286+108*b) (131071+b-a) H (247500+a+e) 39 b 54 1 b 2130706433:=by
 rw[fastSpace,toll_c,toll_p b H 1 (by omega),toll_p b H _ hh]
 exact Nat.add_lt_add_iff_right.mp (hc.trans_le (supply_lower ..))
abbrev Covers(b a e H q:ℕ):=Pin71.Profile 2130706433 Box71.fieldSize73
 173268438984718289 (247500+a+e) b 178286 (131071+b-a) 39 54
 (39*178286+108*b) H 600000000 q
theorem profile{b a e:ℕ}(hb:4368≤b)(hu:b+a≤15091)
  (hd:127607≤131071+b-a)(he:e=0):∃H q,Covers b a e H q:=by
 subst e
 refine⟨300000000000,3977093349,room_enough _ _ _ _ (by decide) ?_,?_,?_,by decide,
   ?_,?_,by decide,?_,?_,below hb (by omega) (by omega) scan15091,by decide,?_,?_,?_,?_⟩ <;>
   (try simp only[Box71.fieldSize73])<;>omega
end
end Koala73.Slices.Orbit.Hemlock7101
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
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable{u:Words}{f g h:Decoders}{s t:Finset K}{a b n:ℕ}
open Twin
variable{P Q R:Form3}{z:K}{i:I}
variable{E:Type} [CommRing E]
variable{w y c:K}{T:Descent u f s t P Q R w}{C:Conductor T}
namespace Kernel
variable(G:Kernel C)
theorem fixed_list_full{D:Polynomial K}(hD:Generator G.loss (turn G.loss) D):
  ∃r' g',Scalar r' g' t (131071+G.B.natDegree-G.toll D) ∧
   (∀z∈t,T.g z-T.g w=(G.loss*D)*g' z) ∧
   ∀z∈t,zeros u f z⊆marks r' (g' z):=by
 have hn:=mul_ne_zero G.loss_ne hD.nonzero
 have hi:NoSites (G.loss*D):=by
  intro i
  rw[Polynomial.eval_mul]
  exact mul_ne_zero (G.loss_sites i) (hD.sites i)
 have hf:turn (G.loss*D)=G.loss*D:=(map_mul turn _ _).trans hD.acts.symm
 choose! g' hg using G.length hD
 let r':=fun i=>(T.word i-Polynomial.eval (P1.node i) (T.g w)) /
  Polynomial.eval (P1.node i) (G.loss*D)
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
    Polynomial.natDegree_mul G.loss_ne hD.nonzero,G.loss_degree] at hx
   obtain⟨ha',hb'⟩:=C.size
   have hc:=G.splitL
   unfold toll fee
   omega
 · intro z hz
   apply(T.scalar.mass z hz).trans
   apply card_le_card
   intro i hi'
   refine mem_filter.mpr ⟨mem_univ i,(eq_div_iff (hi i)).mpr ?_⟩
   rw[mul_comm,←Polynomial.eval_mul,←hg z hz,Polynomial.eval_sub,(mem_filter.mp hi').2]
 · intro i
   dsimp only[r']
   rw[map_div₀,map_sub,T.prime,←eval_turn,←eval_turn,hf,T.fixed w T.center]
 · intro z hz
   apply mul_left_cancel₀ hn
   have hx:=congrArg turn (hg z hz)
   rw[map_sub,T.fixed z hz,T.fixed w T.center,map_mul,hf] at hx
   exact hx.symm.trans (hg z hz)
 · intro z hz i hi₀
   refine mem_filter.mpr ⟨mem_univ i,(eq_div_iff (hi i)).mpr ?_⟩
   rw[mul_comm,←Polynomial.eval_mul,←hg z hz,Polynomial.eval_sub,T.hit hz hi₀]
end Kernel
end Koala73.Slices.Orbit
end
end
/- SlopeIdentity71 -/
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Twin
open MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable{u:Words}{f g:Decoders}{s:Finset K}
variable{ν:Type} [Fintype ν]{w:ν→ℕ}{a b d t h n:ℕ}
open Soft.Twist (p σ)
variable{P Q R:Form3}
open Koala73.Square
variable{T S W:Line u}
open Soft.Twist (primeMap)
theorem nw4E{t:Finset K}(h:Critical u f t)(hs:Family u f s):
  ∃G P Q R:Form3,G≠0∧thin 8 G∧Reduced P Q R ∧
   ∀z∈s,value z G≠0→value z P*f z+value z Q*primeMap f z=value z R:=by
 obtain⟨T,ht⟩:=join h
 have hl:short T:=ht
 obtain⟨ha,hb⟩:=hl.live h
 obtain⟨G,P,Q,R,hg,hp,hq,hr,hpr⟩:=extract ha T.B T.R
 have hpn:P≠0:=right_ne_zero_of_mul (hp ▸ ha:G*P≠0)
 have hqn:Q≠0:=right_ne_zero_of_mul (hq ▸ hb:G*Q≠0)
 have hthin:thin 8 G:=⟨(deg_le hpn hp 1).trans hl.thinA.1,(deg_le hpn hp 2).trans hl.thinA.2⟩
 refine⟨G,P,Q,R,hg,hthin,⟨hpr,hpn,hqn,fun i=>(small_factor hg hp i).trans (ht.1 i),
  fun i=>(small_factor hg hq i).trans (ht.2.1 i),
  fun i=>(small_factor hg hr i).trans (ht.2.2 i)⟩,?_⟩
 intro z hz hn
 have hL:=hl.allowed.compare hs z hz
 rw[hp,hq,hr,map_mul,map_mul,map_mul,mul_assoc,mul_assoc,←mul_add] at hL
 exact mul_left_cancel₀ hn hL
end Koala73.Slices.Twin
end
end
section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable{u:Words}{f g h:Decoders}{s t:Finset K}{a b n:ℕ}
open Twin
variable{P Q R:Form3}{z:K}{i:I}
variable{E:Type} [CommRing E]
section
open Koala73.Square
/- SlopeMark71 -/
section
private theorem nCH4(U:Finset I)(B:I→Finset K)(i:I)(z:K)
  (hi:i∈U)(hz:z∈B i):z∈U.biUnion B:=
 mem_biUnion.mpr ⟨i,hi,hz⟩
theorem nd8G(h:Family u f s){G:Form3}(hg:G≠0)(hg':thin 8 G)
  (hr:Reduced P Q R)
  (he:∀z∈s,value z G≠0→value z P*f z+value z Q*primeMap f z=value z R)
  (J:Finset I)(hJ:∀i,defect u P Q R i≠0→i∈J)
  (hcost:8+p*8+J.card*n≤ s.card-b)(hb:133021931750570104≤b)
  (hcst:∀i,(s.filter (fun z=>Twin.point z (defect u P Q R i)=0∧defect u P Q R i≠0)).card≤n):
  ∃t⊆s,b≤t.card∧Marked u f t P Q R:=by
 let B (i:I):=s.filter fun z=>Twin.point z (defect u P Q R i)=0∧defect u P Q R i≠0
 let E:=s.filter fun z=>value z G=0
 let L:=E ∪ J.biUnion B
 have hc:L.card≤8+p*8+J.card*n:=by
  refine(card_union_le ..).trans (Nat.add_le_add (hg'.few (by decide) hg s) ?_)
  exact card_biUnion_le_card_mul _ _ _ (fun i _=>hcst i)
 have hn (z:K) (hz:z∈s \ L):value z G≠0:=by
  intro hv
  exact(mem_sdiff.mp hz).2 (mem_union.mpr (.inl (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,hv⟩)))
 have hd:describes f (s \ L) P Q R:=
  fun z hz=>he z (mem_sdiff.mp hz).1 (hn z hz)
 have hmass:b≤(s \ L).card:=by
  clear hd hn hcst hJ he hr hg' hg h
  have hl:=le_card_sdiff L s
  have hp:0<8+p*8+J.card*n:=by omega
  omega
 refine⟨s \ L,sdiff_subset,hmass,Family.sub h (show s \ L⊆s from sdiff_subset),hb.trans hmass,hr,?_,hd⟩
 intro z hz i hi
 by_contra hbad
 have hi':z∈B i:=mem_filter.mpr ⟨(mem_sdiff.mp hz).1,hit_zero hi (hd z hz),hbad⟩
 have hiu:i∈J:=hJ i hbad
 have hbi:z∈J.biUnion B:=nCH4 J B i z hiu hi'
 exact(mem_sdiff.mp hz).2 (mem_union.mpr (.inr hbi))
end
/- SlopeCost71 -/
section
theorem nC6s{m:ℕ}(hs:142007246494427711≤ m):
  8+p*8+(univ:Finset I).card*(8+p*8)≤ m-133021931750570104:=by
 have hc:(univ:Finset I).card=262144:=card_univ.trans IRSProfile.card_index
 rw[hc]
 exact(show 8+p*8+262144*(8+p*8)≤142007246494427711-133021931750570104 by decide+kernel).trans
  (Nat.sub_le_sub_right hs 133021931750570104)
end
end
section
theorem nmb4(h:Marked u f s P Q R)(hs:173316889118321015≤ s.card):
  ∃t⊆s,173316884856908147≤t.card∧ ∀z∈t,Clean P Q z:=by
 obtain⟨h₁,h₂,h₃,h₄,_⟩:=affine h
 let D:=drops s P ∪ drops s Q
 have hb:=drops_bound ⟨h₁.le.trans (by decide),h₂⟩ h.red.lp s
 have hc:=drops_bound ⟨h₃,h₄.le.trans (by decide)⟩ h.red.lq s
 have hd:D.card≤(1+p*1)+(1+p*1):=
  (card_union_le ..).trans (Nat.add_le_add hb hc)
 refine⟨s \ D,sdiff_subset,?_,?_⟩
 · refine le_trans ?_ (le_card_sdiff _ _)
   exact(show 173316884856908147≤173316889118321015-((1+p*1)+(1+p*1))
    by decide+kernel).trans ((Nat.sub_le_sub_right hs _).trans (Nat.sub_le_sub_left hd _))
 intro z hz
 obtain⟨hs,hn⟩:=mem_sdiff.mp hz
 unfold D at hn
 simp only[mem_union,drops,mem_filter,hs,true_and,not_or,not_not] at hn
 exact⟨hn.1,hn.2,norm_identity h z⟩
theorem nmb3(h:Marked u f s P Q R)(hs:173316889118321015≤ s.card):
  ∃t⊆s,173268438984718289≤t.card∧ ∀z∈t,Clear P Q z:=by
 obtain⟨t,hs,ht,hc⟩:=nmb4 h hs
 let D:=t.filter (fun z=>Twin.point z (deltaSeed P Q)=0)
 obtain⟨ha,hb⟩:=delta_cap h
 have he:encode (deltaSeed P Q)≠0:=
  fun hn=>deltaSeed_ne h (encode_zero _ (ha.trans_lt (by decide)) hn)
 have hd:D.card≤22737+p*22737:=by
  refine le_trans ?_ ((encode_degree _).trans (Nat.add_le_add ha (Nat.mul_le_mul_left _ hb)))
  apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero he Function.injective_id.injOn
  intro z hz
  change ((Polynomial.evalRingHom z).comp encode) (deltaSeed P Q)=0
  rw[point_eq]
  exact(mem_filter.mp hz).2
 refine⟨t \ D,Subset.trans sdiff_subset hs,le_trans ?_ (le_card_sdiff _ _),?_⟩
 · exact(show 173268438984718289≤173316884856908147-(22737+p*22737)
    by decide+kernel).trans ((Nat.sub_le_sub_right ht _).trans (Nat.sub_le_sub_left hd _))
 intro z hz
 obtain⟨hm,hn⟩:=mem_sdiff.mp hz
 exact⟨hc z hm,at_delta (hc z hm) (fun he=>hn (mem_filter.mpr ⟨hm,he⟩))⟩
end
end Koala73.Slices.Orbit
end
end
/- ChallisCount71 -/
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
open Twin
variable{u:Words}{f g:Decoders}{s t:Finset K}
variable{P Q R:Form3}{z w:K}{J:Finset I}
namespace Challis71
local instance (priority:=high):DecidableEq I:=Classical.typeDecidableEq _
theorem restore(h:Marked u f t P Q R)(hf:Family u f s)
  (hJ:∀i,defect u P Q R i≠0→i∈J)
  (hj:J.card+widthPair P Q≤33699):describes f s P Q R:=by
 intro z hz
 by_contra hn
 let L:=value z P*f z+value z Q*primeMap f z-value z R
 have hd:L.natDegree≤131071+widthPair P Q:=by
  have h₁:=(value_degree z P).trans (le_max_left (degreeOf 0 P) (degreeOf 0 Q))
  have h₂:=(value_degree z Q).trans (le_max_right (degreeOf 0 P) (degreeOf 0 Q))
  have hu:=Soft.poly_bound hf z hz
  have hv:(primeMap f z).natDegree≤131071:=Polynomial.natDegree_map_le.trans hu
  refine(Polynomial.natDegree_sub_le ..).trans (max_le ?_ ((value_degree z R).trans h.height))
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
  have he:=mix_site h ht z z
  rw[mix_self] at he
  unfold L primeMap
  rw[Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,
   Soft.Twist.conjugate,ha,←he,sub_self]
 have hm:176547≤(zeros u f z).card:=hf.mass z hz
 have hs:=card_le_card_sdiff_add_card (s:=zeros u f z) (t:=J)
 omega
theorem restore_marked(h:Marked u f t P Q R)(hf:Family u f s)
  (hsize:173495193024837437≤ s.card)
  (hJ:∀i,defect u P Q R i≠0→i∈J)(hj:J.card+widthPair P Q≤33699):
  ∃S⊆s,s.card≤S.card+J.card*(1+p*1)∧Marked u f S P Q R:=by
 have hd:=restore h hf hJ hj
 let E (i:I):=s.filter fun z=>Twin.point z (defect u P Q R i)=0∧defect u P Q R i≠0
 have hc:(J.biUnion E).card≤J.card*(1+p*1):=
  card_biUnion_le_card_mul J E _ (fun i _=>precise_cost h i s)
 have hs:s.card≤(s \ J.biUnion E).card+J.card*(1+p*1):=
  (card_le_card_sdiff_add_card (s:=s) (t:=J.biUnion E)).trans (Nat.add_le_add_left hc _)
 refine⟨s \ J.biUnion E,sdiff_subset,hs,hf.sub sdiff_subset,?_,h.red,?_,
  fun z hz=>hd z (mem_sdiff.mp hz).1⟩
 · rw[show 1+p*1=2130706434 by decide+kernel] at hs
   omega
 intro z hz i hi
 by_contra hbad
 have he:z∈E i:=mem_filter.mpr ⟨(mem_sdiff.mp hz).1,hit_zero hi
  (hd z (mem_sdiff.mp hz).1),hbad⟩
 exact(mem_sdiff.mp hz).2 (mem_biUnion.mpr ⟨i,hJ i hbad,he⟩)
variable{T:Descent u f s t P Q R w}{C₀:Conductor T}
theorem q_line(G:Kernel C₀)(z:K):
  value z Q=value 0 Q+Polynomial.C z*(value 1 Q-value 0 Q):=by
 apply mul_right_cancel₀ G.ratio_ne
 rw[add_mul,mul_assoc (Polynomial.C z),sub_mul,G.scale_eq z,G.scale_eq 0,G.scale_eq 1,
  G.scale_linear z]
 ring
theorem p_line(G:Kernel C₀)(z:K):
  value z P=value 0 P+Polynomial.C (σ z)*(value 1 P-value 0 P):=by
 have hC:turn (Polynomial.C z)=Polynomial.C (σ z):=Polynomial.map_C ..
 apply mul_right_cancel₀ (show turn (value w Q)≠0 from
  Polynomial.map_ne_zero (T.good w T.center).right.1)
 rw[add_mul,mul_assoc (Polynomial.C (σ z)),sub_mul,aligned T.h z w,aligned T.h 0 w,
  aligned T.h 1 w,q_line G z,map_add turn,map_mul turn,map_sub turn,hC]
 ring
def linePoly(A B:Polynomial K):Polynomial Form2:=
 A.map MvPolynomial.C+Polynomial.C (MvPolynomial.X 0)*B.map MvPolynomial.C
theorem line_degree(A B:Polynomial K)(j:Fin 2)(l:ℕ):
  degreeOf j ((linePoly A B).coeff l)≤ if j=0 then 1 else 0:=by
 rw[linePoly,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_map,
  Polynomial.coeff_map]
 exact(degreeOf_add_le ..).trans (max_le (by simp)
  ((degreeOf_mul_C_le ..).trans_eq (degreeOf_X ..)))
theorem constant_map(A:Polynomial K)(z:K):
  (A.map (MvPolynomial.C:K →+* Form2)).map (Twin.point z)=A:=by
 rw[Polynomial.map_map,show(Twin.point z).comp MvPolynomial.C=RingHom.id K by
  ext c
  simp[Twin.point],Polynomial.map_id]
theorem read_line(A B:Polynomial K)(z:K):
  (linePoly A B).map (Twin.point z)=A+Polynomial.C z*B:=by
 rw[linePoly,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
  constant_map,constant_map]
 simp[Twin.point]
theorem clear_of_tests(h:Marked u f s P Q R)
  {D Y₁:Polynomial K}(hD:D≠0)(hq:value z Q=D*Y₁)
  (h₀:Polynomial.resultant (value z P) D (degreeOf 0 P) D.natDegree≠0)
  (h₁:Polynomial.resultant (value z P) Y₁ (degreeOf 0 P)
   (degreeOf 0 P-D.natDegree)≠0):Clear P Q z:=by
 have hh:=norm_identity h z
 have hpos:=positive h
 have hy:Y₁≠0:=by
  intro hz
  apply h₁
  rw[hz,Polynomial.resultant_zero_right,zero_pow (by omega:degreeOf 0 P≠0),zero_mul]
 have hn:value z Q≠0:=hq.trans_ne (mul_ne_zero hD hy)
 have hp:value z P≠0:=by
  intro hz
  apply(cycle_height (neg_ne_zero.mpr hn) 6).1
  rw[←hh,hz,cycleProd,zero_mul]
 have he:=(cycle_height hp 6).2
 rw[hh,(cycle_height (neg_ne_zero.mpr hn) 6).2,Polynomial.natDegree_neg] at he
 have hm:(value z Q).natDegree=D.natDegree+Y₁.natDegree:=by
  rw[hq,Polynomial.natDegree_mul hD hy]
 have htop:(value z P).natDegree=degreeOf 0 P:=by
  apply le_antisymm (value_degree z P)
  by_contra! hlt
  exact h₁ (Polynomial.resultant_eq_zero_of_lt_lt _ _ _ _ hlt (by omega))
 have hy':Y₁.natDegree=degreeOf 0 P-D.natDegree:=by omega
 have hq':(value z Q).natDegree=degreeOf 0 Q:=by
  rw[←equal_degree h]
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
theorem roots_bound(H:Form2)(φ:K→K)(hi:Function.Injective φ)
  (hn:Twin.point (φ w) H≠0)(S:Finset K):
  (S.filter fun z=>Twin.point (φ z) H=0).card≤degreeOf 0 H+p*degreeOf 1 H:=by
 have he:encode H≠0:=by
  intro hz
  apply hn
  rw[←Twin.point_eq,RingHom.comp_apply,hz,map_zero]
 refine le_trans ?_ (encode_degree H)
 apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero he hi.injOn
 intro z hz
 change ((Polynomial.evalRingHom (φ z)).comp encode) H=0
 rw[Twin.point_eq]
 exact(mem_filter.mp hz).2
theorem clear_cost(G:Kernel C₀)(S:Finset K):
  ∃U⊆S,S.card≤U.card +
   ((degreeOf 0 P-G.B.natDegree)*(1+p*1)+2*G.B.natDegree) ∧
   ∀z∈U,Clear P Q z:=by
 let D:=turn G.B
 have hD:D≠0:=Polynomial.map_ne_zero G.b_ne
 have hb:D.natDegree=G.B.natDegree:=turn_degree _
 let e:=degreeOf 0 P
 let m:=e-D.natDegree
 let A:=value 0 P
 let B:=value 1 P-A
 obtain⟨U,hU⟩:=G.fixed 0
 obtain⟨V,hV⟩:=G.fixed 1
 let Y₁:=fun z:K=>U+Polynomial.C z*(V-U)
 have hq (z:K):value z Q=D*Y₁ z:=by
  rw[q_line G z,hU,hV]
  unfold D Y₁
  ring
 let H₀:=(linePoly A B).resultant (D.map MvPolynomial.C) e D.natDegree
 let H₁:=(layers P).resultant (linePoly U (V-U)) e m
 have he₀ (z:K):
   Twin.point (σ z) H₀=Polynomial.resultant (value z P) D e D.natDegree:=by
  unfold H₀
  rw[←Polynomial.resultant_map_map,constant_map,read_line]
  exact congrArg (fun X₁=>Polynomial.resultant X₁ D e D.natDegree) (p_line G z).symm
 have he₁ (z:K):Twin.point z H₁=Polynomial.resultant (value z P) (Y₁ z) e m:=by
  unfold H₁
  rw[←Polynomial.resultant_map_map,read_line,value_apply]
 have hw:=T.good w T.center
 have htop:(value w P).natDegree=e:=hw.left.2
 have hy:Y₁ w≠0:=right_ne_zero_of_mul ((hq w).symm.trans_ne hw.right.1)
 have hy':(Y₁ w).natDegree=m:=by
  have hh:=hw.right.2
  rw[hq,Polynomial.natDegree_mul hD hy,←equal_degree T.h] at hh
  unfold m e
  omega
 have hr:IsCoprime (value w P) (D*Y₁ w):=by rw[←hq];exact hw.rel
 have hn₀:Twin.point (σ w) H₀≠0:=by
  rw[he₀,←htop]
  exact fun hn=>(Polynomial.resultant_eq_zero_iff.mp hn).2 hr.of_mul_right_left
 have hn₁:Twin.point (id w) H₁≠0:=by
  rw[id_eq,he₁,←htop,←hy']
  exact fun hn=>(Polynomial.resultant_eq_zero_iff.mp hn).2 hr.of_mul_right_right
 obtain⟨ha,hb',_⟩:=affine T.h
 have h₀ (j:Fin 2):degreeOf j H₀≤D.natDegree*(if j=0 then 1 else 0):=by
  refine(bound_result j (linePoly A B) (D.map MvPolynomial.C) e D.natDegree
   (if j=0 then 1 else 0) 0 (line_degree A B j)
   (fun l=>by rw[Polynomial.coeff_map];simp)).trans ?_
  rw[mul_zero,zero_add]
 have h₁:degreeOf 0 H₁≤e:=by
  refine(bound_result 0 (layers P) (linePoly U (V-U)) e m 0 1
   (fun l=>(degreeOf_coeff_finSuccEquiv P 0 l).trans ha.le)
   (line_degree U (V-U) 0)).trans ?_
  simp
 have h₂:degreeOf 1 H₁≤ m:=by
  refine(bound_result 1 (layers P) (linePoly U (V-U)) e m 1 0
   (fun l=>(degreeOf_coeff_finSuccEquiv P 1 l).trans hb')
   (line_degree U (V-U) 1)).trans ?_
  simp
 let bad₀:=S.filter fun z=>Twin.point (σ z) H₀=0
 let bad₁:=S.filter fun z=>Twin.point z H₁=0
 have hd₀:bad₀.card≤D.natDegree:=by
  refine(roots_bound H₀ σ σ.injective hn₀ S).trans ?_
  have h₃:degreeOf 0 H₀≤D.natDegree:=by simpa using h₀ 0
  have h₄:degreeOf 1 H₀=0:=by simpa using h₀ 1
  rw[h₄,mul_zero,add_zero]
  exact h₃
 have hd₁:bad₁.card≤e+p*m:=
  (roots_bound H₁ id Function.injective_id hn₁ S).trans
   (Nat.add_le_add h₁ (Nat.mul_le_mul_left _ h₂))
 refine⟨S \ (bad₀ ∪ bad₁),sdiff_subset,?_,?_⟩
 · have hsize:=card_le_card_sdiff_add_card (s:=S) (t:=bad₀ ∪ bad₁)
   have hbound:=(card_union_le bad₀ bad₁).trans (Nat.add_le_add hd₀ hd₁)
   have hdeg:D.natDegree≤e:=by
    have hval:=hw.right.2
    rw[hq,Polynomial.natDegree_mul hD hy,←equal_degree T.h] at hval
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
 refine clear_of_tests T.h hD (hq z) ?_ ?_
 · have hz':Twin.point (σ z) H₀≠0:=
    fun he=>hn (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hs,he⟩)))
   rw[he₀] at hz'
   exact hz'
 · have hz':Twin.point z H₁≠0:=
    fun he=>hn (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hs,he⟩)))
   rw[he₁] at hz'
   exact hz'
end Challis71
end Koala73.Slices.Orbit
end
end
end
end
section
-- Query7109
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Koala7114
open ProximityPrize.Benchmark
open scoped NNReal
noncomputable section
def radius:ℝ≥0:=claimedRadius 246 769
theorem admissible:claimedRadius 246 769∈Set.Ioo (0:ℝ≥0) IRSProfile.minRelativeDistance:=by
 constructor<;>norm_num[claimedRadius,IRSProfile.minRelativeDistance]
theorem errors: ⌊radius*262144⌋₊ = 83858:=by
 rw[Nat.floor_eq_iff zero_le]
 norm_num[radius,claimedRadius]
 rw[le_div_iff₀ (by positivity)]
 norm_num
theorem threshold{s:ℕ}(h:262144*(1-(radius:ℝ))≤ s):178286≤ s:=by
 have strict:(178285:ℝ)<262144*(1-(radius:ℝ)):=by
  norm_num[radius,claimedRadius]
 exact(show 178285<s by exact_mod_cast strict.trans_le h)
theorem power:(523:ℕ)^12800*2^7119≤769^12800:=by decide+kernel
theorem query_score:(1-radius)^IRSProfile.repetitions≤claimedError 7119:=by
 have small:radius≤1:=by
  unfold radius claimedRadius
  exact(div_le_one (by positivity)).mpr (by norm_num)
 have diff:1-radius=(523:ℝ≥0)/769:=by
  apply NNReal.coe_injective
  rw[NNReal.coe_sub small]
  norm_num[radius,claimedRadius]
 have h:(0:ℝ)<((100:ℕ):ℝ):=by norm_num
 apply(NNReal.rpow_le_rpow_iff h).mp
 rw[claimedError, ←NNReal.rpow_mul,neg_mul,Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num),
   NNReal.rpow_neg,NNReal.rpow_natCast, ←one_div,diff]
 change (((523:ℝ≥0)/769)^(128:ℕ))^(100:ℝ)≤_
 rw[show(100:ℝ)=((100:ℕ):ℝ) by norm_num,NNReal.rpow_natCast, ←pow_mul,
   div_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
 have hp:=Nat.cast_le (α:=ℝ≥0) |>.mpr power
 rw[Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,
  Nat.cast_ofNat,Nat.cast_ofNat,Nat.cast_ofNat] at hp
 exact hp
theorem from_reduction
  (h:ToyProblem.Impl.IRS.certifiedGammaError IRSProfile.totalDimension
   IRSProfile.interleaving IRSProfile.domain radius≤reductionTarget):
  ProtocolClaim 7119 246 769:=⟨admissible,h,query_score⟩
end
end Koala7114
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
namespace Koala7101.Protocol
open Code CoreDefinitions LinearCode ToyProblem FrobeniusLocator ProximityPrize.Benchmark
open Sol1.OneCount Sol1.FiniteRowProjection
open scoped NNReal
noncomputable section
abbrev A:ℕ:=178286
abbrev I:=P1.I
abbrev K:=P1.K
abbrev Words:=P1.Words
def queryRadius:ℝ≥0:=Koala7114.radius
def radius:ℝ:=queryRadius
abbrev countBudget:ℕ:=274980728111395087
theorem threshold{s:ℕ}(h:(Fintype.card I:ℝ)*(1-radius)≤ s):A≤ s:=by
 rw[IRSProfile.card_index] at h
 exact Koala7114.threshold h
theorem query_score:(1-queryRadius)^IRSProfile.repetitions≤claimedError 7119:=
 Koala7114.query_score
private theorem close_agreement_ge(f w:I→ A16)(hd:(δᵣ(w,f):ℝ)≤radius):
  A≤agreementCard f w:=by
 classical
 have hpos:0<Fintype.card I:=by rw[IRSProfile.card_index];decide
 have hposR:(0:ℝ)<Fintype.card I:=by exact_mod_cast hpos
 have hradius:radius=1-((Fintype.card I:ℝ)*(1-radius))/Fintype.card I:=by
  rw[mul_comm,mul_div_cancel_right₀ _ hposR.ne']
  ring
 have hagree:=(Code.relHammingDist_le_one_sub_div_iff hpos).mp
  (show(δᵣ(w,f):ℝ)≤1-((Fintype.card I:ℝ)*(1-radius))/Fintype.card I by
   rwa[←hradius])
 have hcard:Code.agree f w≤agreementCard f w:=by
  unfold Code.agree agreementCard
  apply Finset.card_le_card
  intro i hi
  simp only[Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
  exact hi
 exact(threshold hagree).trans hcard
def nativeBadSlopes(U:Sol1.C64.NativePair):Finset K:=by
 classical
 exact Finset.univ.filter fun γ=>IsMCA (AffineLineGenerator K) IRSProfile.code γ U radius
theorem bad_mark{u:Words}{γ:K}
  (hγ:IsMCA (AffineLineGenerator K) IRSProfile.baseCode γ u radius):
  Nonempty (P1.BadMarkAt A u γ):=by
 let:NeZero P1.k:=⟨by decide⟩
 obtain⟨S,hS,⟨P,hP,he⟩,hn⟩:=
  Principal.isMCA_implies_badSlope P1.node u P1.k A radius (fun _ h=>threshold h) γ hγ
 exact⟨⟨S,P,hS,hP,he,hn⟩⟩
def MarkBound(cap:ℕ):Prop:=
 ∀(u:Words) (Γ:Finset K),(∀γ∈Γ,Nonempty (P1.BadMarkAt A u γ))→Γ.card≤cap
private theorem native_cap{cap:ℕ}(room:cap+1≤Fintype.card K)
  (bound:MarkBound cap)(U:Sol1.C64.NativePair):(nativeBadSlopes U).card≤cap:=by
 classical
 apply Sol1.C64.restricted_interleaved_card_le IRSProfile.baseCode (⊤ : ModuleCode I K K)
  radius cap room (fun u _ Γ hΓ=>bound u Γ (fun γ hγ=>bad_mark (hΓ γ hγ)))
  U (by simp) (nativeBadSlopes U)
 intro γ hγ
 change γ∈Finset.univ.filter (fun z=>IsMCA (AffineLineGenerator K) IRSProfile.code z U radius) at hγ
 simp only[Finset.mem_filter,Finset.mem_univ,true_and] at hγ
 rw[Sol1.C64.native_code_eq] at hγ
 exact hγ
private theorem mca_bound{cap:ℕ}(room:cap+1≤Fintype.card K)
  (bound:MarkBound cap):
  mcaError (AffineLineGenerator K) IRSProfile.code radius ≤
   (cap:ENNReal)/(Fintype.card K:ENNReal):=by
 classical
 refine iSup_le fun U=> ?_
 rw[SampleableType.prEvent_uniformSample_eq_ofReal]
 change ENNReal.ofReal (((nativeBadSlopes U).card:ℝ)/Fintype.card K)≤_
 calc
  _≤ENNReal.ofReal ((cap:ℝ)/Fintype.card K):=by
   apply ENNReal.ofReal_le_ofReal
   exact div_le_div_of_nonneg_right (by exact_mod_cast native_cap room bound U) (by positivity)
  _=_:=by
   rw[ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_natCast,ENNReal.ofReal_natCast]
theorem claim_of_list_and_marks{lCap mCap:ℕ}
  (budget:mCap+lCap≤countBudget)
  (hList:CJ0.ScalarList A lCap)(hMarks:MarkBound mCap):
  ProtocolClaim 7119 246 769:=by
 have scalarRoom:mCap+1≤Fintype.card K:=by
  rw[Sol1.C64.native_field_card]
  have h:mCap≤countBudget:=by omega
  exact(Nat.add_le_add_right h 1).trans (by decide+kernel)
 have listRoom:(lCap+1)^2≤Fintype.card K:=by
  rw[Sol1.C64.native_field_card]
  have h:lCap≤countBudget:=by omega
  exact(pow_le_pow_left' (Nat.add_le_add_right h 1) 2).trans (by decide+kernel)
 have fieldBudget:(mCap+lCap)*2^128≤Fintype.card K:=by
  rw[Sol1.C64.native_field_card]
  exact(Nat.mul_le_mul_right _ budget).trans (by decide+kernel)
 have hNat:=ENat.toNat_le_of_le_natCast (CJ0.squared_lambda_le hList listRoom radius close_agreement_ge)
 have hL:((Code.Lambda (squaredCode:Set (I→ A16)) radius).toNat:ENNReal) /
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
 refine⟨?_, ?_,query_score⟩
 · exact Koala7114.admissible
 · change ToyProblem.certifiedGammaError IRSProfile.code queryRadius≤reductionTarget
   rw[←ENNReal.coe_le_coe,ToyProblem.coe_certifiedGammaError]
   calc
    _≤(mCap:ENNReal)/Fintype.card K+(lCap:ENNReal)/Fintype.card K:=
     add_le_add (mca_bound scalarRoom hMarks) hL
    _=((mCap+lCap:ℕ):ENNReal)/Fintype.card K:=by
     rw[←ENNReal.add_div,Nat.cast_add]
    _≤(1:ENNReal)/2^128:=hENN
    _=(reductionTarget:ENNReal):=by norm_num[reductionTarget,ProximityGap.prizeThreshold]
/-- The two remaining combinatorial estimates for the 71.11 profile. -/
theorem frontier
  (hl:CJ0.ScalarList 178286 9999999999999999)
  (hm:MarkBound 264980728111395088):
  ProtocolClaim 7119 246 769:=
 claim_of_list_and_marks (by decide+kernel) hl hm
end
end Koala7101.Protocol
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
namespace Koala73.Slices.Orbit.Sail.ChallisGrid7101
open Finset Koala73.Trim
end Koala73.Slices.Orbit.Sail.ChallisGrid7101
end
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Sail.ChallisGrid7101
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
local instance (priority:=high):DecidableEq I:=Classical.typeDecidableEq _
variable{r:I→K}{g:Decoders}{t u:Finset K}{d:ℕ}{S:Finset I}
def Present(r:I→K)(g:Decoders)(t:Finset K)(S:Finset I):Prop:=
 ∀z∈t,178286≤(S ∩ marks r (g z)).card
section
open Sail
attribute [local irreducible] Trim.width Trim.count Trim.supply
end
section
open Screen (OnCurve sees readErrors baseF shift_inj shift_ne)
open Koala73.Window (errors spanCost span_le)
variable{J:Type}{x:K→J→Generic}{B:Screen.Forms J}{G:ℕ→ Screen.Forms J}
def level(d:ℕ):=(178286-d)*(178286-d)
def price(e m n:ℕ):=178286*(e*m+spanCost e*n)
def priced(d e m n:ℕ):=price e m n+level d*(m+n)
theorem error_eq(h:OnCurve x g u B G d){z:K}(hz:z∈sees x B u)
  (hd:(g z).natDegree≤d):
  errors S (readErrors d r B G) (x z)=S \ marks r (g z):=by
 obtain⟨hu,hb⟩:=mem_filter.mp hz
 ext i
 simp only[errors,mem_sdiff,marks,mem_filter,mem_univ,true_and,
  Screen.value h hu hd,mul_ne_zero_iff,pow_ne_zero _ hb,ne_eq,(map_eq_zero_iff _ baseF.injective),
  sub_eq_zero,not_false_eq_true]
theorem separate(hg:Packet r g t d){y z:K}(hz:z∈t)(hy:y∈t)
  (hne:g z≠g y){H:Finset I}(hs:H⊆S ∩ marks r (g y))(hc:H.card=178286):
  178286-d≤(H ∩ (S \ marks r (g z))).card:=by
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
theorem active(hg:Packet r g t d)(hp:Present r g t S)(hd:d≤136304)(hs:u⊆t)
  (h:OnCurve x g u B G d)(hn:(sees x B u).Nonempty):
  ∃e,e+178286≤S.card∧ ∃z∈sees x B u, ∃q:Screen.Forms J,eval (x z) q≠0 ∧
   (∀(w:J→ℕ) m n,WeightCap w n B→(∀l≤d,WeightCap w (m+l*n) (G l)) →
    WeightCap w (price e m n) q) ∧
   ∀y∈sees x B u,g y≠g z→ q∈thick (x y) (level d):=by
 obtain⟨z,hz,hm⟩:=exists_max_image (sees x B u) (fun y=>(S \ marks r (g y)).card) hn
 have ht:∀y∈sees x B u,y∈t:=fun _ hy=>hs (mem_filter.mp hy).1
 have hh:∀y∈sees x B u,errors S (readErrors d r B G) (x y)=S \ marks r (g y):=
  fun y hy=>error_eq h hy (hg.degree y (ht y hy))
 have hmass:=hp _ (ht _ hz)
 obtain⟨H,hH,hc⟩:=exists_subset_card_eq hmass
 have he:(S \ marks r (g z)).card+178286≤S.card:=by
  have:=card_sdiff_add_card_inter S (marks r (g z))
  omega
 have hcount:(S \ marks r (g z)).card+d+(178286-d)≤S.card:=by omega
 have hsep:Disjoint H (errors S (readErrors d r B G) (x z)):=by
  rw[hh _ hz]
  exact disjoint_left.mpr fun _ hi hj=>(mem_sdiff.mp hj).2 (mem_inter.mp (hH hi)).2
 obtain⟨q,hq,hq',hq''⟩:=Window.cycle (c:=baseF ∘ r) (G:=G) (B:=B)
  shift_inj (fun i _=>shift_ne i)
  (congrArg Finset.card (hh z hz):(errors S (readErrors d r B G) (x z)).card =
   (S \ marks r (g z)).card)
  (mem_filter.mp hz).2 (by decide:0<178286) (Nat.sub_le 178286 d) hcount hc
  (hH.trans inter_subset_left) hsep
 refine⟨_,he,z,hz,q,hq,hq',?_⟩
 intro y hy hne
 unfold readErrors at hh
 refine hq'' (x y) (mem_filter.mp hy).2 ?_ ?_
 · rw[hh y hy]
   exact hm y hy
 rw[hh y hy]
 exact separate hg (ht y hy) (ht z hz) hne hH hc
theorem capture(hg:Packet r g t d)(hpres:Present r g t S)(hd:d≤136304)(hs:u⊆t)
  (h:OnCurve x g u B G d)(hn:(sees x B u).Nonempty)
  (hv:∀z, ∃y∈sees x B u,g y≠g z)
  (j:J)(hx:∀z,x z j=toGeneric (g z))
  (P:Ideal (Screen.Forms J))(hp:P.IsPrime)
  (hon:∀{q},q∈P→ ∀{z},z∈u→eval (x z) q=0):
  ∃e,e+178286≤S.card∧ ∃q:Screen.Forms J,q∉P∧(∀z∈u,q∈thick (x z) (level d)) ∧
   ∀(w:J→ℕ) m n,w j≤ m→ WeightCap w n B →
   (∀l≤d,WeightCap w (m+l*n) (G l))→ WeightCap w (priced d e m n) q:=by
 obtain⟨e,he,z,hz,q,hq,hw,hm⟩:=ChallisGrid7101.active hg hpres hd hs h hn
 let f:=(MvPolynomial.X j-C (x z j))*B
 refine⟨e,he,q*f^(level d), ?_, ?_, ?_⟩
 · intro ht'
   have hf:=hp.mem_of_pow_mem _ ((hp.mem_or_mem ht').resolve_left
    (fun hh=>hq (hon hh (mem_filter.mp hz).1)))
   obtain⟨y,hy,hy'⟩:=hv z
   have hyz:=hon hf (mem_filter.mp hy).1
   unfold f at hyz
   rw[map_mul,map_sub,eval_X,eval_C,hx,hx] at hyz
   exact hy' (injGeneric (sub_eq_zero.mp ((mul_eq_zero.mp hyz).resolve_right (mem_filter.mp hy).2)))
 · intro y hy
   by_cases hf:eval (x y) f=0
   · have hu:f∈thick (x y) 1:=by rw[thick_one,aeval_eq_eval,hf]
     exact Ideal.mul_mem_left _ _ (thick_pow (x y) _ (Ideal.pow_mem_pow hu _))
   have ht':eval (x y) B≠0:=
    fun hb=>hf (by unfold f;rw[map_mul,hb,mul_zero])
   have hne:g y≠g z:=
    fun hh=>hf (by unfold f;rw[map_mul,map_sub,eval_X,eval_C,hx,hx,hh,sub_self,zero_mul])
   exact Ideal.mul_mem_right _ _ (hm y (mem_filter.mpr ⟨hy,ht'⟩) hne)
 intro w m n hj hb hG
 have hl:WeightCap w m (MvPolynomial.X j-C (x z j)):=
  ((WeightCap.var (w:=w) _).mono hj).sub ((WeightCap.const _).mono (Nat.zero_le _))
 exact(hw w m n hb hG).mul ((hl.mul hb).pow _)
end
section
open Sail
variable{V:Cloud g t}{i:Sail.J}{p:Series}
end
end Koala73.Slices.Orbit.Sail.ChallisGrid7101
end
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
open Twin
variable{u:Words}{f g:Decoders}{s t:Finset K}
variable{w:K}{J:Finset I}
namespace Sail.ChallisGrid7101
local instance (priority:=high):DecidableEq I:=Classical.typeDecidableEq _
end Sail.ChallisGrid7101
end Koala73.Slices.Orbit
end
end
/- HemlockGrid71 -/
section
noncomputable section
namespace Koala73.Slices.Orbit.Sail.Hemlock7101
open Finset Koala73.Trim
theorem load_cost:width 77 242 (count 77 185)=18068114:=by
 have hh:=charged (W:=77) (B:=242) (m:=185)
 rw[show tally 77 (debit 77 242 185)=36136228 by decide+kernel] at hh
 omega
theorem zero_degree:width 77 242 (supply (185*178286) 0)=10522223865920:=by
 have hh:=earned (E:=185*178286) (d:=0) (by decide:77≤242) (by decide)
 rw[show tally 77 (credit 242 (185*178286) 0)=21044447731840 by decide+kernel] at hh
 omega
theorem one_degree:width 77 242 (supply (185*178286) 1)=10522179326100:=by
 have hh:=earned (E:=185*178286) (d:=1) (by decide:77≤242) (by decide)
 rw[show tally 77 (credit 242 (185*178286) 1)=21044358652200 by decide+kernel] at hh
 omega
theorem slope_cost(d:ℕ):
  10522223865920≤width 77 242 (supply (185*178286) d)+d*44539820:=by
 have hstep (i b c:ℕ) (hi:i+b+c≤185*178286):
   supply (185*178286) 0 i b c+d*supply (185*178286) 1 i b c ≤
    supply (185*178286) d i b c+d*supply (185*178286) 0 i b c:=by
  unfold supply
  rw[zero_mul,Nat.sub_zero,one_mul,Nat.mul_sub]
  have:=Nat.mul_le_mul_left d (by omega:i+b+c≤185*178286+(b+2*c))
  omega
 have hh:width 77 242 (supply (185*178286) 0)+d*width 77 242 (supply (185*178286) 1) ≤
   width 77 242 (supply (185*178286) d)+d*width 77 242 (supply (185*178286) 0):=by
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
 rw[zero_degree,one_degree] at hh
 omega
theorem site_price{n d:ℕ}(hd:d≤135438)(hs:n+d≤382938):
  n*width 77 242 (count 77 185)<width 77 242 (supply (185*178286) d):=by
 rw[load_cost]
 have:=slope_cost d
 omega
end Koala73.Slices.Orbit.Sail.Hemlock7101
end
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Sail.Hemlock7101
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
local instance (priority:=high):DecidableEq I:=Classical.typeDecidableEq _
variable{r:I→K}{g:Decoders}{t u:Finset K}{d:ℕ}{S:Finset I}
open ChallisGrid7101 (Present)
section
open Sail
attribute [local irreducible] Trim.width Trim.count Trim.supply
theorem shortened(h:Packet r g t d)(hm:Present r g t S)
  (hd:127607≤d)(hu:d≤135438)(hs:S.card+d≤382938):
  ∃(V:Cloud g t), ∃i p,Regular V i p:=by
 let x: ↥S→K:=fun i=>P1.node i.val
 let y: ↥S→K:=fun i=>r i.val
 have hx:Function.Injective x:=fun i j h=>Subtype.ext (P1.node.injective h)
 obtain⟨p,hp,hc,hv⟩:=Trim.equation (m:=185) (n:=178286) (d:=d) (W:=77) (B:=242)
  x y hx (by omega) (by decide) (by decide)
  (by rw[Fintype.card_coe];exact site_price hu hs)
 have hh:=fee_simple hc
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
 have he:gen p∈V.locus:=by
  apply V.identity (hh.mapped toGeneric) (by decide)
  intro z hz
  rw[to_curve,ht z (V.sub hz),map_zero]
 exact⟨V,reduce V ((map_ne_zero_iff _ (MvPolynomial.map_injective _ injGeneric)).mpr hp)
  he hh _ le_rfl⟩
end
section
open Screen (OnCurve sees readErrors baseF shift_inj shift_ne)
open Koala73.Window (errors spanCost span_le)
theorem quote_ok{e:ℕ}(he:e+178286≤S.card)
  (hd:127607≤d)(hu:d≤135438)(hs:S.card+d≤382938):
  ChallisGrid7101.priced d e 18634 37268<Sail.budget*ChallisGrid7101.level d:=by
 have hr:3*(e+1)≤5*(178286-d):=by omega
 have ht:9*(e*e)+18*e+9≤25*ChallisGrid7101.level d:=by
  calc
   _=3*(e+1)*(3*(e+1)):=by ring
   _≤5*(178286-d)*(5*(178286-d)):=Nat.mul_le_mul hr hr
   _=25*ChallisGrid7101.level d:=by unfold ChallisGrid7101.level;ring
 have hh:=span_le e
 have hp:0<ChallisGrid7101.level d:=by
  unfold ChallisGrid7101.level
  exact Nat.mul_pos (by omega) (by omega)
 unfold ChallisGrid7101.priced ChallisGrid7101.price Sail.budget
 omega
end
section
open Sail
variable{V:Cloud g t}{i:Sail.J}{p:Series}
theorem exclude(h:Regular V i p)(hg:Packet r g t d)(hp:Present r g t S)
  (hd:127607≤d)(hu:d≤135438)(hs:S.card+d≤382938):False:=by
 let G:=fun j=>reader h j j
 have hv:Screen.OnCurve (atJet g) g V.labels (gate i p) G d:=
  fun _ hz _ hj=>reader_apply h le_rfl (hj.trans_lt (by omega)) hz
 have hx (z:K):atJet g z 0=toGeneric (g z):=by
  change toGeneric (jet g z 0)=_
  rw[jet0]
 obtain⟨e,he,q,hn,hq,hw⟩:=ChallisGrid7101.capture hg hp (by omega) V.sub
  hv (has_live h) (varied h) 0 hx V.locus V.prime (fun hy _ hz=>V.on hy hz)
 have hc:Bound (ChallisGrid7101.priced d e 18634 37268) q:=by
  intro k
  exact hw (cost k) 18634 37268 (by unfold cost colour;split<;>simp[wt]) (gate_cost h k)
   (fun _ _=>reader_cost h le_rfl k)
 obtain⟨Q,hQ,hgQ⟩:=lift_cost hc V.c
 have hm:=V.dense.graph_mod V.one_lt V.large Q
 rw[hgQ] at hm
 have hpos:0<ChallisGrid7101.level d:=by
  unfold ChallisGrid7101.level
  exact Nat.mul_pos (by omega) (by omega)
 apply hn
 have hr:Q∈V.P:=by
  refine V.dense.impose_relative V.pay_pos hpos hm ?_ ?_
  · intro x hu'
    obtain⟨z,hz,y,rfl,hh⟩:=V.labelled x hu'
    change pull wt V.c q∈(thick (segPoint group y) (ChallisGrid7101.level d)).comap (lineLift group)
    refine seg_back_thick (b:=group) (x:=y) (n:=ChallisGrid7101.level d) (thick_pull wt V.c y ?_)
    rw[hh]
    exact hq z hz
  · exact_mod_cast hQ.trans_lt (quote_ok he hd hu hs)
 change lineLift group (pull wt V.c q)∈V.P
 simpa only[sub_sub_cancel] using V.P.sub_mem hr hm
theorem grid(hg:Packet r g t d)(hp:Present r g t S)
  (hd:127607≤d)(hu:d≤135438):382938<S.card+d:=by
 by_contra! hs
 obtain⟨V,i,p,h⟩:=shortened hg hp hd hu hs
 exact Hemlock7101.exclude h hg hp hd hu hs
end
end Koala73.Slices.Orbit.Sail.Hemlock7101
end
end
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
namespace Koala7101.Slices
open Polynomial ProximityPrize.Benchmark FrobeniusLocator Koala7101.Protocol
noncomputable section
open scoped Classical
abbrev Decoders:=K→ Polynomial K
def err(u:Words)(f:Decoders)(a:K)(i:I):K:=
 eval (P1.node i) (f a)-(u 0 i+a*u 1 i)
def zeros(u:Words)(f:Decoders)(a:K):Finset I:=
 Finset.univ.filter fun i=>err u f a i=0
structure Family(u:Words) (f:Decoders) (s:Finset K):Prop where
 deg:∀a∈s,(f a).degree<(P1.k:WithBot ℕ)
 mass:∀a∈s,A≤(zeros u f a).card
 bad:∀a∈s, ¬ (ExtendsOn P1.node (u 0) P1.k (zeros u f a) ∧
           ExtendsOn P1.node (u 1) P1.k (zeros u f a))
variable{u:Words}{f:Decoders}{s t:Finset K}
theorem family_of_marks(u:Words)(s:Finset K)
  (h:∀a∈s,Nonempty (P1.BadMarkAt A u a)):
  ∃f,Family u f s:=by
 let f:Decoders:=fun a=>if ha:a∈s then (h a ha).some.decoder else 0
 have hsub (a:K) (ha:a∈s):(h a ha).some.support⊆zeros u f a:=by
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,sub_eq_zero.mpr (by
   dsimp[f];rw[dite_eq_left ha];exact(h a ha).some.hits i hi)⟩
 refine⟨f, ?_,fun a ha=>(h a ha).some.agreement.trans (Finset.card_le_card (hsub a ha)), ?_⟩
 · intro a ha
   dsimp[f]
   rw[dite_eq_left ha]
   exact(h a ha).some.degree
 · rintro a ha ⟨⟨p,hp,ep⟩,⟨q,hq,eq⟩⟩
   exact(h a ha).some.nonjoint ⟨⟨p,hp,fun i hi=>ep i (hsub a ha hi)⟩,
    ⟨q,hq,fun i hi=>eq i (hsub a ha hi)⟩⟩
end
end Koala7101.Slices
end
section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable{u:Words}{f g h:Decoders}{s t:Finset K}{a b n:ℕ}
open Twin
variable{P Q R:Form3}{z:K}{i:I}
variable{E:Type} [CommRing E]
open Koala73.Square
theorem nmb5{m n:ℕ}(hs:173500000000000000≤ m)(hj:n≤83858):
  8+p*8+n*(1+p*1)≤ m-173316889118321015:=
 le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _)
   ((show 8+p*8+83858*(1+p*1)≤173500000000000000-173316889118321015 by decide+kernel).trans
    (Nat.sub_le_sub_right hs 173316889118321015))
end Koala73.Slices.Orbit
end
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable{u:Words}{f g h:Decoders}{s t:Finset K}{a b n:ℕ}
open Twin
variable{P Q R:Form3}{z:K}{i:I}
variable{E:Type} [CommRing E]
open Koala73.Square
theorem nmb6(h₀:Koala7101.Slices.Family u f s)(hsize:173500000000000000≤ s.card):
  ∃t⊆s, ∃P Q R,173316889118321015≤t.card∧Marked u f t P Q R:=by
 have h:Family u f s:=
  ⟨h₀.deg,fun z hz=>(show 176547≤178286 by decide).trans (h₀.mass z hz),h₀.bad⟩
 obtain⟨e,he,hcard⟩:=Finset.exists_subset_card_eq
  (show criticalSize≤ s.card from le_trans Dp hsize)
 have hh:Critical u f e:=critical_of_size (h.sub he) hcard
 obtain⟨G,P,Q,R,hg,hg',hr,he⟩:=Twin.nw4E hh h
 have hbase:=nC6s (le_trans Dp hsize)
 obtain⟨v,hvsub,hv,h₁⟩:=nd8G (b:=133021931750570104) (n:=8+p*8) h hg hg' hr he univ (fun i _↦mem_univ i)
  hbase le_rfl (fun i↦hr.cost u i s)
 obtain⟨z,hz⟩:=card_pos.mp (lt_of_lt_of_le Dp hv)
 let J:=univ \ zeros u f z
 have hj:J.card≤83858:=by
  unfold J
  rw[card_sdiff_of_subset (subset_univ _),card_univ,IRSProfile.card_index]
  have hv:178286≤(zeros u f z).card:=h₀.mass z (hvsub hz)
  exact(Nat.sub_le_sub_left hv 262144).trans (by decide+kernel)
 have hs (i:I) (hi:defect u P Q R i≠0):i∈J:=
  mem_sdiff.mpr ⟨mem_univ _,fun hm↦hi (h₁.marked z hz i hm)⟩
 have hb:=nmb5 hsize hj
 obtain⟨t,ht,hm,hm'⟩:=nd8G (b:=173316889118321015) (n:=1+p*1) h hg hg' hr he J hs hb Dp
  (fun i↦precise_cost h₁ i s)
 exact⟨t,ht,P,Q,R,hm,hm'⟩
end Koala73.Slices.Orbit
end
end
section
set_option maxHeartbeats 1800000
/- HemlockLarge71 -/
section
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Hemlock7101
open Geometry Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p)
open scoped Classical
open Twin Koala73.Polar Chord
local instance (priority:=high):DecidableEq I:=Classical.typeDecidableEq _
variable{g F:Decoders}{t:Finset K}{a:ℕ}
variable{w:K}{B V:Polynomial K}{r:I→K}{S:Finset I}
theorem restrict_works{P:Post K}{c:ℕ}{Y₀:Finset K}
  (h:Works P c arena t g)(hy:Y₀⊆arena):Works P c Y₀ t g:=by
 have hw:nodes Y₀∣nodes arena:=prod_dvd_prod_of_subset _ _ _ hy
 exact⟨h.nonzero,h.free.of_isCoprime_of_dvd_right hw,h.first,h.second,h.clean,h.residue⟩
theorem on_grid(h:Chord r g t B V F a w)
  (hp:∀z∈t,178286≤(S ∩ marks r (g z)).card)
  {Y₀ L:Finset K}(hy:S.image (P1.node:I→K)⊆Y₀)(hl:L⊆t):
  ∃U:Polynomial K,Instance Y₀ U g L 178286 (131071+B.natDegree-a):=by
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
theorem large_pole{e:ℕ}(h:Chord r g t B V F a w)
  (ht:173268438984718289≤t.card)
  (hp:∀z∈t,178286≤(S ∩ marks r (g z)).card)
  (hb:4368≤B.natDegree)(hb':B.natDegree+a≤15091)
  (hd:127607≤131071+B.natDegree-a)
  (he:e=0)
  (hs:S.card≤247500+a+e):False:=by
 have hi:S.image (P1.node:I→K)⊆arena:=image_mono _ (subset_univ S)
 have hn:247500+a+e≤arena.card:=by rw[size_arena];omega
 obtain⟨Y₀,hy,hy',hc⟩:=exists_subsuperset_card_eq hi (card_image_le.trans hs) hn
 obtain⟨L,hl,hcard⟩:=exists_subset_card_eq ht
 obtain⟨U,hU⟩:=on_grid h hp hy hl
 obtain⟨H,q,hq⟩:=profile hb hb' hd he
 have hv:Fintype.card K=Box71.fieldSize73:=Sol1.C64.native_field_card
 have hD:(secondary B V F w).D.natDegree=(primary B V F w).D.natDegree:=
  turn_degree _
 have hT:L.Nonempty:=card_pos.mp (by omega)
 have hq':Pin71.Profile p (Fintype.card K) L.card Y₀.card
   (primary B V F w).D.natDegree 178286 (131071+B.natDegree-a)
   39 54 (39*178286+108*B.natDegree) H 600000000 q:=by
  rw[hv,hcard,hc]
  exact hq
 have hI:Pin71.Impossible K p:=Pin71.impossible
 exact hI hU (restrict_works (h.primary_works hl) hy')
  (restrict_works (h.secondary_works hl) hy') h.sep h.primary_fast h.secondary_fast
  hD (by decide:0<54) hT hq'
end Koala73.Slices.Orbit.Hemlock7101
end
end
section
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
open Twin
variable{u:Words}{f g:Decoders}{s t:Finset K}
variable{w:K}{J:Finset I}
/- HemlockFinal71 -/
section
namespace Hemlock7101
local instance (priority:=high):DecidableEq I:=Classical.typeDecidableEq _
theorem joint{r:I→K}{F:Decoders}{B V:Polynomial K}{a:ℕ}
  (h:Chord r g t B V F a w)(ht:173268438984718289≤t.card)
  (hm:∀z∈t,178286≤(zeros u f z).card)
  (hx:∀z∈t,zeros u f z⊆marks r (g z))
  (ho:∀z∈t,zeros u f z⊆univ \ J):
  J.card+a≤14643∧B.natDegree+a≤15091:=by
 have hb:=h.scale_joint (by omega)
 have hd:127607≤131071+B.natDegree-a:=by have:=h.price;omega
 have hp:Sail.ChallisGrid7101.Present r g t (univ \ J):=by
  intro z hz
  exact(hm z hz).trans (card_le_card (subset_inter (ho z hz) (hx z hz)))
 refine⟨?_,hb⟩
 by_contra! hj
 have hlen:(univ \ J).card≤247500+a+0:=by
  rw[card_sdiff_of_subset (subset_univ _),card_univ,IRSProfile.card_index]
  omega
 by_cases hbig:4368≤B.natDegree
 · exact large_pole (S:=univ \ J) h ht hp hbig hb hd rfl hlen
 have ht':=Sail.Hemlock7101.grid h.toPacket hp hd (by omega)
 omega
end Hemlock7101
end
/- MereSlope71 -/
section
namespace Hemlock7101
local instance (priority:=high) mereDecidableI:DecidableEq I:=Classical.typeDecidableEq _
theorem mere_pass(hf:Koala7101.Slices.Family u f s)
  (hsize:264980728111395089≤ s.card):
  ∃S⊆s, ∃P Q R,Marked u f S P Q R ∧
   ∃U⊆S,264940000000000000≤U.card∧ ∀z∈U,Clear P Q z:=by
 obtain⟨s',hs',P,Q,R,hm,h₁⟩:=nmb6 hf (by omega)
 obtain⟨t,ht,ht',hc⟩:=nmb3 h₁ hm
 obtain⟨w,hw⟩:=card_pos.mp (lt_of_lt_of_le Dp ht')
 let T:Tower u f s' t P Q R w:=
  ⟨h₁,ht,le_trans Dp ht',hc,hw,fun z hz=>
   (common_denom h₁ (ht hz) (hc z hz) (fun c=>divide h₁ (ht hz) (hc z hz) c w)).some⟩
 obtain⟨T'⟩:=descend T
 obtain⟨C₁⟩:=conductor T'
 obtain⟨G,H⟩:=Kernel.minimum C₁
 obtain⟨D,hD⟩:=G.basis
 obtain⟨r,g,hp,he,hh⟩:=G.fixed_list_full hD
 have hch:=G.chord H hD hp he
 let J:=univ.filter fun i:I=>defect u P Q R i≠0
 have hJ (i:I) (h:defect u P Q R i≠0):i∈J:=mem_filter.mpr ⟨mem_univ _,h⟩
 have ho (z:K) (hz:z∈t):zeros u f z⊆univ \ J:=by
  intro i hi
  exact mem_sdiff.mpr ⟨mem_univ _,fun h=>(mem_filter.mp h).2 (h₁.marked z (ht hz) i hi)⟩
 obtain⟨hj,hb⟩:=joint hch ht' (fun z hz=>hf.mass z (hs' (ht hz))) hh ho
 have hwidth:=G.toll_floor D
 have hj':J.card+widthPair P Q≤33699:=by
  rw[width_eq h₁]
  omega
 have h:Family u f s:=
  ⟨hf.deg,fun z hz=>(show 176547≤178286 by decide).trans (hf.mass z hz),hf.bad⟩
 obtain⟨S,hS,hcard,hmark⟩:=Challis71.restore_marked h₁ h (by omega) hJ hj'
 obtain⟨U,hU,hcost,hgood⟩:=Challis71.clear_cost G S
 refine⟨S,hS,P,Q,R,hmark,U,hU,?_,hgood⟩
 have h₀:J.card+(degreeOf 0 P-G.B.natDegree)≤14643:=by omega
 rw[show 1+p*1=2130706434 by decide+kernel] at hcard hcost
 omega
end Hemlock7101
theorem np6M(h:Koala7101.Slices.Family u f s)
  (hsize:264980728111395089≤ s.card):
  ∃r g t B V F a w,Chord r g t B V F a w∧264940000000000000≤t.card ∧
   ∀z∈t,178286≤(marks r (g z)).card:=by
 obtain⟨s',hs',P,Q,R,h₁,t,ht,ht',hc⟩:=Hemlock7101.mere_pass h hsize
 obtain⟨w,hw⟩:=card_pos.mp (lt_of_lt_of_le Dp ht')
 let T:Tower u f s' t P Q R w:=
  ⟨h₁,ht,le_trans Dp ht',hc,hw,fun z hz=>
   (common_denom h₁ (ht hz) (hc z hz) (fun c=>divide h₁ (ht hz) (hc z hz) c w)).some⟩
 obtain⟨T'⟩:=descend T
 obtain⟨C₁⟩:=conductor T'
 obtain⟨G,H⟩:=Kernel.minimum C₁
 obtain⟨D,hD⟩:=G.basis
 obtain⟨r,g,hp,he,hh⟩:=G.fixed_list_full hD
 refine⟨_,_,_,_,_,_,_,_,G.chord H hD hp he,ht',fun z hz=> ?_⟩
 exact(h.mass z (hs' (ht hz))).trans (card_le_card (hh z hz))
end
end Koala73.Slices.Orbit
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
namespace Koala73.Polar.Full7101
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 22000
open Finset
def scan(u q:ℕ):Bool:=
 (List.range 45).all fun k=>(List.range (45-k)).all fun j=>
  decide (k*(k*262144+2*u*k+2*k*(30*178286-j*(131071-u))
   - k*k*(131071-u)-262144*Quota71.loss k (30-j))≤q)
theorem of_scan{u q:ℕ}(h:scan u q=true):
  Pin71.Quota 44 30 262144 u 178286 (131071-u) q:=by
 intro k j _ hkj
 have h₁:=List.all_eq_true.mp h k (List.mem_range.mpr (by omega))
 exact of_decide_eq_true (List.all_eq_true.mp h₁ j (List.mem_range.mpr (by omega)))
theorem below{u q b a:ℕ}(hu:b+a≤u)
  (hc:Pin71.Quota 44 30 262144 u 178286 (131071-u) q):
  Pin71.Quota 44 30 262144 b 178286 (131071+b-a-2*b) q:=by
 have hb:b≤u:=by omega
 have hd:131071-u≤131071+b-a-2*b:=by omega
 intro k j hk hkj
 refine le_trans ?_ (hc k j hk hkj)
 apply Nat.mul_le_mul_left
 have h₁:=Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2 hb)
 have h₂:=Nat.mul_le_mul_left (2*k)
  (Nat.sub_le_sub_left (Nat.mul_le_mul_left j hd) (30*178286))
 have h₃:=Nat.mul_le_mul_left (k*k) hd
 omega
theorem toll_c(n H:ℕ):toll 44 H n 30 0=465*n*(H+1):=by
 rw[toll_formula,mul_zero,add_zero,show(∑i:Fin 30,(30-i.val))=465 by decide+kernel]
theorem toll_p(b H p:ℕ)(h:44*p≤H):
  feeFast 44 H b 44 p=990*b*(H+1)+15180*b*p:=
 fast_exact (t:=14190) h Kq Kq Kq
theorem supply_lower(E d H:ℕ):
  45*E*(H+1)≤ supply 44 E d H+990*d*(H+1):=
 supply_floor (M:=44) Kq E d H
theorem room_enough(b a H:ℕ)
  (hh:44*2130706433≤H)
  (hc:465*262144*(H+1)+(990*b*(H+1)+15180*b*1+
    (990*b*(H+1)+15180*b*2130706433))+990*(131071+b-a)*(H+1) <
    45*(30*178286+2*44*b)*(H+1)):
  fastSpace 44 (30*178286+2*44*b) (131071+b-a) H 262144 30 b 44 1 b 2130706433:=by
 rw[fastSpace,toll_c,toll_p b H 1 (by omega),toll_p b H _ hh]
 exact Nat.add_lt_add_iff_right.mp (hc.trans_le (supply_lower ..))
theorem nz8h:Pin71.Quota 44 30 262144 11359 178286 (131071-11359) 1666350246:=
 of_scan Kq
theorem nz8i:Pin71.Quota 44 30 262144 11435 178286 (131071-11435) 1671067794:=
 of_scan Kq
theorem scan15091:Pin71.Quota 44 30 262144 15091 178286 (131071-15091) 1898751896:=
 of_scan Kq
theorem covers{b a:ℕ}(hl:11358≤b+a)(hu:b+a≤15091):
  ∃H q,Pin71.Profile 2130706433 Box71.fieldSize73 250220000000000000 262144 b 178286
   (131071+b-a) 30 44 (30*178286+2*44*b) H 500000000 q:=by
 by_cases case11436:11436≤b+a
 · refine⟨1057543926242,1898751896,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,
    ?_,?_,by decide,?_,?_,below (by omega) scan15091,by decide,?_,?_,?_,?_⟩ <;>
    (try simp only[Box71.fieldSize73])<;>omega
 by_cases case11360:11360≤b+a
 · refine⟨1338126017352,1671067794,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,
    ?_,?_,by decide,?_,?_,below (by omega) nz8i,by decide,?_,?_,?_,?_⟩ <;>
    (try simp only[Box71.fieldSize73])<;>omega
 refine⟨1344758374830,1666350246,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,
   ?_,?_,by decide,?_,?_,below (by omega) nz8h,by decide,?_,?_,?_,?_⟩ <;>
   (try simp only[Box71.fieldSize73])<;>omega
end Koala73.Polar.Full7101
end Upper7101
section Reduction7101
/- Reduction of the 71.11 target to a scalar estimate and the remaining chord range. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p)
open scoped Classical
open Twin Koala73.Polar Chord
namespace Hemlock7101
local instance (priority:=high):DecidableEq I:=Classical.typeDecidableEq _
variable{g F:Decoders}{t:Finset K}{a:ℕ}
variable{w:K}{B V:Polynomial K}{r:I→K}
theorem upper(h:Chord r g t B V F a w)
  (ht:250220000000000000≤t.card)
  (hm:∀z∈t,178286≤(marks r (g z)).card):
  B.natDegree+a≤11357:=by
 by_contra! hbig
 obtain⟨H,q,hq⟩:=Full7101.covers (by omega) (h.scale_joint (by omega))
 obtain⟨L,hl,hcard⟩:=exists_subset_card_eq ht
 have hp:∀z∈t,178286≤(univ ∩ marks r (g z)).card:=by simpa using hm
 obtain⟨U,hU⟩:=on_grid h hp (Y₀:=arena) (by exact Subset.rfl) hl
 have hv:Fintype.card K=Box71.fieldSize73:=Sol1.C64.native_field_card
 have hD:(secondary B V F w).D.natDegree=(primary B V F w).D.natDegree:=
  turn_degree _
 have hT:L.Nonempty:=card_pos.mp (by omega)
 have hc:Pin71.Profile p (Fintype.card K) L.card arena.card
   (primary B V F w).D.natDegree 178286 (131071+B.natDegree-a)
   30 44 (30*178286+2*44*B.natDegree) H 500000000 q:=by
  rw[hv,hcard,size_arena]
  exact hq
 have hI:Pin71.Impossible K p:=Pin71.impossible
 exact hI hU (h.primary_works hl) (h.secondary_works hl) h.sep h.primary_fast h.secondary_fast
  hD (by decide:0<44) hT hc
theorem positive(hl:CJ0.ScalarList 178286 9999999999999999)
  (h:Chord r g t B V F a w)(ht:250220000000000000≤t.card)
  (hm:∀z∈t,178286≤(marks r (g z)).card):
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
def Exclusion:Prop:=
 ∀(r:I→K) (g:Decoders) (t:Finset K) (B V:Polynomial K) (F:Decoders)
  (a:ℕ)(w:K),Chord r g t B V F a w→264940000000000000≤t.card →
  (∀z∈t,178286≤(marks r (g z)).card) →
  a<B.natDegree→B.natDegree+a≤11357→False
theorem reduction(hl:CJ0.ScalarList 178286 9999999999999999)
  (hc:Exclusion):ProtocolClaim 7119 246 769:=by
 apply Koala7101.Protocol.frontier hl
 intro u s hs
 by_contra! hcard
 obtain⟨f,hf⟩:=Koala7101.Slices.family_of_marks u s hs
 obtain⟨r,g,t,B,V,F,a,w,h,ht,hm⟩:=np6M hf hcard
 exact hc r g t B V F a w h ht hm (positive hl h (by omega) hm) (upper h (by omega) hm)
end Hemlock7101
end Koala73.Slices.Orbit
end
end Reduction7101
end
section
set_option Elab.async false
set_option linter.all false
/- Adapted from eylonyogev’s 71.00 proof for the 178286 agreement threshold. -/
set_option linter.unusedSectionVars false
section
set_option autoImplicit false
section
set_option maxHeartbeats 900000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Paired7101
open Polynomial Koala73.Protocol
open scoped Classical
variable{r:I→K}{g F:Decoders}{t:Finset K}{B V:Polynomial K}{a b c:ℕ}{w:K}
theorem primitive(U W:Polynomial K)(hn:U≠0):
  ∃R A D:Polynomial K,IsCoprime A D∧U=R*A∧W=R*D ∧
  R.natDegree+P0.amplitudeDegree A D=P0.amplitudeDegree U W:=by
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
 unfold P0.amplitudeDegree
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
theorem amplitude:
  ∃R A D:Polynomial K,IsCoprime A D∧F w=R*A∧F 1-F 0=R*D ∧
   R.natDegree+P0.amplitudeDegree A D=a:=by
 have hn:F w≠0:=fun he=>h.safe _ h.anchor 0 (by rw[he,eval_zero])
 obtain⟨z,hz,hz'⟩:∃z∈t,z≠w:=by
  by_contra! hh
  have ht:=Finset.card_le_one.mpr (show ∀x∈t, ∀y∈t,x=y from
   fun x hx y hy=>(hh _ hx).trans (hh _ hy).symm)
  have:=h.large
  omega
 have he:C (z-w)*(F 1-F 0)=F z-F w:=by
  rw[h.affine z,h.affine w,map_sub]
  ring
 have hw:=natDegree_sub_le (F z) (F w)
 rw[←he,natDegree_C_mul (sub_ne_zero.mpr hz'),h.height _ hz,h.height _ h.anchor,max_self] at hw
 have hq:P0.amplitudeDegree (F w) (F 1-F 0)=a:=by
  rw[P0.amplitudeDegree,h.height _ h.anchor,max_eq_left hw]
 rw[←hq]
 exact primitive _ _ hn
end Koala73.Slices.Orbit.Paired7101
end
end
/- DualModel71 -/
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Paired7101
open Polynomial Koala73.Protocol
open scoped Classical
variable{r:I→K}{g F:Decoders}{t:Finset K}{B V:Polynomial K}{a b c:ℕ}{w:K}
structure Realizes(r:I→K) (B V:Polynomial K) (F:Decoders) (a:ℕ) (w:K)
  {u:Words}(M:P1.ModelAt 11357 u ∅):Prop where
 start:M.shift=w
 plane₀:M.pencil₀=0
 plane₁:M.pencil₁=0
 word:M.word=r
 norm:M.E=normalize B
 residue:M.Q+M.E*(V/M.E)=V
 amplitude:∀z,M.factor*M.amplitude z=F z
 fee:M.factor.natDegree+P0.amplitudeDegree M.A₀ M.A₁=a
theorem model(h:Chord r g t B V F a w)(hb:B.natDegree+a≤11357):
  ∃(u:Words) (M:P1.ModelAt 11357 u ∅),Realizes r B V F a w M:=by
 obtain⟨R,A,D,hcop,hA,hD,hfee⟩:=amplitude h
 let E:=normalize B
 let Q:=V%E
 have hn:E.Monic:=monic_normalize h.nonzero
 have hd:E∣B:=normalize_dvd_iff.mpr (dvd_refl B)
 have he:NoSites E:=fun i hi=>h.sites i (eval_eq_zero_of_dvd_of_eval_eq_zero hd hi)
 have hR:R∣F w:=⟨A,hA⟩
 have hr:NoSites R:=fun i hi=>h.safe _ h.anchor i (eval_eq_zero_of_dvd_of_eval_eq_zero hR hi)
 have hf:=(h.clean w h.anchor).of_isCoprime_of_dvd_left hd
 have hq:IsCoprime Q E:=by
  have hv:=h.slope.symm.of_isCoprime_of_dvd_right hd
  rw[←EuclideanDomain.mod_add_div V E] at hv
  exact hv.of_add_mul_left_left
 let u₁ (i:I):=(Q.eval (P1.node i)+R.eval (P1.node i)*D.eval (P1.node i)*r i) /
  E.eval (P1.node i)
 let u₀ (i:I):=(R.eval (P1.node i)*A.eval (P1.node i)*r i)/E.eval (P1.node i)-w*u₁ i
 let u:Words:= ![u₀,u₁]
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
 let M:P1.ModelAt 11357 u ∅ := {
  shift:=w,pencil₀:=0,pencil₁:=0
  pencil₀_degree:=by rw[degree_zero];exact WithBot.bot_lt_coe _
  pencil₁_degree:=by rw[degree_zero];exact WithBot.bot_lt_coe _
  E:=E,factor:=R,Q:=Q,A₀:=A,A₁:=D,word:=r
  word_fixed:=h.prime
  word_deleted:=fun i hi=>(Finset.notMem_empty i hi).elim
  E_monic:=hn,E_nodes:=he,factor_nodes:=fun i _=>hr i
  coprime_factor:=hf.of_isCoprime_of_dvd_right hR
  offset_proper:=degree_mod_lt _ hn.ne_zero,offset_reduced:=hq
  adjacent_coprime:=(h.sep.of_isCoprime_of_dvd_left hd).of_isCoprime_of_dvd_right (_root_.map_dvd turn hd)
  amplitudes_primitive:=hcop
  first_amplitude_unit:=hf.symm.of_isCoprime_of_dvd_left ⟨R,hA.trans (mul_comm ..)⟩
  height_bound:=by omega
  first_word:=fun i _=>h₀ i,second_word:=fun i _=>h₁ i }
 refine⟨u,M,rfl,rfl,rfl,rfl,rfl,EuclideanDomain.mod_add_div _ _,?_,hfee⟩
 intro z
 change R*(A+C (z-w)*D)=F z
 calc
  _=F w+C (z-w)*(F 1-F 0):=by rw[hA,hD];ring
  _=F z:=by rw[h.affine z,h.affine w,map_sub];ring
end Koala73.Slices.Orbit.Paired7101
end
end
section
set_option maxHeartbeats 1100000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Paired7101
/- DualJoint71 -/
section
open Polynomial Koala73.Protocol FrobeniusLocator
open scoped Classical
variable{r:I→K}{g F:Decoders}{t:Finset K}{B V:Polynomial K}{a b c:ℕ}{w:K}
variable{u:Words}{M:P1.ModelAt 11357 u ∅}
theorem code_bound{P:Polynomial K}(hp:P.degree<P0.k):P.natDegree≤131071:=by
 by_cases he:P=0
 · rw[he,natDegree_zero];decide
 exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt he).mpr hp)
theorem reduced_bound(M:P1.ModelAt 11357 u ∅):M.Q.natDegree≤M.E.natDegree:=by
 by_cases he:M.Q=0
 · rw[he,natDegree_zero];exact Nat.zero_le _
 exact(natDegree_lt_natDegree he M.offset_proper).le
theorem nojoint(H:Realizes r B V F a w M)(hb:0<B.natDegree)
  {S:Finset I}(hs:178286≤S.card):
  ¬(ExtendsOn P1.node (u 0) P0.k S∧ExtendsOn P1.node (u 1) P0.k S):=by
 rintro ⟨⟨P,hp,hx⟩,⟨Q,hq,hy⟩⟩
 let W:=M.A₀*Q-M.A₁*(P+C M.shift*Q)
 have hd:M.E*W=M.A₀*M.Q:=by
  apply sub_eq_zero.mp
  by_contra hn
  have hsz:S.card≤(M.E*W-M.A₀*M.Q).natDegree:=by
   apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hn P1.node.injective.injOn
   intro i hi
   have h0:=M.first_word i (Finset.notMem_empty _)
   have h1:=M.second_word i (Finset.notMem_empty _)
   rw[H.plane₀,eval_zero,sub_zero] at h0
   rw[H.plane₁,eval_zero,sub_zero] at h1
   simp only[W,eval_sub,eval_add,eval_mul,eval_C,hx i hi,hy i hi]
   linear_combination M.A₀.eval (P1.node i)*h1-M.A₁.eval (P1.node i)*h0
  have hmax:=M.height_bound
  unfold P0.amplitudeDegree at hmax
  have hc:(P+C M.shift*Q).natDegree≤131071:=
   (natDegree_add_le ..).trans (max_le (code_bound hp) ((natDegree_C_mul_le ..).trans (code_bound hq)))
  have hW:W.natDegree≤142428:=by
   apply(natDegree_sub_le ..).trans
   exact max_le (natDegree_mul_le.trans (by have:=code_bound hq;omega))
    (natDegree_mul_le.trans (by omega))
  have hq':=reduced_bound M
  have hu:(M.E*W-M.A₀*M.Q).natDegree≤153785:=by
   apply(natDegree_sub_le ..).trans
   exact max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega))
  omega
 have he:=(M.first_amplitude_unit.mul_left M.offset_reduced).symm.isUnit_of_dvd
  (show M.E∣M.A₀*M.Q from ⟨W,hd.symm⟩)
 have hz:=natDegree_eq_zero_of_isUnit he
 rw[H.norm,natDegree_normalize] at hz
 omega
end
/- DualMark71 -/
section
open Polynomial Koala73.Protocol
open scoped Classical
variable{r:I→K}{g F:Decoders}{t:Finset K}{B V:Polynomial K}{a b c:ℕ}{w z:K}
variable{u:Words}{M:P1.ModelAt 11357 u ∅}
variable(h:Chord r g t B V F a w)(H:Realizes r B V F a w M)
include H in
theorem overhead:M.overhead=(B.natDegree:ℤ)-a:=by
 have:=H.fee
 rw[P1.ModelAt.overhead,H.norm,natDegree_normalize]
 omega
include h H
theorem quotient(hz:z∈t):
  ∃P:Polynomial K,M.E*P=C (M.label z)*M.Q+M.factor*M.amplitude z*g z ∧
   P.degree<P0.k:=by
 have hd:M.E∣C (M.label z)*M.Q+M.factor*M.amplitude z*g z:=by
  rw[H.amplitude,P1.ModelAt.label,H.start]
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
 have hq:=(natDegree_C_mul_le (M.label z) M.Q).trans (reduced_bound M)
 have h₀:(M.factor*M.amplitude z*g z).natDegree≤131071+B.natDegree:=by
  rw[H.amplitude]
  apply natDegree_mul_le.trans
  rw[h.height z hz]
  have:=h.price
  have:=h.degree z hz
  omega
 have hm:=natDegree_add_le (C (M.label z)*M.Q) (M.factor*M.amplitude z*g z)
 rw[hP,natDegree_mul M.E_monic.ne_zero hn] at hm
 apply(natDegree_lt_iff_degree_lt hn).mp
 change P.natDegree<131072
 omega
theorem mark(hz:z∈t)(hm:178286≤(marks r (g z)).card):
  Nonempty (P1.MarkAt (A:=178286) M z (g z)):=by
 obtain⟨P,hP,hk⟩:=quotient h H hz
 have hh (i:I) (hi:i∈marks r (g z)):(g z).eval (P1.node i)=M.word i:=by
  rw[H.word]
  exact(Finset.mem_filter.mp hi).2
 have hh' (i:I) (hi:i∈marks r (g z)):P.eval (P1.node i)=u 0 i+z*u 1 i:=by
  apply mul_left_cancel₀ (M.E_nodes i)
  have he:=congrArg (fun T:Polynomial K=>T.eval (P1.node i)) hP
  simp only[P1.ModelAt.amplitude,P1.ModelAt.label,eval_mul,eval_add,eval_C,hh i hi] at he
  have h0:=M.first_word i (Finset.notMem_empty _)
  have h1:=M.second_word i (Finset.notMem_empty _)
  rw[H.plane₀,eval_zero,sub_zero] at h0
  rw[H.plane₁,eval_zero,sub_zero] at h1
  linear_combination he-h0-(z-M.shift)*h1
 let bad:P1.BadMarkAt 178286 u z:=⟨marks r (g z),P,hm,hk,hh',nojoint H h.width hm⟩
 refine⟨bad,by simp,h.fixed z hz,Or.inr ?_,hh,?_,?_⟩
 · rw[overhead H]
   change _≤(131072:ℤ)-1+_
   have:=h.degree _ hz
   have:=h.price
   omega
 · have he:=(h.clean z hz).symm.of_isCoprime_of_dvd_right
    (show M.E∣B from H.norm.symm ▸ normalize_dvd_iff.mpr (dvd_refl B))
   rw[←H.amplitude] at he
   exact he.of_mul_left_right
 · rw[P1.ModelAt.decoder,H.plane₀,H.plane₁,mul_zero,sub_zero,sub_zero]
   change M.E*P-_=_
   rw[hP,add_sub_cancel_left]
end
end Koala73.Slices.Orbit.Paired7101
end
end
end
noncomputable section
namespace Koala73.Slices.Orbit.Paired7101
open Koala73.Protocol
open scoped Classical
variable{r:I→K}{g F:Decoders}{t:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
theorem family(h:Chord r g t B V F a w)(hb:B.natDegree+a≤11357)
  (hm:∀z∈t,178286≤(marks r (g z)).card):
  ∃(u:Words) (M:P1.ModelAt 11357 u ∅) (U:P1.FamilyAt 178286 M t),
  Realizes r B V F a w M∧M.E.natDegree=B.natDegree ∧
  M.overhead=(B.natDegree:ℤ)-a∧U.scalar=g∧M.word=r:=by
 obtain⟨u,M,H⟩:=model h (by omega)
 let U:P1.FamilyAt 178286 M t:=
  ⟨g,fun z hz=>(mark h H hz (hm z hz)).some,h.inj⟩
 exact⟨u,M,U,H,by rw[H.norm,Polynomial.natDegree_normalize],overhead H,rfl,H.word⟩
end Koala73.Slices.Orbit.Paired7101
end
end
section
set_option Elab.async false
set_option linter.all false
/- Adapted from eylonyogev’s 71.00 proof for the 178460 agreement threshold. -/
set_option linter.unusedSectionVars false
/- RangeChart71 -/
/- Adapted from the earlier KoalaBear short-range proof. Use all of E for both pole blocks. -/
namespace Lower6960.SummitPoleChart
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 18000
noncomputable section
open Polynomial
open P1 (K I node twist p)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open scoped Polynomial
private def AdjacentChart{h A:ℕ} {u del}(M:P1.ModelAt h u del) {Γ}(F:P1.FamilyAt A M Γ)
  (H:Polynomial L):Prop:=
 let σ:=frobenius L p
 let H':=H.map σ
 H.Monic∧H.natDegree=M.E.natDegree∧H∣liftPoly M.E ∧
 H'.Monic∧H'.natDegree=M.E.natDegree∧H'∣liftPoly (M.E.map twist) ∧
 IsCoprime H H' ∧
 (∀i,H.eval (algebraMap K L (node i))≠0∧H'.eval (algebraMap K L (node i))≠0) ∧
 IsCoprime (liftPoly (M.Q*M.factor*M.A₀)) H ∧
 IsCoprime ((liftPoly (M.Q*M.factor*M.A₀)).map σ) H' ∧
 ∀γ∈Γ,
  let z:=algebraMap K L (M.label γ)
  let D:=liftPoly (M.factor*M.amplitude γ)
  let S:=liftPoly (F.scalar γ)
  IsCoprime D H∧IsCoprime (D.map σ) H' ∧
  H∣D*S+C z*liftPoly M.Q ∧
  H'∣D.map σ*S+C (z^p)*(liftPoly M.Q).map σ
private theorem adjacent_chart{h A:ℕ} {u del}(M:P1.ModelAt h u del)
  {Γ}(F:P1.FamilyAt A M Γ):∃H,AdjacentChart M F H:=by
 let φ:=algebraMap K L
 let σ:=frobenius L p
 have hsmall:M.E.natDegree≤(liftPoly M.E).natDegree:=by
  rw[liftPoly,natDegree_map]
 obtain⟨H,hm,hdeg,hd⟩:=K1_14.trim _ _ hsmall
 have hd':H.map σ∣liftPoly (M.E.map twist):=by
  change H.map σ∣liftPoly (M.E.map K1.twist)
  rw[K1_14.twist_lift]
  exact Polynomial.map_dvd σ hd
 have hcop:IsCoprime H (H.map σ):=by
  have ha:=M.adjacent_coprime.map (Polynomial.mapRingHom φ)
  exact(ha.of_isCoprime_of_dvd_left hd).of_isCoprime_of_dvd_right hd'
 have hunit:IsCoprime (liftPoly (M.Q*M.factor*M.A₀)) H:=
  (((M.offset_reduced.mul_left M.coprime_factor.symm).mul_left M.first_amplitude_unit).map
   (Polynomial.mapRingHom φ)).of_isCoprime_of_dvd_right hd
 refine⟨H,hm,hdeg,hd,hm.map σ,(natDegree_map σ).trans hdeg,hd',hcop, ?_,
  hunit,hunit.map (Polynomial.mapRingHom σ), ?_⟩
 · intro i
   have h₀:H.eval (φ (node i))≠0:=by
    intro hz
    have hb:(liftPoly M.E).eval (φ (node i))=0:=by
     obtain⟨J,hj⟩:=hd
     simp[hj,eval_mul,hz]
    exact M.E_nodes i (φ.injective (by simpa[liftPoly,φ] using hb))
   have hx:σ (φ (node i))=φ (node i):=by
    change φ (node i)^p=_
    rw[←map_pow,FrobeniusLocator.Native.native_domain_fixed]
   refine⟨h₀, ?_⟩
   rw[←hx,eval_map_apply]
   exact(map_ne_zero σ).mpr h₀
 · intro γ hγ
   let z:=M.label γ
   let B:=F.mark γ hγ
   have ha:IsCoprime (liftPoly (M.factor*M.amplitude γ)) H:=
    ((M.coprime_factor.symm.mul_left B.pole_unit).map
     (Polynomial.mapRingHom φ)).of_isCoprime_of_dvd_right hd
   have hid:M.E∣(M.factor*M.amplitude γ)*F.scalar γ+C z*M.Q:=
    ⟨M.decoder B.bad,by rw[←B.identity];ring⟩
   have hres:H∣liftPoly (M.factor*M.amplitude γ)*liftPoly (F.scalar γ) +
     C (φ z)*liftPoly M.Q:=by
    simpa only[liftPoly,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C]
     using hd.trans (Polynomial.map_dvd φ hid)
   have hfix:(liftPoly (F.scalar γ)).map σ=liftPoly (F.scalar γ):=by
    rw[←K1_14.twist_lift]
    exact congrArg liftPoly B.scalar_fixed
   refine⟨ha,ha.map (Polynomial.mapRingHom σ),hres, ?_⟩
   simpa only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,hfix,
    σ,frobenius_def] using (Polynomial.map_dvd σ hres)
private theorem chart_poles{h A:ℕ} {u del}(M:P1.ModelAt h u del)
  {Γ}(F:P1.FamilyAt A M Γ)(H:Polynomial L)(hH:AdjacentChart M F H):
  ∃D:PoleData M.E.natDegree,
   K1_14_1.poleProduct D=H*H.map (frobenius L p) ∧
   (∀i k,(D.block i).eval (nodeL k)≠0) ∧
   ∀γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ):=by
 let σ:=frobenius L p
 rcases hH with ⟨hm,hd,_,hm',hd',_,hcop,hnode,hdet,hdet',hmarks⟩
 let A₀:=liftPoly (M.factor*M.A₀)
 let B₀:=liftPoly (M.factor*M.A₁)
 let Q:=liftPoly M.Q
 have hdet0:IsCoprime (Q*A₀) H:=by
  simpa[Q,A₀,liftPoly,mul_assoc] using hdet
 have hdet1:IsCoprime (Q.map σ*A₀.map σ) (H.map σ):=by
  simpa[Q,A₀,liftPoly,mul_assoc,σ,Polynomial.map_mul] using hdet'
 let D:PoleData M.E.natDegree:=
  ⟨![H,H.map σ], ![Q,Q.map σ], ![A₀,A₀.map σ], ![B₀,B₀.map σ],
   Fin.forall_fin_two.mpr ⟨hm,hm'⟩,
   Fin.forall_fin_two.mpr ⟨hd,hd'⟩,
   hcop,Fin.forall_fin_two.mpr ⟨hdet0,hdet1⟩⟩
 refine⟨D,rfl, ?_, ?_⟩
 · intro i k
   fin_cases i
   · exact(hnode k).1
   · exact(hnode k).2
 · intro γ hγ i
   let z:=algebraMap K L (M.label γ)
   have hz:liftPoly (M.factor*M.amplitude γ)=A₀+(@Polynomial.C L _) z*B₀:=by
    simp[A₀,B₀,z,P1.ModelAt.amplitude,liftPoly,mul_add,mul_left_comm]
   obtain⟨h₀,h₁,hr₀,hr₁⟩:=hmarks γ hγ
   fin_cases i
   · change IsCoprime (A₀+(@Polynomial.C L _) z*B₀) H ∧
      H∣(A₀+(@Polynomial.C L _) z*B₀)*liftPoly (F.scalar γ)+(@Polynomial.C L _) z*Q
     rw[←hz]
     exact⟨h₀,hr₀⟩
   · have hσ:(liftPoly (M.factor*M.amplitude γ)).map σ =
       A₀.map σ+(@Polynomial.C L _) (z^p)*B₀.map σ:=by
      rw[hz,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C]
      rfl
     change IsCoprime (A₀.map σ+(@Polynomial.C L _) (z^p)*B₀.map σ) (H.map σ) ∧
      H.map σ∣(A₀.map σ+(@Polynomial.C L _) (z^p)*B₀.map σ)*liftPoly (F.scalar γ) +
       (@Polynomial.C L _) (z^p)*Q.map σ
     rw[←hσ]
     exact⟨h₁,hr₁⟩
theorem of_family{h A:ℕ} {u del}(M:P1.ModelAt h u del) {Γ}(F:P1.FamilyAt A M Γ):
  ∃D:PoleData M.E.natDegree,Nonempty (CRTLift D) ∧
   (∀j i,(D.block j).eval (nodeL i)≠0) ∧
   ∀γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ):=by
 obtain⟨H,chart⟩:=adjacent_chart M F
 obtain⟨D,_,regular,residues⟩:=chart_poles M F H chart
 exact⟨D,P0_10_1.crt_lift D,regular,residues⟩
end
end Lower6960.SummitPoleChart
section
set_option autoImplicit false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Paired7101
open Polynomial Koala73.Protocol K1_14 K1_14_1
open Soft.Twist (p σ)
open scoped Classical
variable{r:I→K}{g F:Decoders}{t:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
def twistAt(i:Fin 2):Polynomial K →+* Polynomial K:=
 if i=0 then RingHom.id _ else turn
def extAt(i:Fin 2):Polynomial K →+* Polynomial L:=
 (mapRingHom (algebraMap K L)).comp (twistAt i)
theorem extC(i:Fin 2)(z:K):extAt i (C z)=C (seedPair z i):=by
 fin_cases i
 · exact map_C _
 · change ((C z).map σ).map (algebraMap K L)=C ((algebraMap K L z)^p)
   rw[map_C,map_C]
   change C (algebraMap K L (z^p))=_
   rw[map_pow]
theorem extdeg(i:Fin 2)(Q:Polynomial K):(extAt i Q).natDegree=Q.natDegree:=by
 change ((twistAt i Q).map (algebraMap K L)).natDegree=_
 rw[natDegree_map_eq_of_injective (algebraMap K L).injective]
 unfold twistAt
 split
 · rfl
 exact turn_degree Q
variable(h:Chord r g t B V F a w)
include h in
theorem extfixed(i:Fin 2){z:K}(hz:z∈t):extAt i (g z)=liftPoly (g z):=by
 change (twistAt i (g z)).map _=_
 have e:twistAt i (g z)=g z:=by
  unfold twistAt
  split
  · rfl
  exact h.fixed z hz
 rw[e]
 rfl
def poles(h:Chord r g t B V F a w):PoleData B.natDegree where
 block i:=normalize (extAt i B)
 offset i:=extAt i V
 constant i:=extAt i (F w)
 slope i:=extAt i (F 1-F 0)
 monic i:=monic_normalize (fun he=>by
  have hx:=extdeg i B
  have hy:=h.width
  rw[he,natDegree_zero] at hx
  omega)
 degree i:=natDegree_normalize.trans (extdeg i B)
 coprime:=by
  have hc:IsCoprime (extAt 0 B) (extAt 1 B):=
   h.sep.map (mapRingHom (algebraMap K L))
  exact(hc.of_isCoprime_of_dvd_left (normalize_dvd_iff.mpr (dvd_refl _))).of_isCoprime_of_dvd_right
   (normalize_dvd_iff.mpr (dvd_refl _))
 determinant i:=by
  have he:=(h.slope.symm.mul_left (h.clean w h.anchor).symm).map (extAt i)
  rw[map_mul] at he
  exact he.of_isCoprime_of_dvd_right (normalize_dvd_iff.mpr (dvd_refl _))
theorem lifted(i:Fin 2)(z:K):
  residueAt (poles h) i (seedPair (z-w) i)=extAt i (F z):=by
 have he:F z=F w+C (z-w)*(F 1-F 0):=by
  rw[h.affine z,h.affine w,map_sub]
  ring
 rw[he,map_add,map_mul,extC]
 rfl
theorem pair{z:K}(hz:z∈t):MarkResidues (poles h) (z-w) (g z):=by
 intro i
 rw[lifted]
 refine⟨((h.clean z hz).symm.map (extAt i)).of_isCoprime_of_dvd_right
  (normalize_dvd_iff.mpr (dvd_refl _)),?_⟩
 have he:=map_dvd (extAt i) (h.residue z hz)
 rw[map_add,map_mul,extC,map_mul,extfixed h i hz,add_comm] at he
 exact normalize_dvd_iff.mpr he
end Koala73.Slices.Orbit.Paired7101
end
end
/- DualChart71 -/
section
set_option maxHeartbeats 1100000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Paired7101
open Polynomial Koala73.Protocol K1_14 K1_14_1
open Soft.Twist (p σ)
open scoped Classical
variable{r:I→K}{g F:Decoders}{t:Finset K}{B V:Polynomial K}{a b c:ℕ}{w:K}
def Chart(b:ℕ)(w:K)(g:Decoders)(t:Finset K):Prop:=
 ∃D:PoleData b,Nonempty (CRTLift D)∧(∀j i,(D.block j).eval (nodeL i)≠0) ∧
  ∀z∈t,MarkResidues D (z-w) (g z)
theorem restrict(D:PoleData b)(hc:c≤b)
  (hs:∀j i,(D.block j).eval (nodeL i)≠0)
  (hr:∀z∈t,MarkResidues D (z-w) (g z)):Chart c w g t:=by
 choose T hm hd hv using fun i=>K1_14.trim (D.block i) c (hc.trans_eq (D.degree i).symm)
 let Q:PoleData c:={
  block:=T,offset:=D.offset,constant:=D.constant,slope:=D.slope
  monic:=hm,degree:=hd
  coprime:=(D.coprime.of_isCoprime_of_dvd_left (hv 0)).of_isCoprime_of_dvd_right (hv 1)
  determinant:=fun i=>(D.determinant i).of_isCoprime_of_dvd_right (hv i) }
 refine⟨Q,P0_10_1.crt_lift Q,?_,?_⟩
 · exact fun j i h=>hs j i (eval_eq_zero_of_dvd_of_eval_eq_zero (hv j) h)
 intro z hz j
 obtain⟨ha,hb⟩:=hr z hz j
 exact⟨ha.of_isCoprime_of_dvd_right (hv j),(hv j).trans hb⟩
variable(h:Chord r g t B V F a w)
include h
theorem nodes(j:Fin 2)(i:I):((poles h).block j).eval (nodeL i)≠0:=by
 have hn:(twistAt j B).eval (P1.node i)≠0:=by
  unfold twistAt
  split
  · exact h.sites i
  rw[eval_turn]
  exact(map_ne_zero_iff _ σ.injective).mpr (h.sites i)
 have he:(extAt j B).eval (nodeL i)≠0:=by
  change eval (algebraMap K L (P1.node i)) ((twistAt j B).map (algebraMap K L))≠0
  rw[eval_map_apply]
  exact(map_ne_zero_iff _ (algebraMap K L).injective).mpr hn
 exact fun h0=>he (eval_eq_zero_of_dvd_of_eval_eq_zero
  (show(poles h).block j∣extAt j B from normalize_dvd_iff.mpr (dvd_refl _)) h0)
theorem charts(hc:c≤B.natDegree):Chart c w g t:=
 restrict (poles h) hc (nodes h) (fun _ hz=>pair h hz)
end Koala73.Slices.Orbit.Paired7101
end
end
end
end
section
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option maxRecDepth 32000
open Aster71
noncomputable section
namespace Scalar7109.Tests
open Aster71.Layers (Prior flat flat_mem flat_standard)
open Aster71.Census
open Scalar7109.Layers Scalar7109.Raw Census Finset
theorem projection_checked:trials.all checkProjection=true :=Kq
def primary0:List (List Window):=[
 [⟨17,22,640,840,374006950,1,1⟩,⟨23,77,880,3040,709811948,1,1⟩,⟨78,97,3080,3840,797831947,1,1⟩],
 [⟨14,32,520,1240,637718965,1,1⟩,⟨33,97,1280,3840,1122478190,1,1⟩],
 [⟨9,24,320,920,711012480,1,1⟩,⟨25,97,960,3840,1455706618,1,1⟩],
 [⟨2,11,231,400,702043777,1,1⟩,⟨12,97,440,3840,1801506943,1,1⟩],
 [⟨3,35,297,1360,1505938469,1,1⟩,⟨36,97,1400,3840,2163166354,1,1⟩],
 [⟨3,43,363,1680,1951676917,1,1⟩,⟨44,97,1720,3840,2543538830,1,1⟩],
 [⟨3,46,429,1800,2318366893,1,1⟩,⟨47,97,1840,3840,2945120206,1,1⟩],
 [⟨4,52,495,2040,2807764788,1,1⟩,⟨53,97,2080,3840,3370081137,1,1⟩],
 [⟨4,50,561,1960,3081354760,1,1⟩,⟨51,97,2000,3840,3820291965,1,1⟩],
 [⟨4,48,627,1880,3348286798,1,1⟩,⟨49,97,1920,3840,4297347719,1,1⟩],
 [⟨5,50,693,1960,3788093858,1,1⟩,⟨51,97,2000,3840,4802594466,1,1⟩],
 [⟨5,47,759,1840,4009776186,1,1⟩,⟨48,97,1880,3840,5337156296,1,1⟩],
 [⟨5,44,825,1720,4207604155,1,1⟩,⟨45,97,1760,3840,5901961834,1,1⟩],
 [⟨6,45,891,1760,4636573964,1,1⟩,⟨46,97,1800,3840,6497769379,1,1⟩],
 [⟨6,42,957,1640,4806599983,1,1⟩,⟨43,97,1680,3840,7125190023,1,1⟩],
 [⟨6,39,1023,1520,4943420939,1,1⟩,⟨40,97,1560,3840,7784708434,1,1⟩],
 [⟨7,39,1089,1520,5307637710,1,1⟩,⟨40,97,1560,3840,8476701195,1,1⟩],
 [⟨7,40,1155,1560,5778220910,1,1⟩,⟨41,97,1600,3840,9334957790,1,1⟩],
 [⟨7,42,1221,1640,6380287455,1,1⟩,⟨43,97,1680,3840,10137975952,1,1⟩],
 [⟨8,47,1287,1840,7365650675,1,1⟩,⟨48,97,1880,3840,10749989694,1,1⟩],
 [⟨8,49,1353,1920,8092521553,1,1⟩,⟨50,97,1960,3840,11573996964,1,1⟩],
 [⟨8,50,1419,1960,8742782813,1,1⟩,⟨51,97,2000,3840,12503024664,1,1⟩],
 [⟨9,55,1485,2160,9997828625,1,1⟩,⟨56,97,2200,3840,13321666903,1,1⟩],
 [⟨9,56,1551,2200,10768063712,1,1⟩,⟨57,97,2240,3840,14245279714,1,1⟩],
 [⟨9,56,1617,2200,11414998749,1,1⟩,⟨57,97,2240,3840,15422557990,1,1⟩],
 [⟨10,61,1683,2400,12967382529,1,1⟩,⟨62,97,2440,3840,16191699463,1,1⟩],
 [⟨10,60,1749,2360,13525386723,1,1⟩,⟨61,97,2400,3840,17547013870,1,1⟩],
 [⟨10,71,1815,2800,19370152180,1,1⟩,⟨72,97,2840,3840,21214249331,1,1⟩],
 [⟨11,76,1881,3000,21653312989,1,1⟩,⟨77,97,3040,3840,22443371690,1,1⟩],
 [⟨11,75,1947,2960,22557903553,1,1⟩,⟨76,97,3000,3840,23708509044,1,1⟩],
 [⟨11,74,2013,2920,23459252696,1,1⟩,⟨75,97,2960,3840,25009483063,1,1⟩],
 [⟨12,77,2079,3040,25539581227,1,1⟩,⟨78,97,3080,3840,26346098273,1,1⟩],
 [⟨12,75,2145,2960,26186674677,1,1⟩,⟨76,97,3000,3840,27986083232,1,1⟩],
 [⟨12,73,2211,2880,26789335827,1,1⟩,⟨74,97,2920,3840,30262146040,1,1⟩],
 [⟨13,74,2277,2920,28400174463,1,1⟩,⟨75,97,2960,3840,32012688688,1,1⟩],
 [⟨13,70,2343,2760,28217931402,1,1⟩,⟨71,97,2800,3840,35001469463,1,1⟩],
 [⟨13,65,2409,2560,27506817300,1,1⟩,⟨66,97,2600,3840,38567917381,1,1⟩],
 [⟨14,63,2475,2480,27850323377,1,1⟩,⟨64,97,2520,3840,41537310077,1,1⟩]]
def primary1:List (List Window):=[
 [⟨1,48,0,0,0,0,0⟩],
 [⟨2,48,0,0,0,0,0⟩],
 [⟨2,48,0,0,0,0,0⟩],
 [⟨2,48,0,0,0,0,0⟩],
 [⟨3,48,0,0,0,0,0⟩],
 [⟨3,48,0,0,0,0,0⟩],
 [⟨3,48,0,0,0,0,0⟩],
 [⟨4,48,0,0,0,0,0⟩],
 [⟨4,48,0,0,0,0,0⟩],
 [⟨4,48,0,0,0,0,0⟩],
 [⟨5,48,0,0,0,0,0⟩],
 [⟨5,48,0,0,0,0,0⟩],
 [⟨5,48,0,0,0,0,0⟩],
 [⟨6,48,0,0,0,0,0⟩],
 [⟨6,48,0,0,0,0,0⟩],
 [⟨6,48,0,0,0,0,0⟩],
 [⟨7,48,0,0,0,0,0⟩],
 [⟨7,48,0,0,0,0,0⟩]]
theorem scan_primary:scans primary primary0 primary1=true :=Kq
def backup0:List (List Window):=[
 [⟨1,10,33,360,128608639,4,1⟩,⟨11,95,400,3760,619790393,1,1⟩],
 [⟨2,68,99,2680,880002834,4,1⟩,⟨69,95,2720,3760,875229264,1,1⟩],
 [⟨2,95,165,3760,1363037887,4,1⟩],
 [⟨2,95,231,3760,1699214392,4,1⟩],
 [⟨3,95,297,3760,2057932342,4,1⟩],
 [⟨3,95,363,3760,2442836938,4,1⟩],
 [⟨3,95,429,3760,2856975424,4,1⟩],
 [⟨4,95,495,3760,3302860278,4,1⟩],
 [⟨4,95,561,3760,3782532530,4,1⟩],
 [⟨4,95,627,3760,4297626192,4,1⟩],
 [⟨5,95,693,3760,4849430566,4,1⟩],
 [⟨5,95,759,3760,5438947504,4,1⟩],
 [⟨5,95,825,3760,6066941910,4,1⟩],
 [⟨6,95,891,3760,6733984945,5,1⟩],
 [⟨6,95,957,3760,7440490157,5,1⟩],
 [⟨6,88,1023,3480,7692527922,5,1⟩,⟨89,95,3520,3760,6856243130,1,1⟩],
 [⟨7,88,1089,3480,8420903284,5,1⟩,⟨89,95,3520,3760,7514656365,1,1⟩],
 [⟨7,82,1155,3240,8659211763,5,1⟩,⟨83,95,3280,3760,8206591755,1,1⟩],
 [⟨7,78,1221,3080,9016664871,5,1⟩,⟨79,95,3120,3760,8932073592,1,1⟩],
 [⟨8,79,1287,3120,9863937299,5,1⟩,⟨80,95,3160,3760,9691079163,1,1⟩],
 [⟨8,76,1353,3000,10294529280,5,1⟩,⟨77,95,3040,3760,10483547116,1,1⟩],
 [⟨8,74,1419,2920,10820200907,6,1⟩,⟨75,95,2960,3760,11309384141,1,1⟩],
 [⟨9,77,1485,3040,12026694810,6,1⟩,⟨78,95,3080,3760,12168470310,1,1⟩],
 [⟨9,77,1551,3040,12879883229,6,1⟩,⟨78,95,3080,3760,13060663351,1,1⟩],
 [⟨9,77,1617,3040,13763263264,7,1⟩,⟨78,95,3080,3760,13985802082,1,1⟩],
 [⟨10,85,1683,3360,16084241148,7,1⟩,⟨86,95,3400,3760,14943709160,1,1⟩],
 [⟨10,81,1749,3200,16376736242,8,1⟩,⟨82,95,3240,3760,15934193312,1,1⟩],
 [⟨10,95,1815,3760,23279121275,7,1⟩],
 [⟨11,95,1881,3760,24697944812,7,1⟩],
 [⟨11,95,1947,3760,26159376650,8,1⟩],
 [⟨11,95,2013,3760,27663127954,9,1⟩],
 [⟨12,95,2079,3760,29208896879,9,1⟩],
 [⟨12,93,2145,3680,30168444489,10,1⟩,⟨94,95,3720,3760,25791379280,1,1⟩],
 [⟨12,87,2211,3440,29762210646,10,1⟩,⟨88,95,3480,3760,27155512434,1,1⟩],
 [⟨13,87,2277,3440,31276193156,11,1⟩,⟨88,95,3480,3760,28554020001,1,1⟩]]
def backup1:List (List Window):=[
 [⟨1,47,0,0,0,0,0⟩],
 [⟨2,47,0,0,0,0,0⟩],
 [⟨2,47,0,0,0,0,0⟩],
 [⟨2,47,0,0,0,0,0⟩],
 [⟨3,47,0,0,0,0,0⟩],
 [⟨3,47,0,0,0,0,0⟩],
 [⟨3,47,0,0,0,0,0⟩],
 [⟨4,47,0,0,0,0,0⟩],
 [⟨4,47,0,0,0,0,0⟩],
 [⟨4,47,0,0,0,0,0⟩],
 [⟨5,47,0,0,0,0,0⟩],
 [⟨5,47,0,0,0,0,0⟩],
 [⟨5,47,0,0,0,0,0⟩],
 [⟨6,47,0,0,0,0,0⟩],
 [⟨6,47,957,1840,3383192629,4,1⟩],
 [⟨6,47,1023,1840,3670734606,4,1⟩]]
theorem scan_backup:scans backup backup0 backup1=true :=Kq
def corner0:List (List Window):=[
 [⟨1,13,33,480,203452879,4,1⟩,⟨14,89,520,3520,459923742,1,1⟩],
 [⟨2,89,99,3520,780108937,4,1⟩],
 [⟨2,89,165,3520,1026440201,1,4⟩],
 [⟨2,89,231,3520,1293676596,1,4⟩],
 [⟨3,89,297,3520,1586211779,1,4⟩],
 [⟨3,89,363,3520,1907535440,4,4⟩],
 [⟨3,89,429,3520,2260363942,4,5⟩],
 [⟨4,89,495,3520,2646766285,4,5⟩],
 [⟨4,89,561,3520,3068285711,4,5⟩],
 [⟨4,89,627,3520,3526049104,4,5⟩],
 [⟨5,89,693,3520,4020859506,4,6⟩],
 [⟨5,89,759,3520,4553270958,4,6⟩],
 [⟨5,89,825,3520,5123647201,5,6⟩],
 [⟨6,89,891,3520,5732206793,5,6⟩],
 [⟨6,89,957,3520,6379057347,5,6⟩],
 [⟨6,87,1023,3440,6924987712,5,6⟩,⟨88,89,3480,3520,5916152226,6,6⟩],
 [⟨7,88,1089,3480,7709676696,5,6⟩,⟨89,89,3520,3520,6522014634,7,7⟩],
 [⟨7,85,1155,3360,8201839808,5,1⟩,⟨86,89,3400,3520,7159848325,6,7⟩],
 [⟨7,84,1221,3320,8867774955,6,1⟩,⟨85,89,3360,3520,7829540320,6,7⟩],
 [⟨8,89,1287,3520,10186439089,6,7⟩],
 [⟨8,89,1353,3520,11061643696,6,7⟩],
 [⟨8,89,1419,3520,11974315055,7,8⟩],
 [⟨9,89,1485,3520,12924221638,7,8⟩],
 [⟨9,89,1551,3520,13911117161,8,8⟩],
 [⟨9,89,1617,3520,14934742718,8,8⟩],
 [⟨10,89,1683,3520,15994828433,9,9⟩],
 [⟨10,89,1749,3520,17091094734,10,9⟩],
 [⟨10,89,1815,3520,20794390136,8,1⟩],
 [⟨11,89,1881,3520,22107518874,8,1⟩],
 [⟨11,89,1947,3520,23460190609,9,1⟩],
 [⟨11,89,2013,3520,24852067084,10,1⟩],
 [⟨12,89,2079,3520,26282801478,11,7⟩],
 [⟨12,89,2145,3520,27752038921,12,7⟩],
 [⟨12,89,2211,3520,29259416917,14,7⟩],
 [⟨13,85,2277,3360,29391819282,16,7⟩,⟨86,89,3400,3520,25798243201,7,8⟩]]
def corner1:List (List Window):=[
 [⟨1,44,0,0,0,0,0⟩],
 [⟨2,44,0,0,0,0,0⟩],
 [⟨2,44,0,0,0,0,0⟩],
 [⟨2,44,0,0,0,0,0⟩],
 [⟨3,44,0,0,0,0,0⟩],
 [⟨3,44,0,0,0,0,0⟩],
 [⟨3,44,0,0,0,0,0⟩],
 [⟨4,44,0,0,0,0,0⟩],
 [⟨4,44,0,0,0,0,0⟩],
 [⟨4,44,0,0,0,0,0⟩],
 [⟨5,44,0,0,0,0,0⟩],
 [⟨5,44,759,1720,2061244171,1,1⟩],
 [⟨5,44,825,1720,2279870544,1,1⟩],
 [⟨6,44,891,1720,2509804578,1,1⟩],
 [⟨6,44,957,1720,2751102075,1,1⟩],
 [⟨6,44,1023,1720,3003766409,1,1⟩]]
theorem scan_corner:scans corner corner0 corner1=true :=Kq
def sixth0:List (List Window):=[
 [⟨1,24,33,920,150629207,4,1⟩,⟨25,92,960,3640,449917931,1,1⟩],
 [⟨2,92,99,3640,764491702,4,1⟩],
 [⟨2,92,165,3640,1008564130,1,4⟩],
 [⟨2,92,231,3640,1275290132,1,4⟩],
 [⟨3,92,297,3640,1569278998,4,4⟩],
 [⟨3,92,363,3640,1894128995,4,4⟩],
 [⟨3,92,429,3640,2252585674,4,4⟩],
 [⟨4,92,495,3640,2646696027,4,5⟩],
 [⟨4,92,561,3640,3077953023,4,5⟩],
 [⟨4,92,627,3640,3547421135,4,5⟩],
 [⟨5,92,693,3640,4055838989,4,5⟩],
 [⟨5,92,759,3640,4603699857,5,5⟩],
 [⟨5,87,825,3440,4954341511,5,1⟩,⟨88,92,3480,3640,4347626850,5,5⟩],
 [⟨6,85,891,3360,5438907721,5,1⟩,⟨86,92,3400,3640,4873177192,1,6⟩],
 [⟨6,79,957,3120,5684513930,5,1⟩,⟨80,92,3160,3640,5432219495,1,6⟩],
 [⟨6,74,1023,2920,5941535828,5,1⟩,⟨75,92,2960,3640,6024744550,1,6⟩],
 [⟨7,76,1089,3000,6694332810,5,1⟩,⟨77,92,3040,3640,6650692902,1,6⟩],
 [⟨7,74,1155,2920,7165848890,6,1⟩,⟨75,92,2960,3640,7309966351,1,6⟩],
 [⟨7,72,1221,2840,7631486642,6,1⟩,⟨73,92,2880,3640,8002436459,1,6⟩],
 [⟨8,80,1287,3160,9148910033,6,1⟩,⟨81,92,3200,3640,8727950895,1,6⟩],
 [⟨8,83,1353,3280,10279194417,7,1⟩,⟨84,92,3320,3640,9486338156,6,6⟩],
 [⟨8,82,1419,3240,10998429372,8,1⟩,⟨83,92,3280,3640,10277411136,6,6⟩],
 [⟨9,86,1485,3400,12422798770,8,6⟩,⟨87,92,3440,3640,11100969809,6,7⟩],
 [⟨9,85,1551,3360,13222701737,9,6⟩,⟨86,92,3400,3640,11956803267,6,7⟩],
 [⟨9,79,1617,3120,13217880640,10,1⟩,⟨80,92,3160,3640,12844691288,6,7⟩],
 [⟨10,80,1683,3160,14324207296,11,1⟩,⟨81,92,3200,3640,13764405524,6,7⟩],
 [⟨10,71,1749,2800,13594619809,11,1⟩,⟨72,92,2840,3640,14715710425,6,7⟩],
 [⟨10,92,1815,3640,21355607693,10,1⟩],
 [⟨11,92,1881,3640,22716358121,11,1⟩],
 [⟨11,85,1947,3360,22291735115,12,1⟩,⟨86,92,3400,3640,20198700680,1,6⟩],
 [⟨11,74,2013,2920,20551659676,13,1⟩,⟨75,92,2960,3640,21407172371,1,6⟩],
 [⟨12,67,2079,2640,19637721640,14,1⟩,⟨68,92,2680,3640,23820246214,1,6⟩],
 [⟨12,45,2145,2145,15549741512,15,1⟩,⟨46,92,2145,3640,28568797238,8,7⟩],
 [⟨12,22,2256,2256,13499070266,16,8⟩,⟨23,92,2211,3640,30132519277,15,7⟩]]
def sixth1:List (List Window):=[
 [⟨1,46,0,0,0,0,0⟩],
 [⟨2,46,0,0,0,0,0⟩],
 [⟨2,46,0,0,0,0,0⟩],
 [⟨2,46,0,0,0,0,0⟩],
 [⟨3,46,0,0,0,0,0⟩],
 [⟨3,46,0,0,0,0,0⟩],
 [⟨3,46,0,0,0,0,0⟩],
 [⟨4,46,0,0,0,0,0⟩],
 [⟨4,46,0,0,0,0,0⟩],
 [⟨4,46,0,0,0,0,0⟩],
 [⟨5,46,693,1800,1862015791,4,1⟩],
 [⟨5,46,759,1800,2075397009,4,1⟩],
 [⟨5,46,825,1800,2300876426,4,1⟩],
 [⟨6,46,891,1800,2538564579,4,1⟩],
 [⟨6,46,957,1800,2788509641,4,1⟩],
 [⟨6,46,1023,1800,3050706926,4,1⟩]]
theorem scan_sixth:scans sixth sixth0 sixth1=true :=Kq
def medium0:List (List Window):=[
 [⟨1,13,33,480,218041225,4,1⟩,⟨14,93,520,3680,503796826,1,1⟩],
 [⟨2,93,99,3680,853284103,4,1⟩],
 [⟨2,93,165,3680,1120365649,1,1⟩],
 [⟨2,93,231,3680,1408450946,1,1⟩],
 [⟨3,93,297,3680,1722087141,1,1⟩],
 [⟨3,93,363,3680,2064939990,4,1⟩],
 [⟨3,93,429,3680,2439913312,4,1⟩],
 [⟨4,93,495,3680,2849261979,4,1⟩],
 [⟨4,93,561,3680,3294703565,4,1⟩],
 [⟨4,93,627,3680,3777521856,4,1⟩],
 [⟨5,93,693,3680,4298656987,4,1⟩],
 [⟨5,93,759,3680,4858780329,4,1⟩],
 [⟨5,93,825,3680,5458354662,5,1⟩],
 [⟨6,93,891,3680,6097681440,5,1⟩],
 [⟨6,89,957,3520,6529228176,5,1⟩,⟨90,93,3560,3680,5675557321,1,1⟩],
 [⟨6,83,1023,3280,6798128265,5,1⟩,⟨84,93,3320,3680,6277928239,1,1⟩],
 [⟨7,84,1089,3320,7552209655,5,1⟩,⟨85,93,3360,3680,6913809920,1,1⟩],
 [⟨7,80,1155,3160,7923679856,5,1⟩,⟨81,93,3200,3680,7583156774,1,1⟩],
 [⟨7,77,1221,3040,8352095571,6,1⟩,⟨78,93,3080,3680,8285884110,1,1⟩],
 [⟨8,81,1287,3200,9498318389,6,1⟩,⟨82,93,3240,3680,9021876049,1,1⟩],
 [⟨8,81,1353,3200,10292448286,6,1⟩,⟨82,93,3240,3680,9790991565,1,1⟩],
 [⟨8,82,1419,3240,11247298865,7,1⟩,⟨83,93,3280,3680,10593069128,1,1⟩],
 [⟨9,93,1485,3680,13645596947,7,1⟩],
 [⟨9,90,1551,3560,14229489924,8,1⟩,⟨91,93,3600,3680,12295382375,1,1⟩],
 [⟨9,87,1617,3440,14777813644,8,1⟩,⟨88,93,3480,3680,13195220778,1,1⟩],
 [⟨10,93,1683,3680,16868714501,9,1⟩],
 [⟨10,87,1749,3440,16884129607,10,1⟩,⟨88,93,3480,3680,15091187456,1,1⟩],
 [⟨10,93,1815,3680,21946420933,8,1⟩],
 [⟨11,93,1881,3680,23325838168,9,1⟩],
 [⟨11,93,1947,3680,24747019885,10,1⟩],
 [⟨11,93,2013,3680,26209640863,11,1⟩],
 [⟨12,93,2079,3680,27713366736,11,1⟩],
 [⟨12,88,2145,3480,27686205677,13,1⟩,⟨89,93,3520,3680,24502901864,1,1⟩],
 [⟨12,75,2211,2960,24840995156,13,1⟩,⟨76,93,3000,3680,26478104429,1,1⟩]]
def medium1:List (List Window):=[
 [⟨1,46,0,0,0,0,0⟩],
 [⟨2,46,0,0,0,0,0⟩],
 [⟨2,46,0,0,0,0,0⟩],
 [⟨2,46,0,0,0,0,0⟩],
 [⟨3,46,0,0,0,0,0⟩],
 [⟨3,46,0,0,0,0,0⟩],
 [⟨3,46,0,0,0,0,0⟩],
 [⟨4,46,0,0,0,0,0⟩],
 [⟨4,46,0,0,0,0,0⟩],
 [⟨4,46,0,0,0,0,0⟩],
 [⟨5,46,0,0,0,0,0⟩],
 [⟨5,46,759,1800,2223114674,1,1⟩],
 [⟨5,46,825,1800,2455353570,4,1⟩],
 [⟨6,46,891,1800,2699344080,1,1⟩],
 [⟨6,46,957,1800,2955179541,1,1⟩],
 [⟨6,46,1023,1800,3222898123,1,1⟩]]
theorem scan_medium:scans medium medium0 medium1=true :=Kq
def fifth0:List (List Window):=[
 [⟨1,25,33,960,156047244,4,1⟩,⟨26,95,1000,3760,463807968,1,1⟩],
 [⟨2,95,99,3760,788112437,4,1⟩],
 [⟨2,95,165,3760,1039804544,4,1⟩],
 [⟨2,95,231,3760,1314940609,4,1⟩],
 [⟨3,95,297,3760,1618293485,4,1⟩],
 [⟨3,95,363,3760,1953589489,4,1⟩],
 [⟨3,95,429,3760,2323672320,4,1⟩],
 [⟨4,95,495,3760,2730662974,4,1⟩],
 [⟨4,95,561,3760,3176109660,4,1⟩],
 [⟨4,95,627,3760,3661117942,4,1⟩],
 [⟨5,95,693,3760,4186457068,5,1⟩],
 [⟨5,91,759,3600,4588560463,5,1⟩,⟨92,95,3640,3760,2702917592,10,17⟩],
 [⟨5,82,825,3240,4743086435,5,1⟩,⟨83,95,3280,3760,4488901817,1,1⟩],
 [⟨6,81,891,3200,5248169254,5,1⟩,⟨82,95,3240,3760,5032191557,1,5⟩],
 [⟨6,75,957,2960,5464336408,5,1⟩,⟨76,95,3000,3760,5610183853,1,5⟩],
 [⟨6,70,1023,2760,5690048935,5,1⟩,⟨71,95,2800,3760,6222876590,1,5⟩],
 [⟨7,71,1089,2800,6332067366,5,1⟩,⟨72,95,2840,3760,6870216157,1,5⟩],
 [⟨7,68,1155,2680,6672718847,6,1⟩,⟨69,95,2720,3760,7552109295,1,5⟩],
 [⟨7,66,1221,2600,7082569335,6,1⟩,⟨67,95,2640,3760,8268431873,1,5⟩],
 [⟨8,72,1287,2840,8329342945,6,1⟩,⟨73,95,2880,3760,9019035410,1,5⟩],
 [⟨8,74,1353,2920,9260574046,7,1⟩,⟨75,95,2960,3760,9803751946,1,5⟩],
 [⟨8,73,1419,2880,9882168673,7,1⟩,⟨74,95,2920,3760,10622397710,1,5⟩],
 [⟨9,75,1485,2960,10926878492,8,1⟩,⟨76,95,3000,3760,11474775881,1,5⟩],
 [⟨9,72,1551,2840,11294940217,9,1⟩,⟨73,95,2880,3760,12360678694,1,5⟩],
 [⟨9,66,1617,2600,11129108122,9,1⟩,⟨67,95,2640,3760,13279889041,1,5⟩],
 [⟨10,65,1683,2560,11715811144,10,1⟩,⟨66,95,2600,3760,14232181704,1,5⟩],
 [⟨10,56,1749,2200,10784380426,11,1⟩,⟨57,95,2240,3760,16055881314,1,6⟩],
 [⟨10,79,1815,3120,18434468527,10,1⟩,⟨80,95,3160,3760,18494206267,1,1⟩],
 [⟨11,79,1881,3120,19585364588,11,1⟩,⟨80,95,3160,3760,19674631522,1,1⟩],
 [⟨11,68,1947,2680,17898671675,12,1⟩,⟨69,95,2720,3760,21104927807,1,1⟩],
 [⟨11,56,2013,2200,15582567256,13,1⟩,⟨57,95,2240,3760,25064740963,1,1⟩],
 [⟨12,41,2079,2079,14068416469,14,1⟩,⟨42,95,2079,3760,27977679018,8,1⟩],
 [⟨12,22,2188,2188,12649397892,15,7⟩,⟨23,95,2145,3760,29557083885,14,5⟩]]
def fifth1:List (List Window):=[
 [⟨1,47,0,0,0,0,0⟩],
 [⟨2,47,0,0,0,0,0⟩],
 [⟨2,47,0,0,0,0,0⟩],
 [⟨2,47,0,0,0,0,0⟩],
 [⟨3,47,0,0,0,0,0⟩],
 [⟨3,47,0,0,0,0,0⟩],
 [⟨3,47,0,0,0,0,0⟩],
 [⟨4,47,0,0,0,0,0⟩],
 [⟨4,47,0,0,0,0,0⟩],
 [⟨4,47,0,0,0,0,0⟩],
 [⟨5,47,693,1840,1907260340,4,1⟩],
 [⟨5,47,759,1840,2125709136,4,1⟩],
 [⟨5,47,825,1840,2356561732,4,1⟩],
 [⟨6,47,891,1840,2599939829,4,1⟩],
 [⟨6,47,957,1840,2855901500,4,1⟩]]
theorem scan_fifth:scans fifth fifth0 fifth1=true :=Kq
def thirdBand0:List (List Window):=[
 [⟨1,16,33,600,215376496,4,1⟩,⟨17,86,640,3400,428737554,1,1⟩],
 [⟨2,86,99,3400,728082672,4,1⟩],
 [⟨2,86,165,3400,959633811,1,4⟩],
 [⟨2,86,231,3400,1211987437,1,4⟩],
 [⟨3,86,297,3400,1489412361,1,4⟩],
 [⟨3,86,363,3400,1795257669,1,4⟩],
 [⟨3,86,429,3400,2132093211,4,5⟩],
 [⟨4,86,495,3400,2501845766,4,5⟩],
 [⟨4,86,561,3400,2905927838,4,5⟩],
 [⟨4,86,627,3400,3345350785,4,5⟩],
 [⟨5,86,693,3400,3820818385,4,6⟩],
 [⟨5,86,759,3400,4332800982,4,6⟩],
 [⟨5,86,825,3400,4881592587,4,6⟩],
 [⟨6,86,891,3400,5467354051,5,6⟩],
 [⟨6,86,957,3400,6090145353,5,6⟩],
 [⟨6,86,1023,3400,6749949606,5,6⟩],
 [⟨7,86,1089,3400,7446690877,5,6⟩],
 [⟨7,86,1155,3400,8180247412,5,6⟩],
 [⟨7,86,1221,3400,8950461488,6,7⟩],
 [⟨8,86,1287,3400,9757146775,6,7⟩],
 [⟨8,86,1353,3400,10600093853,6,7⟩],
 [⟨8,86,1419,3400,11479074383,6,7⟩],
 [⟨9,86,1485,3400,12393844261,7,7⟩],
 [⟨9,86,1551,3400,13344146022,7,7⟩],
 [⟨9,86,1617,3400,14329710679,7,7⟩],
 [⟨10,86,1683,3400,15350259142,8,7⟩],
 [⟨10,86,1749,3400,16405503297,8,7⟩],
 [⟨10,86,1815,3400,19945522416,7,1⟩],
 [⟨11,86,1881,3400,21208998110,7,1⟩],
 [⟨11,86,1947,3400,22510337732,8,1⟩],
 [⟨11,86,2013,3400,23849193536,8,1⟩],
 [⟨12,86,2079,3400,25225209528,9,1⟩],
 [⟨12,86,2145,3400,26638021902,10,6⟩],
 [⟨12,86,2211,3400,28087259377,10,6⟩],
 [⟨13,86,2277,3400,29572543459,11,6⟩]]
def thirdBand1:List (List Window):=[
 [⟨1,43,0,0,0,0,0⟩],
 [⟨2,43,0,0,0,0,0⟩],
 [⟨2,43,0,0,0,0,0⟩],
 [⟨2,43,0,0,0,0,0⟩],
 [⟨3,43,0,0,0,0,0⟩],
 [⟨3,43,0,0,0,0,0⟩],
 [⟨3,43,0,0,0,0,0⟩],
 [⟨4,43,0,0,0,0,0⟩],
 [⟨4,43,0,0,0,0,0⟩],
 [⟨4,43,0,0,0,0,0⟩],
 [⟨5,43,693,1680,1761520446,1,1⟩],
 [⟨5,43,759,1680,1961460268,1,1⟩],
 [⟨5,43,825,1680,2172452088,1,1⟩],
 [⟨6,43,891,1680,2394585389,1,1⟩],
 [⟨6,43,957,1680,2627890427,1,1⟩],
 [⟨6,43,1023,1680,2872346892,1,1⟩]]
theorem scan_thirdBand:scans thirdBand thirdBand0 thirdBand1=true :=Kq
def upperFourth0:List (List Window):=[
 [⟨1,30,33,1160,169088669,4,1⟩,⟨31,88,1200,3480,439846047,1,1⟩],
 [⟨2,88,99,3480,746862753,4,1⟩],
 [⟨2,88,165,3480,984253367,1,1⟩],
 [⟨2,88,231,3480,1242897039,1,1⟩],
 [⟨3,88,297,3480,1527167855,1,1⟩],
 [⟨3,88,363,3480,1840502261,1,1⟩],
 [⟨3,88,429,3480,2185541446,4,1⟩],
 [⟨4,88,495,3480,2564269499,4,1⟩],
 [⟨4,88,561,3480,2978144385,4,1⟩],
 [⟨4,88,627,3480,3428213247,4,1⟩],
 [⟨5,88,693,3480,3915207938,4,1⟩],
 [⟨5,88,759,3480,4439620848,4,1⟩],
 [⟨5,88,825,3480,5001763383,4,1⟩],
 [⟨6,88,891,3480,5601810227,5,1⟩],
 [⟨6,88,957,3480,6239832482,5,1⟩],
 [⟨6,88,1023,3480,6915822335,5,1⟩],
 [⟨7,88,1089,3480,7629711367,5,1⟩],
 [⟨7,88,1155,3480,8381384174,5,1⟩],
 [⟨7,88,1221,3480,9170688501,6,5⟩],
 [⟨8,88,1287,3480,9997442827,6,5⟩],
 [⟨8,88,1353,3480,10861442060,6,5⟩],
 [⟨8,88,1419,3480,11762461829,6,5⟩],
 [⟨9,88,1485,3480,12700261746,7,5⟩],
 [⟨9,88,1551,3480,13674587890,7,5⟩],
 [⟨9,88,1617,3480,14685174707,8,5⟩],
 [⟨10,88,1683,3480,15731746473,8,5⟩],
 [⟨10,88,1749,3480,16814018423,8,6⟩],
 [⟨10,88,1815,3480,20443414557,7,1⟩],
 [⟨11,88,1881,3480,21739519126,8,1⟩],
 [⟨11,31,2259,2259,6992673737,27,8⟩,⟨32,88,1947,3480,14768225299,18,14⟩],
 [⟨11,26,2456,2456,7332523515,29,9⟩,⟨27,50,2013,2013,8751042348,33,9⟩,⟨51,88,2013,3480,15678779809,13,14⟩],
 [⟨12,20,2641,2641,7599865944,23,12⟩,⟨21,31,2350,2350,8129651598,34,12⟩,⟨32,52,2079,2079,9595312301,39,10⟩,⟨53,88,2080,3480,16610876971,15,15⟩],
 [⟨12,30,2918,2918,9239732067,33,11⟩,⟨31,45,2296,2296,9833585970,43,12⟩,⟨46,88,2145,3480,17576251274,24,16⟩],
 [⟨12,22,3251,3251,9774334494,25,15⟩,⟨23,34,2764,2764,10024328403,37,14⟩,⟨35,45,2410,2410,10612827990,48,15⟩,⟨46,79,2211,3120,16558415355,53,12⟩,⟨80,88,3160,3480,15545883723,13,17⟩]]
def upperFourth1:List (List Window):=[
 [⟨1,44,0,0,0,0,0⟩],
 [⟨2,44,0,0,0,0,0⟩],
 [⟨2,44,0,0,0,0,0⟩],
 [⟨2,44,0,0,0,0,0⟩],
 [⟨3,44,0,0,0,0,0⟩],
 [⟨3,44,0,0,0,0,0⟩],
 [⟨3,44,0,0,0,0,0⟩],
 [⟨4,44,0,0,0,0,0⟩],
 [⟨4,44,0,0,0,0,0⟩],
 [⟨4,44,0,0,0,0,0⟩],
 [⟨5,44,693,1720,1805996839,1,1⟩],
 [⟨5,44,759,1720,2010968473,1,1⟩],
 [⟨5,44,825,1720,2227301236,1,1⟩],
 [⟨6,44,891,1720,2455095692,1,1⟩],
 [⟨6,44,957,1720,2694391973,1,1⟩],
 [⟨6,44,1023,1720,2945178648,1,1⟩]]
theorem scan_upperFourth:scans upperFourth upperFourth0 upperFourth1=true :=Kq
def fifthHigh0:List (List Window):=[
 [⟨1,32,33,1240,177303606,4,1⟩,⟨33,90,1280,3560,451213071,1,1⟩],
 [⟨2,90,99,3560,766067272,4,1⟩],
 [⟨2,90,165,3560,1009404152,1,1⟩],
 [⟨2,90,231,3560,1274434271,1,1⟩],
 [⟨3,90,297,3560,1565636391,1,1⟩],
 [⟨3,90,363,3560,1886534493,1,1⟩],
 [⟨3,90,429,3560,2239841818,4,1⟩],
 [⟨4,90,495,3560,2627600770,4,1⟩],
 [⟨4,90,561,3560,3051315891,4,1⟩],
 [⟨4,90,627,3560,3512071199,4,1⟩],
 [⟨5,90,693,3560,4010627621,4,1⟩],
 [⟨5,90,759,3560,4547500464,4,1⟩],
 [⟨5,90,825,3560,5123019266,4,1⟩],
 [⟨6,90,891,3560,5737373156,5,1⟩],
 [⟨6,90,957,3560,6390644858,5,1⟩],
 [⟨6,90,1023,3560,7082836024,5,1⟩],
 [⟨7,90,1089,3560,7813886066,5,1⟩],
 [⟨7,90,1155,3560,8583686168,5,1⟩],
 [⟨7,90,1221,3560,9392089721,6,1⟩],
 [⟨8,90,1287,3560,10238920147,6,1⟩],
 [⟨8,90,1353,3560,11123976762,6,1⟩],
 [⟨8,90,1419,3560,12047039216,6,1⟩],
 [⟨9,90,1485,3560,13007870859,7,1⟩],
 [⟨9,90,1551,3560,14006221302,7,1⟩],
 [⟨9,90,1617,3560,15041828392,8,1⟩],
 [⟨10,90,1683,3560,16114419723,8,5⟩],
 [⟨10,90,1749,3560,17223713806,8,5⟩],
 [⟨10,26,1906,1906,5481776662,20,6⟩,⟨27,90,1815,3560,13342030770,12,7⟩],
 [⟨11,34,2032,2032,6534409612,22,6⟩,⟨35,90,1881,3560,14222441383,11,7⟩],
 [⟨11,30,2181,2181,6870411233,25,7⟩,⟨31,90,1947,3560,15129633967,15,7⟩],
 [⟨11,24,2336,2336,7076920527,27,8⟩,⟨25,66,2013,2600,11604909454,31,6⟩,⟨67,90,2640,3560,14026734198,7,7⟩],
 [⟨12,26,2475,2475,7885528351,29,8⟩,⟨27,53,2100,2100,9704577993,35,7⟩,⟨54,90,2120,3560,16857987720,10,7⟩],
 [⟨12,41,2660,2660,9849044618,36,7⟩,⟨42,90,2145,3560,18009493327,18,7⟩]]
def fifthHigh1:List (List Window):=[
 [⟨1,45,0,0,0,0,0⟩],
 [⟨2,45,0,0,0,0,0⟩],
 [⟨2,45,0,0,0,0,0⟩],
 [⟨2,45,0,0,0,0,0⟩],
 [⟨3,45,0,0,0,0,0⟩],
 [⟨3,45,0,0,0,0,0⟩],
 [⟨3,45,0,0,0,0,0⟩],
 [⟨4,45,0,0,0,0,0⟩],
 [⟨4,45,0,0,0,0,0⟩],
 [⟨4,45,0,0,0,0,0⟩],
 [⟨5,45,693,1760,1851172349,1,1⟩],
 [⟨5,45,759,1760,2061209716,1,1⟩],
 [⟨5,45,825,1760,2282914338,1,1⟩],
 [⟨6,45,891,1760,2516398030,1,1⟩],
 [⟨6,45,957,1760,2761710944,1,1⟩]]
theorem scan_fifthHigh:scans fifthHigh fifthHigh0 fifthHigh1=true :=Kq
theorem complete:Complete:=by
 intro W hw
 have hi:=hw
 simp[trials] at hi
 rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact verify_trial projection_checked hw scan_primary
 · exact verify_trial projection_checked hw scan_backup
 · exact verify_trial projection_checked hw scan_corner
 · exact verify_trial projection_checked hw scan_sixth
 · exact verify_trial projection_checked hw scan_medium
 · exact verify_trial projection_checked hw scan_fifth
 · exact verify_trial projection_checked hw scan_thirdBand
 · exact verify_trial projection_checked hw scan_upperFourth
 · exact verify_trial projection_checked hw scan_fifthHigh
end Scalar7109.Tests
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7109.Prism
open Finset MvPolynomial Aster71 Aster71.Contact Aster71.Bevel Koala73.Geometry.Halyard71
open Scalar7109.Discs
open scoped Classical
variable{k:Type} [Field k]{a b c d i l m n h q u v w y z:ℕ}
variable{P:Biv k}{H:Form k}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (σ:=Fin 4) (R:=Polynomial k)
abbrev Col:=ℕ×ℕ×ℕ
def cols:Finset Col:={(0,0,0),(1,0,0),(2,0,0),(3,0,0),(4,0,0),
  (0,1,0),(1,1,0),(2,1,0),(0,0,1),(1,0,1),(0,2,0)}
def col(x:Shape):Col:=(x 1,x 2,x 3)
def g(j:Col):=j.1+j.2.1+j.2.2
def r(j:Col):=j.2.1+2*j.2.2
def cap(j:Col):=if g j≤2 then 10 else 8
variable{j:Col}{x:Shape}
theorem inside(hw:ord x≤4):col x∈cols:=by
 rw[ord_eq] at hw
 simp only[cols,col,mem_insert,mem_singleton,Prod.mk.injEq]
 omega
theorem stats(hj:j∈cols):r j≤4∧g j+r j≤4:=by
 have h₁:∀j∈cols,r j≤4∧g j+r j≤4:=by decide+kernel
 exact h₁ j hj
structure Box(H:Form k):Prop where
 tag:∀x∈H.support,col x∈cols
 len:∀x∈H.support,x.degree≤cap (col x)
theorem mk_box(hb:H.totalDegree≤10)(hu:Raw.index H=4)(hs:topSlope H≤12)
  (hh:∀x∈H.support,x.degree=9→x 1+x 2+x 3≤2):
  Box H:=by
 constructor
 · intro x hx
   have hw:ord x≤Raw.index H:=Finset.le_sup (f:=fun x:Shape=>ord x) hx
   exact inside (hw.trans_eq hu)
 intro x hx
 have ht:x.degree ≤10:=(le_totalDegree hx).trans hb
 have he:Finsupp.weight slope x≤topSlope H:=Finset.le_sup (f:=Finsupp.weight slope) hx
 rw[slope_eq] at he
 specialize hh x hx
 unfold cap g col
 split<;>simp only at *<;>omega
def part(H:Form k)(j:Col):Biv k:=
 ∑x∈H.support with col x=j,Polynomial.monomial (x 0) (H.coeff x)
def tagVec(i:ℕ)(j:Col):=vec i j.1 j.2.1 j.2.2
theorem reconstruct(x:Shape):tagVec (x 0) (col x)=x:=by
 ext i
 fin_cases i<;>rfl
theorem part_coeff(i:ℕ)(H:Form k)(j:Col):
  (part H j).coeff i=H.coeff (tagVec i j):=by
 rw[part,Polynomial.finsetSum_coeff,sum_eq_single (tagVec i j)]
 · rw[Polynomial.coeff_monomial,Finsupp.single_apply,if_pos (show tagVec i j 0=i from rfl)]
 · intro x hx hn
   rw[Polynomial.coeff_monomial,Finsupp.single_apply,if_neg]
   intro hh
   apply hn
   conv=>lhs;rw[←reconstruct x]
   rw[hh,(mem_filter.mp hx).2]
 · intro hn
   have he:tagVec i j∉H.support:=fun h=>hn (mem_filter.mpr ⟨h,rfl⟩)
   rw[notMem_support_iff.mp he,map_zero,Polynomial.coeff_zero]
theorem tag_deg(i:ℕ)(j:Col):(tagVec i j).degree=i+g j:=by
 rw[deg_eq]
 change i+j.1+j.2.1+j.2.2=i+g j
 unfold g;omega
theorem part_size(hb:Box H)(j:Col):(part H j).natDegree≤cap j-g j:=by
 refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi=> ?_
 rw[part_coeff]
 by_contra hn
 have he:=hb.len _ (mem_support_iff.mpr hn)
 rw[tag_deg] at he
 change i+g j≤cap j at he
 omega
variable{B:ℕ}
theorem part_limit(hb:H.totalDegree=B)(j:Col):
  (part H j).natDegree≤B-g j:=by
 refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi=> ?_
 rw[part_coeff]
 by_contra hn
 have he:(tagVec i j).degree≤B:=(le_totalDegree (mem_support_iff.mpr hn)).trans_eq hb
 rw[tag_deg] at he
 omega
theorem part_top(ht:Raw.altitude 131071 H=131071*B+m)(j:Col):
  top (part H j) (131071*(B-g j)+m):=by
 intro i hi
 rw[part_coeff] at hi ⊢
 have h:=(Raw.altitude_iff.mp ht.le) _ (mem_support_iff.mpr hi)
 rw[tag_deg] at h
 omega
def base(j:Col):Shape:=vec j.1 j.2.1 j.2.2 0
def fac(k:Type)[Field k](j:Col):Polynomial k:=
 (-2:Polynomial k)^j.2.1*6^j.2.2
theorem at_part(x:Shape)(p:Polynomial k)(α β:k):
  tube α β (monomial x p) =
   Polynomial.aeval (cc (Polynomial.C β)+lead α) (Polynomial.monomial (x 0) p) *
   cc (fac k (col x))*monomial (base (col x)) 1:=by
 rw[monomial_eq,Finsupp.prod_fintype _ _ (by simp),map_mul,tube_C,map_prod]
 simp_rw [map_pow,tube_X]
 rw[Polynomial.aeval_monomial,algebraMap_eq,monomial_eq,Finsupp.prod_fintype _ _ (by simp)]
 simp only[Fin.prod_univ_succ,Fin.succ_zero_eq_one,Matrix.cons_val_zero,Matrix.cons_val_succ,
  fac,col,map_mul,map_pow,map_neg,map_ofNat,map_one]
 change cc p*((cc (Polynomial.C β)+lead α)^x 0*(xx 0^x 1 *
   ((-2*xx 1)^x 2*((6*xx 2)^x 3*1)))) =
  cc p*(cc (Polynomial.C β)+lead α)^x 0*((-2)^x 2*6^x 3) *
   (1*(xx 0^x 1*(xx 1^x 2*(xx 2^x 3*(xx 3^0*1)))))
 simp only[mul_pow,pow_zero];ring
def shifted(H:Form k)(β:k)(j:Col):=
 Polynomial.taylor (Polynomial.C β) (part H j)
theorem tube_sum(hb:Box H)(α β:k):
  tube α β H= ∑j∈cols,
   Polynomial.aeval (lead α) (shifted H β j)*cc (fac k j)*monomial (base j) 1:=by
 conv=>lhs;rw[H.as_sum,map_sum,←sum_fiberwise_of_maps_to hb.tag]
 refine sum_congr rfl fun j hj=> ?_
 rw[shifted,Polynomial.taylor_apply,Polynomial.aeval_comp,map_add,Polynomial.aeval_X,
  Polynomial.aeval_C,algebraMap_eq,add_comm,part,map_sum,sum_mul,sum_mul]
 refine sum_congr rfl fun x hx=> ?_
 rw[at_part,(mem_filter.mp hx).2]
set_option maxHeartbeats 260000
def shear(α:k):Form k →ₐ[Polynomial k] Form k:=
 aeval fun i:Fin 4=>lineX α^i.val*xx i
theorem shear_X(α:k)(i:Fin 4):shear α (xx i)=lineX α^i.val*xx i:=aeval_X _ _
theorem shear_mono(α:k)(x:Shape)(p:Polynomial k):
  shear α (monomial x p)=monomial x (localX α^(ord x)*p):=by
 have he: ∑i:Fin 4,i.val*x i=ord x:=by rw[ord_eq];simp[Fin.sum_univ_succ];ring
 rw[←C_mul_monomial,monomial_eq,Finsupp.prod_fintype _ _ (by simp),map_mul,
  algHom_C,algebraMap_eq,map_prod]
 simp_rw [map_pow (shear α),shear_X,mul_pow,←pow_mul]
 rw[prod_mul_distrib,Finset.prod_pow_eq_pow_sum,he,lineX,map_pow]
 ring
theorem shear_coeff(α:k)(F:Form k)(x:Shape):
  (shear α F).coeff x=localX α^(ord x)*F.coeff x:=by
 conv=>lhs;rw[F.as_sum,map_sum,MvPolynomial.coeff_sum]
 simp_rw [shear_mono,MvPolynomial.coeff_monomial]
 rw[Finset.sum_ite_eq']
 split
 · rfl
 next h=>rw[notMem_support_iff.mp h,mul_zero]
def wind(k:Type)[Field k]:Form k:=MvPolynomial.X 0+MvPolynomial.X 1+MvPolynomial.X 2+MvPolynomial.X 3
def face(k:Type)[Field k](j:Col)(i:ℕ):Form k:=
 monomial (base j) 1*wind k^i
theorem at_wind(α:k):lead α=lineX α*shear α (wind k):=by
 simp only[wind,lead,map_add,shear_X,Fin.val_zero,Fin.val_one,Fin.val_ofNat]
 change _=lineX α*(lineX α^0*xx 0+lineX α^1*xx 1+lineX α^2*xx 2+lineX α^3*xx 3)
 ring
theorem at_base(j:Col)(α:k):
  shear α (monomial (base j) 1)=lineX α^(r j)*monomial (base j) 1:=by
 have he:ord (base j)=r j:=by
  rw[ord_eq]
  change j.2.1+2*j.2.2+3*0=r j
  unfold r;omega
 rw[shear_mono,he,lineX,←map_pow,C_mul_monomial]
def input(H:Form k)(α β:k)(j:Col)(i:ℕ):Polynomial k:=
 (localX α)^(4+i-r j)*fac k j*(shifted H β j).coeff i
def tape(H:Form k)(α β:k)(j:Col):Form k:=
 ∑i∈range ((shifted H β j).natDegree+1),cc (input H α β j i)*face k j i
theorem rotate{a b c d e f g h:Form k}(he:a*d=g*h):
  a*b*c*(d*e*f)=g*(c*(h*f)*b*e):=by
 calc
  _=a*d*(b*c*e*f):=by ring
  _=_:=by rw[he];ring
theorem at_tape(hj:j∈cols)(H:Form k)(α β:k):
  shear α (tape H α β j)=lineX α^4 *
   (Polynomial.aeval (lead α) (shifted H β j)*cc (fac k j)*monomial (base j) 1):=by
 rw[tape,map_sum,Polynomial.aeval_eq_sum_range,sum_mul,sum_mul,mul_sum]
 refine sum_congr rfl fun i hi=> ?_
 rw[input,face,map_mul,algHom_C,algebraMap_eq,map_mul (shear α),at_base,map_pow (shear α),
  map_mul,map_mul,map_pow,Algebra.smul_def,algebraMap_eq,at_wind,mul_pow (lineX α) (shear α (wind k))]
 have hh:=(stats hj).1
 have he:lineX α^(4+i-r j)*lineX α^r j=lineX α^4*lineX α^i:=by
  rw[←pow_add,←pow_add,Nat.sub_add_cancel (by omega)]
 change lineX α^(4+i-r j)*cc (fac k j)*cc ((shifted H β j).coeff i) *
   (lineX α^r j*monomial (base j) 1*(shear α (wind k))^i)=_
 exact rotate he
theorem face_degree(k:Type)[Field k](j:Col)(i:ℕ):
  (face k j i).IsHomogeneous (g j+i):=by
 have h₀:(wind k).IsHomogeneous 1:=
  (((isHomogeneous_X _ _).add (isHomogeneous_X _ _)).add (isHomogeneous_X _ _)).add (isHomogeneous_X _ _)
 have h₁:(monomial (base j) 1:Form k).IsHomogeneous (g j):=by
  apply isHomogeneous_monomial
  rw[deg_eq]
  change j.1+j.2.1+j.2.2+0=g j
  rfl
 exact h₁.mul (by simpa using h₀.pow i)
def sig(H:Form k)(α β:k)(n:ℕ)(j:Col):=
 if g j≤n then input H α β j (n-g j) else 0
theorem at_coeff(H:Form k)(α β:k)(j:Col)(hn:x.degree=n):
  (tape H α β j).coeff x=sig H α β n j*(face k j (n-g j)).coeff x:=by
 rw[tape,MvPolynomial.coeff_sum]
 simp_rw [MvPolynomial.coeff_C_mul]
 by_cases he:g j≤n
 · rw[sig,if_pos he,sum_eq_single (n-g j)]
   · intro i hi hne
     rw[(face_degree k j i).coeff_eq_zero (by omega:x.degree≠g j+i),mul_zero]
   intro hi
   rw[mem_range] at hi
   rw[input,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega:(shifted H β j).natDegree<n-g j),mul_zero,zero_mul]
 rw[sig,if_neg he,zero_mul]
 refine sum_eq_zero fun i hi=> ?_
 rw[(face_degree k j i).coeff_eq_zero (by omega:x.degree≠g j+i),mul_zero]
theorem read_row(hb:Box H)(hp:lineX α^m∣tube α β H)
  (hn:x.degree=n)(hw:q+ord x≤4+m):
  localX α^q∣ ∑j∈cols,sig H α β n j*(face k j (n-g j)).coeff x:=by
 have ht:shear α (∑j∈cols,tape H α β j)=lineX α^4*tube α β H:=by
  rw[tube_sum hb,map_sum,mul_sum]
  exact sum_congr rfl fun j hj=>at_tape hj H α β
 obtain⟨F,hF⟩:=hp
 rw[hF,←mul_assoc,←pow_add,lineX,←map_pow] at ht
 have he:=congrArg (fun G:Form k=>G.coeff x) ht
 simp only[shear_coeff,MvPolynomial.coeff_sum,MvPolynomial.coeff_C_mul,at_coeff H α β _ hn] at he
 have hh:=dvd_mul_of_dvd_left (pow_dvd_pow (localX α) hw) (F.coeff x)
 rw[←he,add_comm q,pow_add] at hh
 exact(mul_dvd_mul_iff_left (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero α))).mp hh
def ways(j:Col):ℕ→ℕ→ℕ→ℕ→ℕ→ℕ
 | 0,a,b,c,d=>if j=(a,b,c)∧d=0 then 1 else 0
 | i+1,a,b,c,d=>
  (if a=0 then 0 else ways j i (a-1) b c d) +
  (if b=0 then 0 else ways j i a (b-1) c d) +
  (if c=0 then 0 else ways j i a b (c-1) d) +
  (if d=0 then 0 else ways j i a b c (d-1))
theorem way(k:Type)[Field k](j:Col)(i a b c d:ℕ):
  (face k j i).coeff (vec a b c d)=(ways j i a b c d:Polynomial k):=by
 induction i generalizing a b c d with
 | zero=>
  have hh:base j=vec a b c d↔j=(a,b,c)∧d=0:=by
   constructor
   · intro he
     have h₀:j.1=a:=congrArg (fun x:Shape=>x 0) he
     have h₁:j.2.1=b:=congrArg (fun x:Shape=>x 1) he
     have h₂:j.2.2=c:=congrArg (fun x:Shape=>x 2) he
     have h₃:0=d:=congrArg (fun x:Shape=>x 3) he
     rw[←h₀,←h₁,←h₂,←h₃]
     exact⟨rfl,rfl⟩
   rintro ⟨rfl,rfl⟩
   rfl
  simp only[face,pow_zero,mul_one,MvPolynomial.coeff_monomial,hh,ways]
  split<;>simp
 | succ i ih=>
  have ha:vec a b c d-Finsupp.single 0 1=vec (a-1) b c d:=by
   ext u;fin_cases u<;>simp[vec,Finsupp.single_apply]
  have hb:vec a b c d-Finsupp.single 1 1=vec a (b-1) c d:=by
   ext u;fin_cases u<;>simp[vec,Finsupp.single_apply]
  have hc:vec a b c d-Finsupp.single 2 1=vec a b (c-1) d:=by
   ext u;fin_cases u<;>simp[vec,Finsupp.single_apply]
  have hd:vec a b c d-Finsupp.single 3 1=vec a b c (d-1):=by
   ext u;fin_cases u<;>simp[vec,Finsupp.single_apply]
  have hh:face k j (i+1)=face k j i*(MvPolynomial.X 0+MvPolynomial.X 1+MvPolynomial.X 2+MvPolynomial.X 3):=by
   rw[face,face,pow_succ,←mul_assoc];rfl
  rw[hh,ways]
  simp only[mul_add,MvPolynomial.coeff_add,MvPolynomial.coeff_mul_X',Finsupp.mem_support_iff,ha,hb,hc,hd,
   show vec a b c d 0=a from rfl,show vec a b c d 1=b from rfl,show vec a b c d 2=c from rfl,
   show vec a b c d 3=d from rfl,ih,ite_not,Nat.cast_add,apply_ite Nat.cast,Nat.cast_zero]
def num(n:ℕ)(x j:Col):=
 ways j (n-g j) (n-g x) x.1 x.2.1 x.2.2
abbrev Paper:=List (ℤ×Col)
def total(n:ℕ)(j:Col):Paper→ℤ
 | []=>0
 | (p,x)::L=>p*(num n x j:ℤ)+total n j L
def good(n m e:ℕ)(x:Col):=
 g x≤n∧n+e+g x+r x≤4+m
instance (n m e:ℕ) (x:Col):Decidable (good n m e x):=by unfold good;infer_instance
theorem one_line{x:Col}{e:ℕ}(hb:Box H)(hp:lineX α^m∣tube α β H)(hx:good n m e x):
  localX α^(n+e)∣ ∑j∈cols,(num n x j:Polynomial k)*sig H α β n j:=by
 have h₀:(tagVec (n-g x) x).degree=n:=by rw[tag_deg,Nat.sub_add_cancel hx.1]
 have h₁:n+e+ord (tagVec (n-g x) x)≤4+m:=by
  rw[ord_eq]
  change n+e+(x.1+2*x.2.1+3*x.2.2)≤4+m
  have hh:=hx.2
  unfold g r at hh
  omega
 have hh:=read_row hb hp h₀ h₁
 simp only[tagVec,way] at hh
 simp only[num,mul_comm _ (sig H α β n _)]
 exact hh
theorem many_lines{L:Paper}{e:ℕ}(hb:Box H)(hp:lineX α^m∣tube α β H)
  (hx:∀p∈L,good n m e p.2):
  localX α^(n+e)∣ ∑j∈cols,(total n j L:Polynomial k)*sig H α β n j:=by
 induction L with
 | nil=>simp[total]
 | cons p L ih=>
  rcases p with ⟨p,x⟩
  have h₀:good n m e x:=hx (p,x) (by simp)
  specialize ih (fun i hi=>hx i (List.mem_cons_of_mem _ hi))
  have h₁:=dvd_add (dvd_mul_of_dvd_right (one_line hb hp h₀) (p:Polynomial k)) ih
  simpa only[total,Int.cast_add,Int.cast_mul,Int.cast_natCast,add_mul,mul_assoc,
   sum_add_distrib,←mul_sum] using h₁
variable{e:ℕ}{A:Finset Col}{L:Paper}
def live(A:Finset Col)(n e:ℕ)(j:Col):=
 g j≤n∧n≤cap j∧j∉A∧4<g j+r j+e
instance (A:Finset Col) (n e:ℕ) (j:Col):Decidable (live A n e j):=
 by unfold live;infer_instance
def ticket(A:Finset Col)(j:Col)(n m e u:ℕ)(L:Paper):=
 j∈cols∧g j≤n∧g j+r j=4∧(u=1∨u=2) ∧
  (∀p∈L,good n m e p.2)∧(∀x∈cols,live A n e x →
   total n x L=if x=j then (u:ℤ) else 0)
instance (A:Finset Col) (j:Col) (n m e u:ℕ) (L:Paper):Decidable (ticket A j n m e u L):=
 by unfold ticket;infer_instance
theorem skipped(hb:Box H)(ha:∀x∈A,part H x=0)
  (hc:j∈cols)(hj:¬live A n e j)(α β:k):localX α^(n+e)∣sig H α β n j:=by
 unfold sig
 split
 case isFalse=>exact dvd_zero _
 case isTrue h=>
  unfold input
  by_cases h₁:j∈A
  · rw[shifted,ha _ h₁,map_zero,Polynomial.coeff_zero,mul_zero]
    exact dvd_zero _
  by_cases h₂:cap j<n
  · have he:(shifted H β j).natDegree<n-g j:=by
     have hh:g j≤cap j:=by have:=(stats hc).2;unfold cap;split<;>omega
     rw[shifted,Polynomial.natDegree_taylor];have:=part_size hb j;omega
    rw[Polynomial.coeff_eq_zero_of_natDegree_lt he,mul_zero]
    exact dvd_zero _
  have hl:g j+r j+e≤4:=le_of_not_gt fun h₃=>hj ⟨h,by omega,h₁,h₃⟩
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _
theorem isolate(hb:Box H)(ha:∀x∈A,part H x=0)
  (hp:lineX α^m∣tube α β H)(ht:ticket A j n m e u L):
  localX α^(n+e)∣(u:Polynomial k)*sig H α β n j:=by
 obtain⟨hj,_,_,_,hx,hy⟩:=ht
 have hh:=many_lines hb hp hx
 have he:localX α^(n+e)∣ ∑x∈cols,
   (((total n x L:Polynomial k)-(if x=j then (u:Polynomial k) else 0))*sig H α β n x):=by
  refine Finset.dvd_sum fun x hx'=> ?_
  by_cases h:live A n e x
  · rw[hy x hx' h]
    split<;>simp
  exact dvd_mul_of_dvd_right (skipped hb ha hx' h _ _) _
 simp only[sub_mul,sum_sub_distrib,ite_mul,zero_mul,sum_ite_eq',if_pos hj] at he
 simpa only[sub_sub_cancel] using dvd_sub hh he
variable[CharP k 2130706433]
theorem small_unit(k:Type)[Field k][CharP k 2130706433](u:ℕ)(hu:0<u)(hs:u<2130706433):
  IsUnit (u:Polynomial k):=by
 have he:(u:k)≠0:=(CharP.cast_eq_zero_iff k 2130706433 u).not.mpr (Nat.not_dvd_of_pos_of_lt hu hs)
 simpa only[map_natCast] using (isUnit_iff_ne_zero.mpr he).map (Polynomial.C:k →+* Polynomial k)
theorem extract(hb:Box H)(ha:∀x∈A,part H x=0)(hp:lineX α^m∣tube α β H)
  (ht:ticket A j n m e u L):
  localX α^e∣(shifted H β j).coeff (n-g j):=by
 have hh:=isolate hb ha hp ht
 obtain⟨hj,hg,hr,hu,_⟩:=ht
 have hv:IsUnit ((u:Polynomial k)*fac k j):=by
  refine(small_unit k u (by omega) (by omega)).mul ?_
  have h₀:IsUnit (2:Polynomial k):=by simpa using small_unit k 2 Dp Dp
  have h₁:IsUnit (6:Polynomial k):=by simpa using small_unit k 6 Dp Dp
  exact(h₀.neg.pow _).mul (h₁.pow _)
 rw[sig,if_pos hg,input,show 4+(n-g j)-r j=n by omega,pow_add,
  show ∀a b c d:Polynomial k,a*(b*c*d)=a*c*(b*d) by intros;ring] at hh
 have hm:=(hv.dvd_mul_left).mp hh
 exact(mul_dvd_mul_iff_left (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero α))).mp hm
set_option maxHeartbeats 10000000
def tier(a b i m t:ℕ):=m≤2*t+i+a∧m≤t+i+b
theorem ticket_out(hb:Box H)(ha:∀x∈A,part H x=0)(hp:lineX α^m∣tube α β H)
  {b:ℕ}(ht:ticket A j n b e u L)
  (hn:(shifted H β j).coeff (n-g j)≠0):
  b≤m→e≤Polynomial.rootMultiplicity α ((shifted H β j).coeff (n-g j)):=
 fun hh=>(Polynomial.le_rootMultiplicity_iff hn).mpr (extract hb ha ((pow_dvd_pow _ hh).trans hp) ht)
theorem ticket_tail(hb:Box H)(ha:∀x∈A,part H x=0)(hp:lineX α^m∣tube α β H)
  {b:ℕ}(ht:ticket A j n b e u L)(he:5≤e)
  (hn:(shifted H β j).coeff (n-g j)≠0):
  b≤m→e+(m-b)≤Polynomial.rootMultiplicity α ((shifted H β j).coeff (n-g j)):=by
 intro hm
 have ht':ticket A j n m (e+(m-b)) u L:=by
  obtain⟨hc,hh,hr,hu,hg,ht⟩:=ht
  refine⟨hc,hh,hr,hu,?_,?_⟩
  · intro p hp'
    specialize hg p hp'
    unfold good at hg ⊢
    omega
  intro x hx hl
  apply ht x hx
  unfold live at hl ⊢
  exact⟨hl.1,hl.2.1,hl.2.2.1,by omega⟩
 exact ticket_out hb ha hp ht' hn le_rfl
theorem nv7T(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (1,0,1)).coeff 0≠0):
  tier 0 2 0 m (Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 0)):=by
 have h1:1≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 0):=
  ticket_out (j:=(1,0,1)) (n:=2) (b:=1) (e:=1) (u:=1) (L:=[(1,(0,1,0))]) hb ha hp Kq hn
 have h3:3≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 0):=
  ticket_out (j:=(1,0,1)) (n:=2) (b:=3) (e:=2) (u:=1) (L:=[(-1,(1,1,0)),(1,(0,1,0))]) hb ha hp Kq hn
 have h5:5≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 0):=
  ticket_out (j:=(1,0,1)) (n:=2) (b:=5) (e:=3) (u:=1) (L:=[(1,(0,1,0)),(-1,(0,2,0))]) hb ha hp Kq hn
 have h6:6≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 0):=
  ticket_out (j:=(1,0,1)) (n:=2) (b:=6) (e:=4) (u:=1) (L:=[(1,(0,1,0)),(-1,(0,0,1)),(-1,(0,2,0))]) hb ha hp Kq hn
 have h7:7≤ m→5+(m-7)≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 0):=
  ticket_tail (j:=(1,0,1)) (n:=2) (b:=7) (e:=5) (u:=1) (L:=[(1,(1,0,1)),(1,(0,1,0)),(-1,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega
theorem nv7U(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (1,0,1)).coeff 1≠0):
  tier 0 2 1 m (Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 1)):=by
 have h2:2≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 1):=
  ticket_out (j:=(1,0,1)) (n:=3) (b:=2) (e:=1) (u:=1) (L:=[(1,(0,1,0))]) hb ha hp Kq hn
 have h4:4≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 1):=
  ticket_out (j:=(1,0,1)) (n:=3) (b:=4) (e:=2) (u:=1) (L:=[(-1,(1,1,0)),(1,(2,0,0)),(2,(0,1,0)),(-1,(3,0,0))]) hb ha hp Kq hn
 have h6:6≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 1):=
  ticket_out (j:=(1,0,1)) (n:=3) (b:=6) (e:=3) (u:=1) (L:=[(2,(0,1,0)),(-2,(0,0,1)),(-1,(0,2,0))]) hb ha hp Kq hn
 have h7:7≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 1):=
  ticket_out (j:=(1,0,1)) (n:=3) (b:=7) (e:=4) (u:=1) (L:=[(1,(1,0,1)),(2,(0,1,0)),(-2,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h8:8≤ m→5+(m-8)≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 1):=
  ticket_tail (j:=(1,0,1)) (n:=3) (b:=8) (e:=5) (u:=1) (L:=[(1,(1,0,1)),(2,(0,1,0)),(-2,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega
theorem nv7V(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (1,0,1)).coeff 2≠0):
  tier 0 2 2 m (Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 2)):=by
 have h3:3≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 2):=
  ticket_out (j:=(1,0,1)) (n:=4) (b:=3) (e:=1) (u:=1) (L:=[(1,(0,1,0))]) hb ha hp Kq hn
 have h5:5≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 2):=
  ticket_out (j:=(1,0,1)) (n:=4) (b:=5) (e:=2) (u:=1) (L:=[(-1,(1,1,0)),(3,(0,1,0)),(2,(2,0,0)),(-2,(0,0,1)),(-1,(3,0,0)),(-1,(1,0,0))]) hb ha hp Kq hn
 have h7:7≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 2):=
  ticket_out (j:=(1,0,1)) (n:=4) (b:=7) (e:=3) (u:=1) (L:=[(1,(1,0,1)),(3,(0,1,0)),(-3,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h8:8≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 2):=
  ticket_out (j:=(1,0,1)) (n:=4) (b:=8) (e:=4) (u:=1) (L:=[(1,(1,0,1)),(3,(0,1,0)),(-3,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h9:9≤ m→5+(m-9)≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 2):=
  ticket_tail (j:=(1,0,1)) (n:=4) (b:=9) (e:=5) (u:=1) (L:=[(1,(1,0,1)),(3,(0,1,0)),(-3,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega
theorem nv7W(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (1,0,1)).coeff 3≠0):
  tier 0 2 3 m (Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 3)):=by
 have h4:4≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 3):=
  ticket_out (j:=(1,0,1)) (n:=5) (b:=4) (e:=1) (u:=1) (L:=[(1,(0,1,0)),(-1,(0,0,0))]) hb ha hp Kq hn
 have h6:6≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 3):=
  ticket_out (j:=(1,0,1)) (n:=5) (b:=6) (e:=2) (u:=1) (L:=[(-1,(1,1,0)),(1,(0,0,0)),(4,(0,1,0)),(-2,(0,0,1)),(3,(2,0,0)),(-1,(3,0,0)),(-3,(1,0,0))]) hb ha hp Kq hn
 have h8:8≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 3):=
  ticket_out (j:=(1,0,1)) (n:=5) (b:=8) (e:=3) (u:=1) (L:=[(1,(1,0,1)),(4,(0,1,0)),(-4,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h9:9≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 3):=
  ticket_out (j:=(1,0,1)) (n:=5) (b:=9) (e:=4) (u:=1) (L:=[(1,(1,0,1)),(4,(0,1,0)),(-4,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h10:10≤ m→5+(m-10)≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 3):=
  ticket_tail (j:=(1,0,1)) (n:=5) (b:=10) (e:=5) (u:=1) (L:=[(1,(1,0,1)),(4,(0,1,0)),(-4,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega
theorem nv7X(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (1,0,1)).coeff 4≠0):
  tier 0 2 4 m (Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 4)):=by
 have h5:5≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 4):=
  ticket_out (j:=(1,0,1)) (n:=6) (b:=5) (e:=1) (u:=1) (L:=[(1,(0,1,0)),(-2,(0,0,0))]) hb ha hp Kq hn
 have h7:7≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 4):=
  ticket_out (j:=(1,0,1)) (n:=6) (b:=7) (e:=2) (u:=1) (L:=[(-1,(1,1,0)),(4,(0,0,0)),(5,(0,1,0)),(-2,(0,0,1)),(4,(2,0,0)),(-1,(3,0,0)),(-6,(1,0,0))]) hb ha hp Kq hn
 have h9:9≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 4):=
  ticket_out (j:=(1,0,1)) (n:=6) (b:=9) (e:=3) (u:=1) (L:=[(1,(1,0,1)),(5,(0,1,0)),(-5,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h10:10≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 4):=
  ticket_out (j:=(1,0,1)) (n:=6) (b:=10) (e:=4) (u:=1) (L:=[(1,(1,0,1)),(5,(0,1,0)),(-5,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h11:11≤ m→5+(m-11)≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 4):=
  ticket_tail (j:=(1,0,1)) (n:=6) (b:=11) (e:=5) (u:=1) (L:=[(1,(1,0,1)),(5,(0,1,0)),(-5,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega
theorem nv7Y(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (1,0,1)).coeff 5≠0):
  tier 0 2 5 m (Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 5)):=by
 have h6:6≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 5):=
  ticket_out (j:=(1,0,1)) (n:=7) (b:=6) (e:=1) (u:=1) (L:=[(1,(0,1,0)),(-3,(0,0,0))]) hb ha hp Kq hn
 have h8:8≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 5):=
  ticket_out (j:=(1,0,1)) (n:=7) (b:=8) (e:=2) (u:=1) (L:=[(-1,(1,1,0)),(10,(0,0,0)),(6,(0,1,0)),(-2,(0,0,1)),(5,(2,0,0)),(-1,(3,0,0)),(-10,(1,0,0))]) hb ha hp Kq hn
 have h10:10≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 5):=
  ticket_out (j:=(1,0,1)) (n:=7) (b:=10) (e:=3) (u:=1) (L:=[(1,(1,0,1)),(6,(0,1,0)),(-6,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h11:11≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 5):=
  ticket_out (j:=(1,0,1)) (n:=7) (b:=11) (e:=4) (u:=1) (L:=[(1,(1,0,1)),(6,(0,1,0)),(-6,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h12:12≤ m→5+(m-12)≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 5):=
  ticket_tail (j:=(1,0,1)) (n:=7) (b:=12) (e:=5) (u:=1) (L:=[(1,(1,0,1)),(6,(0,1,0)),(-6,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega
theorem nv7Z(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (1,0,1)).coeff 6≠0):
  tier 0 2 6 m (Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 6)):=by
 have h7:7≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 6):=
  ticket_out (j:=(1,0,1)) (n:=8) (b:=7) (e:=1) (u:=1) (L:=[(1,(0,1,0)),(-4,(0,0,0))]) hb ha hp Kq hn
 have h9:9≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 6):=
  ticket_out (j:=(1,0,1)) (n:=8) (b:=9) (e:=2) (u:=1) (L:=[(-1,(1,1,0)),(20,(0,0,0)),(7,(0,1,0)),(-2,(0,0,1)),(6,(2,0,0)),(-1,(3,0,0)),(-15,(1,0,0))]) hb ha hp Kq hn
 have h11:11≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 6):=
  ticket_out (j:=(1,0,1)) (n:=8) (b:=11) (e:=3) (u:=1) (L:=[(1,(1,0,1)),(7,(0,1,0)),(-7,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h12:12≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 6):=
  ticket_out (j:=(1,0,1)) (n:=8) (b:=12) (e:=4) (u:=1) (L:=[(1,(1,0,1)),(7,(0,1,0)),(-7,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h13:13≤ m→5+(m-13)≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 6):=
  ticket_tail (j:=(1,0,1)) (n:=8) (b:=13) (e:=5) (u:=1) (L:=[(1,(1,0,1)),(7,(0,1,0)),(-7,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega
theorem nv70(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (1,0,1)).coeff 7≠0):
  tier 0 2 7 m (Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 7)):=by
 have h8:8≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 7):=
  ticket_out (j:=(1,0,1)) (n:=9) (b:=8) (e:=1) (u:=1) (L:=[(1,(0,1,0))]) hb ha hp Kq hn
 have h10:10≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 7):=
  ticket_out (j:=(1,0,1)) (n:=9) (b:=10) (e:=2) (u:=1) (L:=[(-1,(1,1,0)),(7,(1,0,0)),(8,(0,1,0))]) hb ha hp Kq hn
 have h12:12≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 7):=
  ticket_out (j:=(1,0,1)) (n:=9) (b:=12) (e:=3) (u:=1) (L:=[(-35,(0,0,0)),(8,(0,1,0)),(-1,(0,2,0))]) hb ha hp Kq hn
 have h13:13≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 7):=
  ticket_out (j:=(1,0,1)) (n:=9) (b:=13) (e:=4) (u:=1) (L:=[(-28,(0,0,0)),(8,(0,1,0)),(-1,(0,0,1)),(-1,(0,2,0))]) hb ha hp Kq hn
 have h14:14≤ m→5+(m-14)≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 7):=
  ticket_tail (j:=(1,0,1)) (n:=9) (b:=14) (e:=5) (u:=1) (L:=[(1,(1,0,1)),(8,(0,1,0)),(-8,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega
theorem nv71(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (1,0,1)).coeff 8≠0):
  tier 0 2 8 m (Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 8)):=by
 have h9:9≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 8):=
  ticket_out (j:=(1,0,1)) (n:=10) (b:=9) (e:=1) (u:=1) (L:=[(1,(0,1,0))]) hb ha hp Kq hn
 have h11:11≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 8):=
  ticket_out (j:=(1,0,1)) (n:=10) (b:=11) (e:=2) (u:=1) (L:=[(-1,(1,1,0)),(8,(1,0,0)),(9,(0,1,0))]) hb ha hp Kq hn
 have h13:13≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 8):=
  ticket_out (j:=(1,0,1)) (n:=10) (b:=13) (e:=3) (u:=1) (L:=[(-44,(0,0,0)),(9,(0,1,0)),(-1,(0,2,0))]) hb ha hp Kq hn
 have h14:14≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 8):=
  ticket_out (j:=(1,0,1)) (n:=10) (b:=14) (e:=4) (u:=1) (L:=[(-36,(0,0,0)),(9,(0,1,0)),(-1,(0,0,1)),(-1,(0,2,0))]) hb ha hp Kq hn
 have h15:15≤ m→5+(m-15)≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 8):=
  ticket_tail (j:=(1,0,1)) (n:=10) (b:=15) (e:=5) (u:=1) (L:=[(1,(1,0,1)),(9,(0,1,0)),(-9,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega
theorem all101(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(i:ℕ)(hn:(shifted H β (1,0,1)).coeff i≠0):
  tier 0 2 i m (Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff i)):=by
 have he:i≤8:=by
  have h₀:=Polynomial.le_natDegree_of_ne_zero hn
  rw[shifted,Polynomial.natDegree_taylor] at h₀
  exact h₀.trans (show(part H (1,0,1)).natDegree≤8 from part_size hb (1,0,1))
 interval_cases i
 · exact nv7T hb ha hp hn
 · exact nv7U hb ha hp hn
 · exact nv7V hb ha hp hn
 · exact nv7W hb ha hp hn
 · exact nv7X hb ha hp hn
 · exact nv7Y hb ha hp hn
 · exact nv7Z hb ha hp hn
 · exact nv70 hb ha hp hn
 · exact nv71 hb ha hp hn
theorem nv7K(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (0,2,0)).coeff 0≠0):
  tier 0 2 0 m (Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 0)):=by
 have h1:1≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 0):=
  ticket_out (j:=(0,2,0)) (n:=2) (b:=1) (e:=1) (u:=1) (L:=[(1,(2,0,0))]) hb ha hp Kq hn
 have h3:3≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 0):=
  ticket_out (j:=(0,2,0)) (n:=2) (b:=3) (e:=2) (u:=1) (L:=[(1,(2,0,0))]) hb ha hp Kq hn
 have h5:5≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 0):=
  ticket_out (j:=(0,2,0)) (n:=2) (b:=5) (e:=3) (u:=1) (L:=[(1,(0,2,0)),(-1,(1,1,0)),(1,(2,0,0))]) hb ha hp Kq hn
 have h6:6≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 0):=
  ticket_out (j:=(0,2,0)) (n:=2) (b:=6) (e:=4) (u:=1) (L:=[(1,(0,2,0)),(-1,(1,1,0)),(1,(2,0,0))]) hb ha hp Kq hn
 have h7:7≤ m→5+(m-7)≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 0):=
  ticket_tail (j:=(0,2,0)) (n:=2) (b:=7) (e:=5) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega
theorem nv7L(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (0,2,0)).coeff 1≠0):
  tier 0 2 1 m (Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 1)):=by
 have h2:2≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 1):=
  ticket_out (j:=(0,2,0)) (n:=3) (b:=2) (e:=1) (u:=1) (L:=[(1,(2,0,0))]) hb ha hp Kq hn
 have h4:4≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 1):=
  ticket_out (j:=(0,2,0)) (n:=3) (b:=4) (e:=2) (u:=1) (L:=[(1,(3,0,0))]) hb ha hp Kq hn
 have h6:6≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 1):=
  ticket_out (j:=(0,2,0)) (n:=3) (b:=6) (e:=3) (u:=1) (L:=[(1,(0,2,0)),(-1,(1,1,0)),(1,(2,0,0))]) hb ha hp Kq hn
 have h7:7≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 1):=
  ticket_out (j:=(0,2,0)) (n:=3) (b:=7) (e:=4) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h8:8≤ m→5+(m-8)≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 1):=
  ticket_tail (j:=(0,2,0)) (n:=3) (b:=8) (e:=5) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega
theorem nv7M(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (0,2,0)).coeff 2≠0):
  tier 0 2 2 m (Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 2)):=by
 have h3:3≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 2):=
  ticket_out (j:=(0,2,0)) (n:=4) (b:=3) (e:=1) (u:=1) (L:=[(1,(2,0,0)),(-1,(1,0,0))]) hb ha hp Kq hn
 have h5:5≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 2):=
  ticket_out (j:=(0,2,0)) (n:=4) (b:=5) (e:=2) (u:=1) (L:=[(1,(3,0,0)),(1,(1,0,0)),(-1,(2,0,0)),(-1,(0,0,1))]) hb ha hp Kq hn
 have h7:7≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 2):=
  ticket_out (j:=(0,2,0)) (n:=4) (b:=7) (e:=3) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h8:8≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 2):=
  ticket_out (j:=(0,2,0)) (n:=4) (b:=8) (e:=4) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h9:9≤ m→5+(m-9)≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 2):=
  ticket_tail (j:=(0,2,0)) (n:=4) (b:=9) (e:=5) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega
theorem nv7N(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (0,2,0)).coeff 3≠0):
  tier 0 2 3 m (Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 3)):=by
 have h4:4≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 3):=
  ticket_out (j:=(0,2,0)) (n:=5) (b:=4) (e:=1) (u:=1) (L:=[(1,(2,0,0)),(-2,(1,0,0)),(2,(0,0,0))]) hb ha hp Kq hn
 have h6:6≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 3):=
  ticket_out (j:=(0,2,0)) (n:=5) (b:=6) (e:=2) (u:=1) (L:=[(1,(3,0,0)),(3,(1,0,0)),(-2,(2,0,0)),(-2,(0,0,0)),(-1,(0,0,1))]) hb ha hp Kq hn
 have h8:8≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 3):=
  ticket_out (j:=(0,2,0)) (n:=5) (b:=8) (e:=3) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h9:9≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 3):=
  ticket_out (j:=(0,2,0)) (n:=5) (b:=9) (e:=4) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h10:10≤ m→5+(m-10)≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 3):=
  ticket_tail (j:=(0,2,0)) (n:=5) (b:=10) (e:=5) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega
theorem nv7O(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (0,2,0)).coeff 4≠0):
  tier 0 2 4 m (Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 4)):=by
 have h5:5≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 4):=
  ticket_out (j:=(0,2,0)) (n:=6) (b:=5) (e:=1) (u:=1) (L:=[(1,(2,0,0)),(5,(0,0,0)),(-3,(1,0,0))]) hb ha hp Kq hn
 have h7:7≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 4):=
  ticket_out (j:=(0,2,0)) (n:=6) (b:=7) (e:=2) (u:=1) (L:=[(1,(3,0,0)),(-7,(0,0,0)),(6,(1,0,0)),(-1,(0,0,1)),(-3,(2,0,0))]) hb ha hp Kq hn
 have h9:9≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 4):=
  ticket_out (j:=(0,2,0)) (n:=6) (b:=9) (e:=3) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h10:10≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 4):=
  ticket_out (j:=(0,2,0)) (n:=6) (b:=10) (e:=4) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h11:11≤ m→5+(m-11)≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 4):=
  ticket_tail (j:=(0,2,0)) (n:=6) (b:=11) (e:=5) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega
theorem nv7P(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (0,2,0)).coeff 5≠0):
  tier 0 2 5 m (Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 5)):=by
 have h6:6≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 5):=
  ticket_out (j:=(0,2,0)) (n:=7) (b:=6) (e:=1) (u:=1) (L:=[(1,(2,0,0)),(9,(0,0,0)),(-4,(1,0,0))]) hb ha hp Kq hn
 have h8:8≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 5):=
  ticket_out (j:=(0,2,0)) (n:=7) (b:=8) (e:=2) (u:=1) (L:=[(1,(3,0,0)),(-16,(0,0,0)),(10,(1,0,0)),(-1,(0,0,1)),(-4,(2,0,0))]) hb ha hp Kq hn
 have h10:10≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 5):=
  ticket_out (j:=(0,2,0)) (n:=7) (b:=10) (e:=3) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h11:11≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 5):=
  ticket_out (j:=(0,2,0)) (n:=7) (b:=11) (e:=4) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h12:12≤ m→5+(m-12)≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 5):=
  ticket_tail (j:=(0,2,0)) (n:=7) (b:=12) (e:=5) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega
theorem nv7Q(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (0,2,0)).coeff 6≠0):
  tier 0 2 6 m (Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 6)):=by
 have h7:7≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 6):=
  ticket_out (j:=(0,2,0)) (n:=8) (b:=7) (e:=1) (u:=1) (L:=[(1,(2,0,0)),(14,(0,0,0)),(-5,(1,0,0))]) hb ha hp Kq hn
 have h9:9≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 6):=
  ticket_out (j:=(0,2,0)) (n:=8) (b:=9) (e:=2) (u:=1) (L:=[(1,(3,0,0)),(-30,(0,0,0)),(15,(1,0,0)),(-1,(0,0,1)),(-5,(2,0,0))]) hb ha hp Kq hn
 have h11:11≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 6):=
  ticket_out (j:=(0,2,0)) (n:=8) (b:=11) (e:=3) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h12:12≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 6):=
  ticket_out (j:=(0,2,0)) (n:=8) (b:=12) (e:=4) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h13:13≤ m→5+(m-13)≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 6):=
  ticket_tail (j:=(0,2,0)) (n:=8) (b:=13) (e:=5) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega
theorem nv7R(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (0,2,0)).coeff 7≠0):
  tier 0 2 7 m (Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 7)):=by
 have h8:8≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 7):=
  ticket_out (j:=(0,2,0)) (n:=9) (b:=8) (e:=1) (u:=1) (L:=[(1,(2,0,0))]) hb ha hp Kq hn
 have h10:10≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 7):=
  ticket_out (j:=(0,2,0)) (n:=9) (b:=10) (e:=2) (u:=1) (L:=[(1,(2,0,0)),(-7,(1,0,0))]) hb ha hp Kq hn
 have h12:12≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 7):=
  ticket_out (j:=(0,2,0)) (n:=9) (b:=12) (e:=3) (u:=1) (L:=[(1,(0,2,0)),(-1,(1,1,0)),(1,(2,0,0))]) hb ha hp Kq hn
 have h13:13≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 7):=
  ticket_out (j:=(0,2,0)) (n:=9) (b:=13) (e:=4) (u:=1) (L:=[(1,(0,2,0)),(-1,(1,1,0)),(1,(2,0,0))]) hb ha hp Kq hn
 have h14:14≤ m→5+(m-14)≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 7):=
  ticket_tail (j:=(0,2,0)) (n:=9) (b:=14) (e:=5) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega
theorem nv7S(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (0,2,0)).coeff 8≠0):
  tier 0 2 8 m (Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 8)):=by
 have h9:9≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 8):=
  ticket_out (j:=(0,2,0)) (n:=10) (b:=9) (e:=1) (u:=1) (L:=[(1,(2,0,0))]) hb ha hp Kq hn
 have h11:11≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 8):=
  ticket_out (j:=(0,2,0)) (n:=10) (b:=11) (e:=2) (u:=1) (L:=[(1,(2,0,0)),(-8,(1,0,0))]) hb ha hp Kq hn
 have h13:13≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 8):=
  ticket_out (j:=(0,2,0)) (n:=10) (b:=13) (e:=3) (u:=1) (L:=[(1,(0,2,0)),(-1,(1,1,0)),(1,(2,0,0))]) hb ha hp Kq hn
 have h14:14≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 8):=
  ticket_out (j:=(0,2,0)) (n:=10) (b:=14) (e:=4) (u:=1) (L:=[(1,(0,2,0)),(-1,(1,1,0)),(1,(2,0,0))]) hb ha hp Kq hn
 have h15:15≤ m→5+(m-15)≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 8):=
  ticket_tail (j:=(0,2,0)) (n:=10) (b:=15) (e:=5) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega
theorem all020(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(i:ℕ)(hn:(shifted H β (0,2,0)).coeff i≠0):
  tier 0 2 i m (Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff i)):=by
 have he:i≤8:=by
  have h₀:=Polynomial.le_natDegree_of_ne_zero hn
  rw[shifted,Polynomial.natDegree_taylor] at h₀
  exact h₀.trans (show(part H (0,2,0)).natDegree≤8 from part_size hb (0,2,0))
 interval_cases i
 · exact nv7K hb ha hp hn
 · exact nv7L hb ha hp hn
 · exact nv7M hb ha hp hn
 · exact nv7N hb ha hp hn
 · exact nv7O hb ha hp hn
 · exact nv7P hb ha hp hn
 · exact nv7Q hb ha hp hn
 · exact nv7R hb ha hp hn
 · exact nv7S hb ha hp hn
theorem nv8N(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0)}:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (2,1,0)).coeff 0≠0):
  tier 1 3 0 m (Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 0)):=by
 have h2:2≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 0):=
  ticket_out (j:=(2,1,0)) (n:=3) (b:=2) (e:=1) (u:=1) (L:=[(1,(1,0,0))]) hb ha hp Kq hn
 have h4:4≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 0):=
  ticket_out (j:=(2,1,0)) (n:=3) (b:=4) (e:=2) (u:=1) (L:=[(-1,(2,0,0)),(1,(1,0,0))]) hb ha hp Kq hn
 have h6:6≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 0):=
  ticket_out (j:=(2,1,0)) (n:=3) (b:=6) (e:=3) (u:=1) (L:=[(1,(3,0,0)),(1,(1,0,0)),(-1,(2,0,0)),(-1,(0,0,1))]) hb ha hp Kq hn
 have h7:7≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 0):=
  ticket_out (j:=(2,1,0)) (n:=3) (b:=7) (e:=4) (u:=1) (L:=[(1,(3,0,0)),(-2,(0,1,0)),(1,(1,0,0)),(1,(0,0,1)),(1,(1,1,0)),(-2,(2,0,0))]) hb ha hp Kq hn
 have h8:8≤ m→5+(m-8)≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 0):=
  ticket_tail (j:=(2,1,0)) (n:=3) (b:=8) (e:=5) (u:=1) (L:=[(-1,(2,1,0)),(1,(1,0,0)),(-1,(0,1,0)),(-2,(2,0,0)),(1,(1,1,0)),(3,(3,0,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega
theorem nv8O(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0)}:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (2,1,0)).coeff 1≠0):
  tier 1 3 1 m (Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 1)):=by
 have h3:3≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 1):=
  ticket_out (j:=(2,1,0)) (n:=4) (b:=3) (e:=1) (u:=1) (L:=[(1,(1,0,0))]) hb ha hp Kq hn
 have h5:5≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 1):=
  ticket_out (j:=(2,1,0)) (n:=4) (b:=5) (e:=2) (u:=1) (L:=[(-1,(2,0,0)),(2,(1,0,0)),(-2,(0,0,1))]) hb ha hp Kq hn
 have h7:7≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 1):=
  ticket_out (j:=(2,1,0)) (n:=4) (b:=7) (e:=3) (u:=1) (L:=[(1,(3,0,0)),(-6,(0,1,0)),(3,(1,0,0)),(3,(0,0,1)),(2,(1,1,0)),(-4,(2,0,0))]) hb ha hp Kq hn
 have h8:8≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 1):=
  ticket_out (j:=(2,1,0)) (n:=4) (b:=8) (e:=4) (u:=1) (L:=[(-1,(2,1,0)),(3,(1,0,0)),(-3,(0,1,0)),(-4,(2,0,0)),(2,(1,1,0)),(3,(3,0,0))]) hb ha hp Kq hn
 have h9:9≤ m→5+(m-9)≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 1):=
  ticket_tail (j:=(2,1,0)) (n:=4) (b:=9) (e:=5) (u:=1) (L:=[(-1,(2,1,0)),(3,(1,0,0)),(-3,(0,1,0)),(-4,(2,0,0)),(2,(1,1,0)),(3,(3,0,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega
theorem nv8P(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0)}:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (2,1,0)).coeff 2≠0):
  tier 1 3 2 m (Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 2)):=by
 have h4:4≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 2):=
  ticket_out (j:=(2,1,0)) (n:=5) (b:=4) (e:=1) (u:=1) (L:=[(1,(1,0,0)),(-1,(0,0,0))]) hb ha hp Kq hn
 have h6:6≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 2):=
  ticket_out (j:=(2,1,0)) (n:=5) (b:=6) (e:=2) (u:=1) (L:=[(-1,(2,0,0)),(-1,(0,0,0)),(3,(1,0,0)),(-2,(0,0,1))]) hb ha hp Kq hn
 have h8:8≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 2):=
  ticket_out (j:=(2,1,0)) (n:=5) (b:=8) (e:=3) (u:=1) (L:=[(1,(3,0,0)),(-1,(0,0,0)),(6,(1,0,0)),(-8,(0,1,0)),(-5,(2,0,0)),(3,(0,0,1)),(2,(1,1,0))]) hb ha hp Kq hn
 have h9:9≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 2):=
  ticket_out (j:=(2,1,0)) (n:=5) (b:=9) (e:=4) (u:=1) (L:=[(-1,(2,1,0)),(6,(1,0,0)),(-6,(0,1,0)),(-6,(2,0,0)),(3,(1,1,0)),(3,(3,0,0))]) hb ha hp Kq hn
 have h10:10≤ m→5+(m-10)≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 2):=
  ticket_tail (j:=(2,1,0)) (n:=5) (b:=10) (e:=5) (u:=1) (L:=[(-1,(2,1,0)),(6,(1,0,0)),(-6,(0,1,0)),(-6,(2,0,0)),(3,(1,1,0)),(3,(3,0,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega
theorem nv8Q(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0)}:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (2,1,0)).coeff 3≠0):
  tier 1 3 3 m (Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 3)):=by
 have h5:5≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 3):=
  ticket_out (j:=(2,1,0)) (n:=6) (b:=5) (e:=1) (u:=1) (L:=[(1,(1,0,0)),(-2,(0,0,0))]) hb ha hp Kq hn
 have h7:7≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 3):=
  ticket_out (j:=(2,1,0)) (n:=6) (b:=7) (e:=2) (u:=1) (L:=[(-1,(2,0,0)),(-3,(0,0,0)),(4,(1,0,0)),(-2,(0,0,1))]) hb ha hp Kq hn
 have h9:9≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 3):=
  ticket_out (j:=(2,1,0)) (n:=6) (b:=9) (e:=3) (u:=1) (L:=[(1,(3,0,0)),(-4,(0,0,0)),(10,(1,0,0)),(-10,(0,1,0)),(-6,(2,0,0)),(3,(0,0,1)),(2,(1,1,0))]) hb ha hp Kq hn
 have h10:10≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 3):=
  ticket_out (j:=(2,1,0)) (n:=6) (b:=10) (e:=4) (u:=1) (L:=[(-1,(2,1,0)),(10,(1,0,0)),(-10,(0,1,0)),(-8,(2,0,0)),(4,(1,1,0)),(3,(3,0,0))]) hb ha hp Kq hn
 have h11:11≤ m→5+(m-11)≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 3):=
  ticket_tail (j:=(2,1,0)) (n:=6) (b:=11) (e:=5) (u:=1) (L:=[(-1,(2,1,0)),(10,(1,0,0)),(-10,(0,1,0)),(-8,(2,0,0)),(4,(1,1,0)),(3,(3,0,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega
theorem nv8R(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0)}:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (2,1,0)).coeff 4≠0):
  tier 1 3 4 m (Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 4)):=by
 have h6:6≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 4):=
  ticket_out (j:=(2,1,0)) (n:=7) (b:=6) (e:=1) (u:=1) (L:=[(1,(1,0,0)),(-3,(0,0,0))]) hb ha hp Kq hn
 have h8:8≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 4):=
  ticket_out (j:=(2,1,0)) (n:=7) (b:=8) (e:=2) (u:=1) (L:=[(-1,(2,0,0)),(-6,(0,0,0)),(5,(1,0,0)),(-2,(0,0,1))]) hb ha hp Kq hn
 have h10:10≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 4):=
  ticket_out (j:=(2,1,0)) (n:=7) (b:=10) (e:=3) (u:=1) (L:=[(1,(3,0,0)),(-10,(0,0,0)),(15,(1,0,0)),(-12,(0,1,0)),(-7,(2,0,0)),(3,(0,0,1)),(2,(1,1,0))]) hb ha hp Kq hn
 have h11:11≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 4):=
  ticket_out (j:=(2,1,0)) (n:=7) (b:=11) (e:=4) (u:=1) (L:=[(-1,(2,1,0)),(15,(1,0,0)),(-15,(0,1,0)),(-10,(2,0,0)),(5,(1,1,0)),(3,(3,0,0))]) hb ha hp Kq hn
 have h12:12≤ m→5+(m-12)≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 4):=
  ticket_tail (j:=(2,1,0)) (n:=7) (b:=12) (e:=5) (u:=1) (L:=[(-1,(2,1,0)),(15,(1,0,0)),(-15,(0,1,0)),(-10,(2,0,0)),(5,(1,1,0)),(3,(3,0,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega
theorem nv8S(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0)}:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (2,1,0)).coeff 5≠0):
  tier 1 3 5 m (Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 5)):=by
 have h7:7≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 5):=
  ticket_out (j:=(2,1,0)) (n:=8) (b:=7) (e:=1) (u:=1) (L:=[(1,(1,0,0)),(-4,(0,0,0))]) hb ha hp Kq hn
 have h9:9≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 5):=
  ticket_out (j:=(2,1,0)) (n:=8) (b:=9) (e:=2) (u:=1) (L:=[(-1,(2,0,0)),(-10,(0,0,0)),(6,(1,0,0)),(-2,(0,0,1))]) hb ha hp Kq hn
 have h11:11≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 5):=
  ticket_out (j:=(2,1,0)) (n:=8) (b:=11) (e:=3) (u:=1) (L:=[(1,(3,0,0)),(-20,(0,0,0)),(21,(1,0,0)),(-14,(0,1,0)),(-8,(2,0,0)),(3,(0,0,1)),(2,(1,1,0))]) hb ha hp Kq hn
 have h12:12≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 5):=
  ticket_out (j:=(2,1,0)) (n:=8) (b:=12) (e:=4) (u:=1) (L:=[(-1,(2,1,0)),(21,(1,0,0)),(-21,(0,1,0)),(-12,(2,0,0)),(6,(1,1,0)),(3,(3,0,0))]) hb ha hp Kq hn
 have h13:13≤ m→5+(m-13)≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 5):=
  ticket_tail (j:=(2,1,0)) (n:=8) (b:=13) (e:=5) (u:=1) (L:=[(-1,(2,1,0)),(21,(1,0,0)),(-21,(0,1,0)),(-12,(2,0,0)),(6,(1,1,0)),(3,(3,0,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega
theorem all210(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0)}:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(i:ℕ)(hn:(shifted H β (2,1,0)).coeff i≠0):
  tier 1 3 i m (Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff i)):=by
 have he:i≤5:=by
  have h₀:=Polynomial.le_natDegree_of_ne_zero hn
  rw[shifted,Polynomial.natDegree_taylor] at h₀
  exact h₀.trans (show(part H (2,1,0)).natDegree≤5 from part_size hb (2,1,0))
 interval_cases i
 · exact nv8N hb ha hp hn
 · exact nv8O hb ha hp hn
 · exact nv8P hb ha hp hn
 · exact nv8Q hb ha hp hn
 · exact nv8R hb ha hp hn
 · exact nv8S hb ha hp hn
theorem nv8U(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0),(2,1,0)}:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (4,0,0)).coeff 0≠0):
  tier 1 4 0 m (Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 0)):=by
 have h2:2≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 0):=
  ticket_out (j:=(4,0,0)) (n:=4) (b:=2) (e:=1) (u:=1) (L:=[(1,(0,0,0))]) hb ha hp Kq hn
 have h4:4≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 0):=
  ticket_out (j:=(4,0,0)) (n:=4) (b:=4) (e:=2) (u:=2) (L:=[(-2,(1,0,0)),(2,(0,0,0)),(1,(2,0,0))]) hb ha hp Kq hn
 have h6:6≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 0):=
  ticket_out (j:=(4,0,0)) (n:=4) (b:=6) (e:=3) (u:=1) (L:=[(-1,(2,0,0)),(1,(0,0,0)),(-3,(0,1,0)),(2,(0,0,1)),(1,(1,1,0))]) hb ha hp Kq hn
 have h8:8≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 0):=
  ticket_out (j:=(4,0,0)) (n:=4) (b:=8) (e:=4) (u:=1) (L:=[(-1,(3,0,0)),(1,(0,0,0)),(-3,(1,0,0)),(3,(0,1,0)),(3,(2,0,0)),(-1,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h9:9≤ m→5+(m-9)≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 0):=
  ticket_tail (j:=(4,0,0)) (n:=4) (b:=9) (e:=5) (u:=1) (L:=[(1,(4,0,0)),(1,(0,0,0)),(-1,(1,0,0)),(1,(2,0,0)),(-1,(3,0,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega
theorem nv8V(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0),(2,1,0)}:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (4,0,0)).coeff 1≠0):
  tier 1 4 1 m (Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 1)):=by
 have h3:3≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 1):=
  ticket_out (j:=(4,0,0)) (n:=5) (b:=3) (e:=1) (u:=1) (L:=[(1,(0,0,0))]) hb ha hp Kq hn
 have h5:5≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 1):=
  ticket_out (j:=(4,0,0)) (n:=5) (b:=5) (e:=2) (u:=2) (L:=[(-3,(1,0,0)),(5,(0,0,0)),(1,(2,0,0))]) hb ha hp Kq hn
 have h7:7≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 1):=
  ticket_out (j:=(4,0,0)) (n:=5) (b:=7) (e:=3) (u:=1) (L:=[(-1,(2,0,0)),(3,(0,0,0)),(-4,(0,1,0)),(2,(0,0,1)),(1,(1,1,0))]) hb ha hp Kq hn
 have h9:9≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 1):=
  ticket_out (j:=(4,0,0)) (n:=5) (b:=9) (e:=4) (u:=1) (L:=[(-1,(3,0,0)),(4,(0,0,0)),(-6,(1,0,0)),(4,(0,1,0)),(4,(2,0,0)),(-1,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h10:10≤ m→5+(m-10)≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 1):=
  ticket_tail (j:=(4,0,0)) (n:=5) (b:=10) (e:=5) (u:=1) (L:=[(1,(4,0,0)),(5,(0,0,0)),(-4,(1,0,0)),(3,(2,0,0)),(-2,(3,0,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega
theorem nv8W(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0),(2,1,0)}:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (4,0,0)).coeff 2≠0):
  tier 1 4 2 m (Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 2)):=by
 have h4:4≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 2):=
  ticket_out (j:=(4,0,0)) (n:=6) (b:=4) (e:=1) (u:=1) (L:=[(1,(0,0,0))]) hb ha hp Kq hn
 have h6:6≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 2):=
  ticket_out (j:=(4,0,0)) (n:=6) (b:=6) (e:=2) (u:=2) (L:=[(-4,(1,0,0)),(9,(0,0,0)),(1,(2,0,0))]) hb ha hp Kq hn
 have h8:8≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 2):=
  ticket_out (j:=(4,0,0)) (n:=6) (b:=8) (e:=3) (u:=1) (L:=[(-1,(2,0,0)),(6,(0,0,0)),(-5,(0,1,0)),(2,(0,0,1)),(1,(1,1,0))]) hb ha hp Kq hn
 have h10:10≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 2):=
  ticket_out (j:=(4,0,0)) (n:=6) (b:=10) (e:=4) (u:=1) (L:=[(-1,(3,0,0)),(10,(0,0,0)),(-10,(1,0,0)),(5,(0,1,0)),(5,(2,0,0)),(-1,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h11:11≤ m→5+(m-11)≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 2):=
  ticket_tail (j:=(4,0,0)) (n:=6) (b:=11) (e:=5) (u:=1) (L:=[(1,(4,0,0)),(15,(0,0,0)),(-10,(1,0,0)),(6,(2,0,0)),(-3,(3,0,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega
theorem nv8X(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0),(2,1,0)}:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (4,0,0)).coeff 3≠0):
  tier 1 4 3 m (Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 3)):=by
 have h5:5≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 3):=
  ticket_out (j:=(4,0,0)) (n:=7) (b:=5) (e:=1) (u:=1) (L:=[(1,(0,0,0))]) hb ha hp Kq hn
 have h7:7≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 3):=
  ticket_out (j:=(4,0,0)) (n:=7) (b:=7) (e:=2) (u:=2) (L:=[(-5,(1,0,0)),(14,(0,0,0)),(1,(2,0,0))]) hb ha hp Kq hn
 have h9:9≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 3):=
  ticket_out (j:=(4,0,0)) (n:=7) (b:=9) (e:=3) (u:=1) (L:=[(-1,(2,0,0)),(10,(0,0,0)),(-6,(0,1,0)),(2,(0,0,1)),(1,(1,1,0))]) hb ha hp Kq hn
 have h11:11≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 3):=
  ticket_out (j:=(4,0,0)) (n:=7) (b:=11) (e:=4) (u:=1) (L:=[(-1,(3,0,0)),(20,(0,0,0)),(-15,(1,0,0)),(6,(0,1,0)),(6,(2,0,0)),(-1,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h12:12≤ m→5+(m-12)≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 3):=
  ticket_tail (j:=(4,0,0)) (n:=7) (b:=12) (e:=5) (u:=1) (L:=[(1,(4,0,0)),(35,(0,0,0)),(-20,(1,0,0)),(10,(2,0,0)),(-4,(3,0,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega
theorem nv8Y(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0),(2,1,0)}:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (4,0,0)).coeff 4≠0):
  tier 1 4 4 m (Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 4)):=by
 have h6:6≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 4):=
  ticket_out (j:=(4,0,0)) (n:=8) (b:=6) (e:=1) (u:=1) (L:=[(1,(0,0,0))]) hb ha hp Kq hn
 have h8:8≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 4):=
  ticket_out (j:=(4,0,0)) (n:=8) (b:=8) (e:=2) (u:=2) (L:=[(-6,(1,0,0)),(20,(0,0,0)),(1,(2,0,0))]) hb ha hp Kq hn
 have h10:10≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 4):=
  ticket_out (j:=(4,0,0)) (n:=8) (b:=10) (e:=3) (u:=1) (L:=[(-1,(2,0,0)),(15,(0,0,0)),(-7,(0,1,0)),(2,(0,0,1)),(1,(1,1,0))]) hb ha hp Kq hn
 have h12:12≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 4):=
  ticket_out (j:=(4,0,0)) (n:=8) (b:=12) (e:=4) (u:=1) (L:=[(-1,(3,0,0)),(35,(0,0,0)),(-21,(1,0,0)),(7,(0,1,0)),(7,(2,0,0)),(-1,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h13:13≤ m→5+(m-13)≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 4):=
  ticket_tail (j:=(4,0,0)) (n:=8) (b:=13) (e:=5) (u:=1) (L:=[(1,(4,0,0)),(70,(0,0,0)),(-35,(1,0,0)),(15,(2,0,0)),(-5,(3,0,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega
theorem all400(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0),(2,1,0)}:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(i:ℕ)(hn:(shifted H β (4,0,0)).coeff i≠0):
  tier 1 4 i m (Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff i)):=by
 have he:i≤4:=by
  have h₀:=Polynomial.le_natDegree_of_ne_zero hn
  rw[shifted,Polynomial.natDegree_taylor] at h₀
  exact h₀.trans (show(part H (4,0,0)).natDegree≤4 from part_size hb (4,0,0))
 interval_cases i
 · exact nv8U hb ha hp hn
 · exact nv8V hb ha hp hn
 · exact nv8W hb ha hp hn
 · exact nv8X hb ha hp hn
 · exact nv8Y hb ha hp hn
open ProximityPrize.Benchmark Koala73.Protocol
variable{fam:Aster71.Family}{ρ:K →+* k}
theorem notes_of(ρ:K →+* k)(hd:Scalar7109.Contact.Fits fam 131071)
  (F:Biv k)(hf:F≠0)(hb:0<F.natDegree)(hu:F.natDegree≤8):
  Notes (Scalar7109.Contact.grid ρ) (Scalar7109.Contact.word ρ fam) F:=by
 obtain⟨x,hx,y,hy,hxy⟩:=one_lt_card.mp fam.many
 have hex:∃z∈fam.labels,tr F ((fam.g z).map ρ)≠0:=by
  by_contra! hh
  have h:=(hh x hx).trans (hh y hy).symm
  unfold tr at h
  have ht:F.natDegree<2130706433:=by omega
  have h₀:=(small_unit k F.natDegree hb ht).ne_zero
  have h₁:=mul_ne_zero h₀ (Polynomial.leadingCoeff_ne_zero.mpr hf)
  exact hxy (fam.inj hx hy (Polynomial.map_injective _ ρ.injective
   (mul_left_cancel₀ h₁ (add_left_cancel h))))
 obtain⟨z,hz,hn⟩:=hex
 refine⟨(fam.g z).map ρ,(Polynomial.natDegree_map_le ..).trans (hd z hz),hn,?_⟩
 obtain⟨s,hs,hh⟩:=Scalar7109.Contact.chosen ρ fam hz
 rw[←hs]
 calc
  _= ∑i∈s,(1:ℕ):=by simp
  _≤ ∑i∈s,if ((fam.g z).map ρ).eval (Scalar7109.Contact.grid ρ i) =
    Scalar7109.Contact.word ρ fam i then 1 else 0:=by
     exact sum_le_sum fun i hi=>by rw[if_pos (hh i hi)]
  _≤_:=sum_le_sum_of_subset (subset_univ _)
theorem land{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
  (hp:P≠0)(hc:Fintype.card ι=262144)
  (ht:∀t i,(Polynomial.taylor (Polynomial.C (msg t)) P).coeff i≠0 →
    tier a b i (μ t)
     (Polynomial.rootMultiplicity (pin t) ((Polynomial.taylor (Polynomial.C (msg t)) P).coeff i))):
  160*(∑i,μ i)≤(∑i,effort (pin i) (msg i) P)+262144*(81*a+79*b):=by
 have hl (t:ι):160*μ t≤effort (pin t) (msg t) P+(81*a+79*b):=by
  obtain⟨i,hi,he⟩:=attained hp (pin t) (msg t) 2
  obtain⟨j,hj,hf⟩:=attained hp (pin t) (msg t) 1
  have h₁:=(ht t i hi).1
  have h₂:=(ht t j hj).2
  unfold effort
  omega
 have h:=sum_le_sum (s:=univ) fun i _=>hl i
 simp only[sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at h
 omega
theorem any_part(hu:Raw.index H=4)(hb:Box H):
  part H (1,0,1)≠0∨part H (0,2,0)≠0∨part H (2,1,0)≠0∨part H (4,0,0)≠0:=by
 have hn:H≠0:=by intro he;rw[he,Raw.index,weightedTotalDegree] at hu;simp at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) ord
 have hw:ord x=4:=he.symm.trans hu
 have hv:part H (col x)≠0:=by
  intro hz
  have hh:=part_coeff (x 0) H (col x)
  rw[hz,Polynomial.coeff_zero,reconstruct] at hh
  exact mem_support_iff.mp hx hh.symm
 have hc:col x=(1,0,1)∨col x=(0,2,0)∨col x=(2,1,0)∨col x=(4,0,0):=by
  have h₀:=hb.tag x hx
  rw[ord_eq] at hw
  simp only[cols,col,mem_insert,mem_singleton,Prod.mk.injEq] at h₀ ⊢
  omega
 rcases hc with h|h|h|h
 · exact Or.inl (h ▸ hv)
 · exact Or.inr (Or.inl (h ▸ hv))
 · exact Or.inr (Or.inr (Or.inl (h ▸ hv)))
 · exact Or.inr (Or.inr (Or.inr (h ▸ hv)))
variable(E:Type)[Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP E 2130706433]
include E in
theorem from_part{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
  (hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:P≠0)(hu:P.natDegree≤d)(hd:d≤8)(hw:top P (w+m))
  (hs:262144*(81*a+79*b)+2800529*d+241*w≤Four.need B)
  (hn:∀F:Biv k,F≠0→0<F.natDegree→F.natDegree≤8→Notes pin msg F)
  (ht:∀t i,(Polynomial.taylor (Polynomial.C (msg t)) P).coeff i≠0 →
    tier a b i (μ t)
     (Polynomial.rootMultiplicity (pin t) ((Polynomial.taylor (Polynomial.C (msg t)) P).coeff i))):
  160*(∑i,μ i)≤Four.need B+241*m:=by
 have hl:=land hp hc ht
 have hx:=effort_bound E hi hc hp (hu.trans hd) hn
 have hw':=Discs.weight_le.mpr hw
 omega
include E in
theorem allowance(ρ:K →+* k)(hd:Scalar7109.Contact.Fits fam 131071)
  (hb:Box H)(hu:Raw.index H=4)(hB:H.totalDegree=B)(hr:B≤10)
  (ht:Raw.altitude 131071 H=131071*B+m)
  (μ:I→ℕ)(hp:∀i,Aster71.Contact.Precision (Scalar7109.Contact.grid ρ i)
    (Scalar7109.Contact.word ρ fam i) H (μ i)):
  160*(∑i,μ i)≤Four.need B+241*m:=by
 have hi:=Scalar7109.Contact.grid_inj ρ
 have hc:=IRSProfile.card_index
 have he:∀x∈(∅ : Finset Col),part H x=0:=by simp
 by_cases h0:part H (1,0,1)≠0
 · exact from_part E (a:=0) (b:=2) (B:=B) (m:=m) (d:=B-2) (w:=131071*(B-2)) (μ:=μ)
    hi hc h0 (part_limit hB (1,0,1)) (by omega) (part_top ht (1,0,1))
    (by unfold Four.need;omega) (notes_of ρ hd) (fun i=>all101 hb he (hp i).divides)
 by_cases h1:part H (0,2,0)≠0
 · exact from_part E (a:=0) (b:=2) (B:=B) (m:=m) (d:=B-2) (w:=131071*(B-2)) (μ:=μ)
    hi hc h1 (part_limit hB (0,2,0)) (by omega) (part_top ht (0,2,0))
    (by unfold Four.need;omega) (notes_of ρ hd) (fun i=>all020 hb he (hp i).divides)
 by_cases h2:part H (2,1,0)≠0
 · have ha2:∀x∈({(1,0,1),(0,2,0)}:Finset Col),part H x=0:=by
    simp only[mem_insert,mem_singleton]
    rintro x (rfl|rfl)
    · exact not_not.mp h0
    · exact not_not.mp h1
   exact from_part E (a:=1) (b:=3) (B:=B) (m:=m) (d:=min (B-3) 5) (w:=131071*(B-3)) (μ:=μ)
    hi hc h2 (le_min (part_limit hB (2,1,0)) (part_size hb (2,1,0))) (by omega) (part_top ht (2,1,0))
    (by unfold Four.need;omega) (notes_of ρ hd) (fun i=>all210 hb ha2 (hp i).divides)
 have h3:part H (4,0,0)≠0:=(((any_part hu hb).resolve_left h0).resolve_left h1).resolve_left h2
 have ha3:∀x∈({(1,0,1),(0,2,0),(2,1,0)}:Finset Col),part H x=0:=by
  simp only[mem_insert,mem_singleton]
  rintro x (rfl|rfl|rfl)
  · exact not_not.mp h0
  · exact not_not.mp h1
  · exact not_not.mp h2
 exact from_part E (a:=1) (b:=4) (B:=B) (m:=m) (d:=min (B-4) 4) (w:=131071*(B-4)) (μ:=μ)
  hi hc h3 (le_min (part_limit hB (4,0,0)) (part_size hb (4,0,0))) (by omega) (part_top ht (4,0,0))
  (by unfold Four.need;omega) (notes_of ρ hd) (fun i=>all400 hb ha3 (hp i).divides)
end Scalar7109.Prism
end
end
section
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000
open Aster71
noncomputable section
namespace Scalar7109.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
section
def OnLine(p q a b c:ℕ):=(p+q)*b=p*a+q*c
def BelowLine(p q a b c:ℕ):=(p+q)*b≤p*a+q*c
theorem weights(hl:a≤b)(hh:b≤c):∃p q,0<p+q∧OnLine p q a b c:=by
 obtain⟨s,rfl⟩:=Nat.exists_eq_add_of_le hl
 obtain⟨t,rfl⟩:=Nat.exists_eq_add_of_le hh
 by_cases hz:0<t+s
 · exact⟨t,s,hz,by unfold OnLine;ring⟩
 exact⟨1,0,by decide,by unfold OnLine;simp;omega⟩
theorem OnLine.below(h:OnLine p q a b c):BelowLine p q a b c:=h.le
theorem OnLine.fixed(p q u:ℕ):OnLine p q u u u:=Nat.add_mul _ _ _
theorem OnLine.add(h:OnLine p q a b c)(k:OnLine p q i j l):
  OnLine p q (a+i) (b+j) (c+l):=by
 unfold OnLine at *
 rw[Nat.mul_add,h,k]
 ring
theorem OnLine.scale(h:OnLine p q a b c)(v:ℕ):
  OnLine p q (v*a) (v*b) (v*c):=by
 unfold OnLine at *
 rw[mul_left_comm,h]
 ring
theorem OnLine.sub(h:OnLine p q a b c)(k:OnLine p q i j l)
  (ha:i≤a)(hb:j≤b)(hc:l≤c):
  OnLine p q (a-i) (b-j) (c-l):=by
 unfold OnLine at *
 have hp:=Nat.mul_le_mul_left p ha
 have hq:=Nat.mul_le_mul_left q hc
 rw[Nat.mul_sub,h,k,Nat.mul_sub,Nat.mul_sub]
 omega
theorem OnLine.cut(h:OnLine p q a b c)(k:OnLine p q i j l):
  BelowLine p q (a-i) (b-j) (c-l):=by
 unfold BelowLine
 rw[Nat.mul_sub,h,k,Nat.mul_sub,Nat.mul_sub]
 omega
theorem BelowLine.add(h:BelowLine p q a b c)(k:BelowLine p q i j l):
  BelowLine p q (a+i) (b+j) (c+l):=by
 unfold BelowLine at *
 rw[Nat.mul_add,Nat.mul_add p,Nat.mul_add q]
 omega
theorem BelowLine.strict(h:BelowLine p q a b c)(k:OnLine p q i j l)
  (hp:0<p+q)(ha:a< i)(hc:c<l):b<j:=by
 have h₁:=Nat.mul_le_mul_left p ha
 have h₂:=Nat.mul_le_mul_left q hc
 rw[Nat.mul_succ] at h₁ h₂
 refine Nat.lt_of_mul_lt_mul_left (show(p+q)*b<(p+q)*j from ?_)
 unfold OnLine at k
 unfold BelowLine at h
 omega
end
section
variable{L D P Q:ℕ}
theorem OnLine.right(h:OnLine p q a b c)(d:ℕ):
  OnLine p q (a*d) (b*d) (c*d):=by simpa only[mul_comm d] using h.scale d
theorem OnLine.columns(h:OnLine p q i j l)(a w d:ℕ):
  BelowLine p q (Contact.columns a w w d i) (Contact.columns a w w d j)
   (Contact.columns a w w d l):=by
 simp only[Contact.columns,BelowLine,mul_sum,←sum_add_distrib]
 exact sum_le_sum fun x _=>h.cut (OnLine.fixed p q (d*x.degree))
def allowed(d L m e:ℕ):=
 d≤178286∧e*(L+178286-d)+L≤m*178286
theorem allowed.mono(h:allowed d L m e)(hi:i≤L):allowed d i m e:=by
 exact⟨h.1,(Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
  (Nat.add_le_add_right hi _) _)) hi).trans h.2⟩
theorem allowed.fee(h:allowed d L m e):e*(L+178286-d)≤m*178286:=
 (Nat.le_add_right _ _).trans h.2
theorem allowed.limit(h:allowed d L m e):L≤Contact.limitAt d L m e:=by
 have:=h.2
 unfold Contact.limitAt
 omega
theorem OnLine.limits(h:OnLine p q i j l)(g:OnLine p q a b c)
  (hi:allowed a i m e)(hj:allowed b j m e)(hl:allowed c l m e):
  OnLine p q (Contact.limitAt a i m e) (Contact.limitAt b j m e) (Contact.limitAt c l m e):=by
 have he:=(h.add (OnLine.fixed p q 178286)).sub g (hi.1.trans (Nat.le_add_left _ _))
  (hj.1.trans (Nat.le_add_left _ _)) (hl.1.trans (Nat.le_add_left _ _))
 exact(OnLine.fixed p q _).sub (he.scale e) hi.fee hj.fee hl.fee
def relaxed(d L b u a w m e δ:ℕ):=
 let n:=Contact.limitAt d L m e
 262144*δ+Contact.columns (a-b) (w-u) (w-u) d (n-L)+d*degBox a w<n*sizeBox a w
theorem relaxed.sound{δ:ℕ}(h:relaxed d L b u a w m e δ):
  Contact.Gain d L b u a w m e δ:=
 Nat.lt_of_add_lt_add_right (lt_of_lt_of_le h (linear_lower a w d _))
theorem interpolate{δ:ℕ}(h₁:relaxed d i b u a w m e δ)
  (h₂:relaxed d l b u a w m e δ)(h₃:allowed d l m e)(hi:i≤j)(hl:j≤l):
  Contact.Gain d j b u a w m e δ:=by
 obtain⟨p,q,hp,hg⟩:=weights hi hl
 have ha:=h₃.mono (hi.trans hl)
 have hb:=h₃.mono hl
 have hx:=hg.limits (OnLine.fixed p q d) ha hb h₃
 have he:=hx.sub hg ha.limit hb.limit h₃.limit
 have hr:=(((OnLine.fixed p q (262144*δ)).below.add
  (he.columns (a-b) (w-u) d)).add (OnLine.fixed p q (d*degBox a w)).below)
 exact relaxed.sound (hr.strict (hx.right _) hp h₁ h₂)
end
section
variable{δ L:ℕ}
def endTest(d L b u a w m e δ:ℕ):=
 let n:=Contact.limitAt d L m e
 decide (0<d∧w≤a∧w-u≤a-b∧d*(w-u)≤n-L ∧
  262144*δ+columnsFast (a-b) (w-u) d (n-L)+d*degFast a w<n*massFast a w)
theorem end_sound(h:endTest d L b u a w m e δ=true):relaxed d L b u a w m e δ:=by
 simp only[endTest,decide_eq_true_eq] at h
 obtain⟨hd,ha,ht,hw,he⟩:=h
 unfold relaxed
 dsimp only
 rw[columns_fast hd ht hw,deg_fast ha,mass_fast ha]
 exact he
structure Step where
 total:ℕ
 width:ℕ
 depth:ℕ
 step:ℕ
 high:ℕ
 toll:ℕ
def Step.passes(d b u n i:ℕ)(x:Step):=
 let a:=x.total
 let w:=x.width
 let m:=x.depth
 let e:=x.step
 let j:=x.high
 let δ:=x.toll
 decide (d≤178286∧e*(j+178286-d)+j≤ m*178286∧Tests.Below b u (a+b) (w+u) n) &&
  endTest d i b u a w m e δ && endTest d j b u a w m e δ && meterTest b u a w m e δ
def usable(d b u n L:ℕ):=
 ∃a w m e δ,Contact.Meter b u a w m e δ∧Contact.Gain d L b u a w m e δ ∧
  Tests.Below b u (a+b) (w+u) n
theorem Step.sound{x:Step}(h:x.passes d b u n i=true)(hi:i≤L)(hl:L≤x.high):
  usable d b u n L:=by
 simp only[passes,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨⟨hd,he,hb⟩,h₁⟩,h₂⟩,hm⟩:=h
 exact⟨_,_,_,_,_,meter_sound hm,interpolate (end_sound h₁) (end_sound h₂) ⟨hd,he⟩ hi hl,hb⟩
def schedule(d b u n:ℕ):ℕ→ List Step→Bool
 | i,[]=>decide ((b+u)*178286< i)
 | i,x::xs=>x.passes d b u n i && schedule d b u n (x.high+1) xs
theorem schedule_sound{xs:List Step}(h:schedule d b u n i xs=true)
  (hi:i≤L)(hl:L≤(b+u)*178286):usable d b u n L:=by
 induction xs generalizing i with
 | nil=>
  rw[schedule,decide_eq_true_eq] at h
  omega
 | cons x xs ih=>
  rw[schedule,Bool.and_eq_true] at h
  by_cases hx:L≤x.high
  · exact x.sound h.1 hi hx
  exact ih h.2 (by omega)
def gridTest(d b u n:ℕ)(xs:List Step):=
 decide (Tests.Below b u (97+b) (40+u) n) && schedule d b u n (d*b) xs
theorem grid_sound{xs:List Step}(h:gridTest d b u n xs=true):
  Contact.GridCertificate d b u n:=by
 rw[gridTest,Bool.and_eq_true] at h
 exact⟨of_decide_eq_true h.1,fun _ hi hl=>schedule_sound h.2 hi hl⟩
end
end Scalar7109.Biv
end
namespace Scalar7109.Biv
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nCH8{j:ℕ}(hi:1505001≤j)(hl:j≤2674290):
  usable 131071 11 4 7000000000000000 j:=
 schedule_sound (xs:=[
  ⟨9168,4271,8826,238,1518050,156109285000976⟩,
  ⟨9951,4713,9631,261,1537625,225906263909295⟩,
  ⟨8686,4174,8463,230,1566987,136674730451292⟩,
  ⟨8349,4090,8079,210,1611030,123120255199391⟩,
  ⟨8474,4390,8359,220,1677094,151239562169112⟩,
  ⟨8689,4761,8773,233,1776190,195377622341746⟩,
  ⟨7168,4316,7352,188,1924834,116486625711114⟩,
  ⟨6382,4112,6715,164,2147800,91266446098912⟩,
  ⟨7461,5235,8215,192,2482249,228102986533133⟩,
  ⟨6987,5072,7647,164,2674290,198795014566885⟩]) Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem terminal5:Contact.GridCertificate 131071 5 5 7000000000000000:=
 grid_sound (xs:=[
  ⟨8345,3034,7061,187,835354,57774820527196⟩,
  ⟨6640,2424,5644,145,899425,23781549124136⟩,
  ⟨7958,2976,6833,174,971504,52560474058328⟩,
  ⟨11434,4244,9882,249,1017116,224740072756029⟩,
  ⟨9528,3621,8268,206,1055600,114769853381559⟩,
  ⟨11698,4354,10148,245,1088070,253363235411529⟩,
  ⟨10684,4255,9414,237,1136775,203937648748575⟩,
  ⟨10633,4270,9440,238,1177869,206344646300077⟩,
  ⟨4845,1894,4310,106,1224099,8567624261781⟩,
  ⟨11595,4406,10258,238,1263105,269335636154552⟩,
  ⟨10278,4430,9310,233,1306986,215961382927808⟩,
  ⟨10795,4467,9793,238,1356351,246579734845481⟩,
  ⟨9862,4226,9052,224,1398002,186781908779689⟩,
  ⟨10772,4508,9817,229,1444859,257171663511082⟩,
  ⟨10132,4337,9354,220,1515144,215149892649990⟩,
  ⟨8721,3862,8167,195,1574446,129001929693746⟩,
  ⟨6266,2894,5886,137,1641160,38143822955504⟩,
  ⟨8992,4206,8565,200,1716213,170168117998937⟩,
  ⟨4217,2325,3828,73,1782860,11645542272605⟩]) Kq
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem terminal6:Contact.GridCertificate 131071 6 5 7000000000000000:=
 grid_sound (xs:=[
  ⟨6537,2404,5589,144,921425,22911060807909⟩,
  ⟨7635,2895,6604,169,1006854,46342288984120⟩,
  ⟨9783,3668,8522,215,1060914,124761663754791⟩,
  ⟨9107,3570,7987,199,1121731,103879755599062⟩,
  ⟨9252,3612,8173,202,1173044,111791393809518⟩,
  ⟨4526,1772,4023,99,1216338,6532151999934⟩,
  ⟨6586,2506,5824,135,1265043,28097166473036⟩,
  ⟨9815,3759,8757,203,1319835,142915098197855⟩,
  ⟨9173,3720,8323,199,1381476,124530017044152⟩,
  ⟨8897,3651,8069,186,1433484,114637386214563⟩,
  ⟨9185,3911,8444,198,1491993,142831001630817⟩,
  ⟨9470,3843,8726,198,1557815,149581864516473⟩,
  ⟨7125,3214,6659,153,1631864,60628763549490⟩,
  ⟨5584,2499,5274,120,1715168,23082741408605⟩,
  ⟨5560,2784,5336,122,1808885,29357716653030⟩,
  ⟨5977,3557,5976,146,1914316,57831427009431⟩,
  ⟨6127,3964,5232,64,1961146,77215969762385⟩]) Kq
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nCI0:Contact.GridCertificate 131071 12 4 7000000000000000:=
 grid_sound (xs:=[
  ⟨8671,4278,8523,220,1707851,150441749942961⟩,
  ⟨6721,3661,6868,180,1859726,71312239338126⟩,
  ⟨6982,4301,7363,186,2087538,116922013933408⟩,
  ⟨4822,3226,5161,119,2429256,34656013810290⟩,
  ⟨3548,2614,3982,84,2852576,14436265985427⟩]) Kq
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem terminal7:Contact.GridCertificate 131071 7 5 7000000000000000:=
 grid_sound (xs:=[
  ⟨7116,2703,6240,157,1097496,36340645753887⟩,
  ⟨6005,2282,5289,128,1182925,18880732908246⟩,
  ⟨6641,2591,5920,145,1236985,30312242292139⟩,
  ⟨5974,2333,5324,125,1297802,20224993152792⟩,
  ⟨7675,2991,6906,161,1366220,56118160160867⟩,
  ⟨7464,3052,6760,156,1423947,56207039488492⟩,
  ⟨7664,3213,7023,163,1488889,67028555221179⟩,
  ⟨7319,3140,6800,159,1561948,59778045839088⟩,
  ⟨7553,3340,7050,160,1644139,73842272700976⟩,
  ⟨7111,3280,6768,156,1736603,65089142233217⟩,
  ⟨7210,3436,6906,154,1840625,75826543647295⟩,
  ⟨6814,3312,6660,149,1957649,65309094196882⟩,
  ⟨5925,3582,6023,139,2133185,61676499993596⟩,
  ⟨4379,3040,3631,33,2139432,24689026772527⟩]) Kq
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem terminal2:Contact.GridCertificate 131071 2 5 7000000000000000:=
 grid_sound (xs:=[
  ⟨8239,2849,6647,191,502141,44395411875159⟩,
  ⟨7781,2723,6323,173,587570,36990075396129⟩,
  ⟨8863,3240,7320,206,659650,69225961364553⟩,
  ⟨9691,3421,7993,209,705262,94519406954211⟩,
  ⟨11881,4308,9904,263,756575,228365771916346⟩,
  ⟨11798,4357,9923,266,799869,233398676055959⟩,
  ⟨10328,3830,8741,234,836397,140045999067029⟩,
  ⟨12847,4716,10910,288,867217,332972317406680⟩,
  ⟨12126,4452,10289,261,901889,267248253999298⟩,
  ⟨12229,4478,10432,263,940895,278798538449560⟩,
  ⟨10381,3869,8919,227,973805,151418109930296⟩,
  ⟨9397,3564,8136,209,1010828,106423449902413⟩,
  ⟨10497,4044,9153,237,1042065,172706394679190⟩,
  ⟨12330,4812,10744,269,1077206,340712380973512⟩,
  ⟨12275,4935,10789,275,1106855,358069362283502⟩,
  ⟨11042,4464,9761,249,1140209,239691157742880⟩,
  ⟨9914,4052,8817,226,1168351,160722600244132⟩,
  ⟨5035,1959,4468,110,1210564,9845172736539⟩,
  ⟨7521,3199,6007,65,1248002,58866282968494⟩]) Kq
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem terminal3:Contact.GridCertificate 131071 3 5 7000000000000000:=
 grid_sound (xs:=[
  ⟨7334,2578,6032,168,633212,30126269906208⟩,
  ⟨8063,2860,6701,182,718641,46000004299214⟩,
  ⟨12305,4330,10251,265,772701,250438442682306⟩,
  ⟨11716,4289,9873,262,818313,225017964947599⟩,
  ⟨12356,4512,10472,276,856797,281118074217902⟩,
  ⟨11524,4273,9785,250,900091,221860315291463⟩,
  ⟨11628,4358,9942,255,936619,237778568766711⟩,
  ⟨12064,4502,10372,264,977713,277233588314021⟩,
  ⟨10349,4041,8999,236,1012385,165623513970768⟩,
  ⟨10658,4040,9266,236,1041639,178026282707045⟩,
  ⟨10243,4015,8926,224,1074549,163524183041093⟩,
  ⟨8454,3419,7437,190,1111572,81563847912779⟩,
  ⟨10942,4457,9686,248,1142809,234831978159631⟩,
  ⟨10682,4338,9502,242,1177950,214655740766667⟩,
  ⟨7979,3130,7095,175,1217483,63300669327207⟩,
  ⟨6192,2591,5545,137,1261957,26380296936686⟩,
  ⟨10937,4794,9927,252,1299481,285342209840636⟩,
  ⟨11298,4731,10251,252,1341695,301264435408853⟩,
  ⟨9788,4287,9007,227,1389185,188442076021039⟩,
  ⟨8742,4035,7160,88,1426288,134389934280311⟩]) Kq
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem terminal4:Contact.GridCertificate 131071 4 5 7000000000000000:=
 grid_sound (xs:=[
  ⟨8083,2902,6719,184,704283,47392167520678⟩,
  ⟨7823,2801,6543,171,789712,42465353487983⟩,
  ⟨8841,3260,7504,199,861792,75118255957982⟩,
  ⟨9377,3393,7947,199,907404,93188050449298⟩,
  ⟨7840,2923,6717,171,958717,49006519086314⟩,
  ⟨6350,2375,5471,139,991187,21485432363846⟩,
  ⟨9501,3564,8235,209,1027715,109675365990588⟩,
  ⟨10250,3976,8900,222,1058535,159927868051257⟩,
  ⟨12174,4420,10535,250,1093207,283750305121243⟩,
  ⟨7822,3125,6890,174,1132213,58829586008229⟩,
  ⟨9916,3978,8799,222,1176094,155535736972709⟩,
  ⟨6747,2639,5997,148,1213117,32149293272056⟩,
  ⟨6082,2537,5438,134,1254767,24360838556706⟩,
  ⟨10441,4500,9451,237,1301623,229383194503161⟩,
  ⟨11232,4510,10126,242,1341157,270991626937539⟩,
  ⟨10102,4432,9291,234,1385632,214423743135581⟩,
  ⟨11065,4702,10093,238,1435666,294139832581143⟩,
  ⟨10438,4344,9569,222,1491954,227402916251446⟩,
  ⟨6423,2751,5964,140,1555278,35204811633461⟩,
  ⟨3487,1725,2838,30,1604574,4132218580779⟩]) Kq
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nCH9{j:ℕ}(hi:1459782≤j)(hl:j≤2496004):
  usable 131071 11 3 7000000000000000 j:=
 schedule_sound (xs:=[
  ⟨29195,16582,29498,935,1484781,21798330711774097⟩,
  ⟨38007,22188,38779,1231,1522281,67567400965026794⟩,
  ⟨37622,22507,38912,1234,1578531,70159630516452321⟩,
  ⟨36164,22342,37264,1113,1662906,66495040905968281⟩,
  ⟨32207,20817,34167,1018,1789468,48695468725686317⟩,
  ⟨33306,22373,35935,1007,1979311,65190564672511074⟩,
  ⟨10973,7877,12272,324,2264075,986326246009290⟩,
  ⟨30417,22697,33965,813,2496004,68120687984419899⟩]) Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nCI1:Contact.GridCertificate 131071 12 3 7000000000000000:=
 grid_sound (xs:=[
  ⟨8741,5429,9255,271,1812851,245076719683817⟩,
  ⟨7041,4849,7857,215,2172851,148903905644543⟩,
  ⟨4910,3682,5687,139,2674290,49081872655031⟩]) Kq
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nCI3:Contact.GridCertificate 131071 13 3 7000000000000000:=
 grid_sound (xs:=[
  ⟨6974,4428,7552,217,1943922,110316234906388⟩,
  ⟨22999,16001,25576,657,2303922,18113650489873474⟩,
  ⟨14949,11557,17548,404,2843922,4850750090515053⟩,
  ⟨6377,4771,5264,35,2852576,146545547788545⟩]) Kq
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nCI4:Contact.GridCertificate 131071 14 3 7000000000000000:=
 grid_sound (xs:=[
  ⟨6025,3873,6514,175,2074993,66208668607628⟩,
  ⟨7297,5107,8083,195,2434993,194205376269817⟩,
  ⟨17836,13684,20781,452,2974993,10019067094643975⟩,
  ⟨10167,7606,8638,67,3030862,997545343974554⟩]) Kq
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nCI5:Contact.GridCertificate 131071 15 3 7000000000000000:=
 grid_sound (xs:=[
  ⟨11728,7670,12668,320,2206064,1033944284918062⟩,
  ⟨16960,11985,19112,453,2566064,6070205111985641⟩,
  ⟨8232,6262,9525,196,3106064,462150983425641⟩,
  ⟨16130,12120,17016,282,3209148,6747108124481855⟩]) Kq
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nCI6:Contact.GridCertificate 131071 16 3 7000000000000000:=
 grid_sound (xs:=[
  ⟨11187,7393,12064,287,2337135,915893597804428⟩,
  ⟨17165,12057,19257,431,2697135,6532589296976415⟩,
  ⟨8257,6291,9669,195,3237135,488639144480845⟩,
  ⟨17716,13342,20044,364,3387434,10363993962212318⟩]) Kq
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nCI2:Contact.GridCertificate 131071 13 4 7000000000000000:=
 grid_sound (xs:=[
  ⟨6697,3631,6924,179,1943922,71855022115946⟩,
  ⟨6314,4000,6716,160,2303922,87886786854055⟩,
  ⟨5568,3917,6234,135,2843922,77823883653467⟩,
  ⟨4937,3629,5450,105,3030862,56310748090194⟩]) Kq
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem terminal8:Contact.GridCertificate 131071 8 5 7000000000000000:=
 grid_sound (xs:=[
  ⟨5918,2265,5254,127,1228567,18365018455115⟩,
  ⟨6240,2472,5584,132,1313996,24897330725305⟩,
  ⟨7113,2816,6433,151,1386076,43021425192613⟩,
  ⟨5533,2314,5048,117,1467166,17977791917178⟩,
  ⟨6513,2735,6025,139,1558392,35844465505870⟩,
  ⟨6690,2884,6213,139,1635363,43059229695229⟩,
  ⟨5945,2748,5644,130,1721955,31802711141309⟩,
  ⟨5947,2913,5702,129,1819371,36922129299231⟩,
  ⟨6158,3002,5991,134,1928964,43477158190884⟩,
  ⟨6124,3037,6021,129,2093353,46087359063755⟩,
  ⟨5005,3172,5157,114,2317718,36518282516308⟩]) Kq
end Scalar7109.Biv
noncomputable section
namespace Scalar7109.Biv
open Aster71.Bevel Aster71.Bevel.Flat Finset
open scoped Classical
variable{a b d e i j l m n p q u w y L δ r x:ℕ}
theorem OnLine.volume_hi(h:OnLine p q i j l)(a w r d:ℕ):
  BelowLine p q (volume a w w w r d i) (volume a w w w r d j) (volume a w w w r d l):=by
 simp only[volume,BelowLine,mul_sum,←sum_add_distrib]
 exact sum_le_sum fun t _=>h.cut (OnLine.fixed p q (d*t.degree))
theorem OnLine.volume_eq(h:OnLine p q i j l)(r:ℕ)
  (hi:d*a≤ i)(hj:d*a≤j)(hl:d*a≤l):
  OnLine p q (volume a w w w r d i) (volume a w w w r d j) (volume a w w w r d l):=by
 simp only[volume,OnLine,mul_sum,←sum_add_distrib]
 refine sum_congr rfl fun t ht=> ?_
 have hd:=Nat.mul_le_mul_left d (tile.mp ht).1
 exact h.sub (OnLine.fixed p q _) (hd.trans hi) (hd.trans hj) (hd.trans hl)
def entryFee(d L b u a w y r m e δ:ℕ):=
 volumeTest b u a w y r d (Contact.limitAt d L m e) L δ
def interval(b u d r n i l a w y m e δ:ℕ):=
 decide ((d≤178286∧e*(l+178286-d)+l≤m*178286)∧d*a≤Contact.limitAt d l m e∧Tests.Below b u (a+b) (w+u) n) &&
 meter b u a w y r m e δ &&
 entryFee d i b u a w y r m e δ && entryFee d l b u a w y r m e δ
def canCut(b u d r n j:ℕ):= ∃a w y m e δ,meter b u a w y r m e δ=true ∧
  advantage b u a w y r d (Contact.limitAt d j m e) j δ∧Tests.Below b u (a+b) (w+u) n
theorem interval_sound(h:interval b u d r n i l a w y m e δ=true)
  (hi:i≤j)(hl:j≤l):canCut b u d r n j:=by
 simp only[interval,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨⟨h₃,hd,hb⟩,hm⟩,h₁⟩,h₂⟩:=h
 change allowed d l m e at h₃
 refine⟨_,_,_,_,_,_,hm,?_,hb⟩
 obtain⟨p,q,hp,hg⟩:=weights hi hl
 have ha:=h₃.mono (hi.trans hl)
 have hj:=h₃.mono hl
 have hx:=hg.limits (OnLine.fixed p q d) ha hj h₃
 have he:=hx.sub hg ha.limit hj.limit h₃.limit
 have ht {k:ℕ} (hk:k≤l):d*a≤Contact.limitAt d k m e:=
  hd.trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
   (Nat.add_le_add_right hk _) _)) _)
 have hr:=(OnLine.fixed p q (262144*δ)).below.add
  (he.volume_hi (a-b) (w-u) (a+w-y-r) d)
 exact hr.strict (hx.volume_eq (w:=w) (a+w-y) (ht (hi.trans hl)) (ht hl) hd) hp
  (volume_sound h₁) (volume_sound h₂)
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem third_low(hr:11≤r)(hr':r≤13)(hi:1441781≤j)(hl:j≤1459781):
  canCut 11 3 131071 r 7000000000000000 j:=by
 interval_cases r
 · exact interval_sound (i:=1441781) (l:=1459781) (a:=24029) (w:=14110) (y:=5894)
    (m:=24225) (e:=776) (δ:=10565339581147832) Kq hi hl
 · exact interval_sound (i:=1441781) (l:=1459781) (a:=23050) (w:=13421) (y:=5626)
    (m:=23201) (e:=740) (δ:=8801519465761280) Kq hi hl
 · exact interval_sound (i:=1441781) (l:=1459781) (a:=19424) (w:=11161) (y:=4788)
    (m:=19513) (e:=619) (δ:=4321740281075236) Kq hi hl
variable{zCap P G U f:ℕ}
theorem OnLine.pairHi(h:OnLine p q i j l)(a w zCap P r d:ℕ):
  BelowLine p q (volume a w zCap P r d i) (volume a w zCap P r d j) (volume a w zCap P r d l):=by
 simp only[volume,BelowLine,mul_sum,←sum_add_distrib]
 exact sum_le_sum fun t _=>h.cut (OnLine.fixed p q (d*t.degree))
theorem OnLine.pairEq(h:OnLine p q i j l)(zCap P r:ℕ)
  (hi:d*a≤ i)(hj:d*a≤j)(hl:d*a≤l):
  OnLine p q (volume a w zCap P r d i) (volume a w zCap P r d j) (volume a w zCap P r d l):=by
 simp only[volume,OnLine,mul_sum,←sum_add_distrib]
 refine sum_congr rfl fun t ht=> ?_
 have hd:=Nat.mul_le_mul_left d (tile.mp ht).1
 exact h.sub (OnLine.fixed p q _) (hd.trans hi) (hd.trans hj) (hd.trans hl)
variable{B:ℕ}
variable{rare:Bool}
def pairTest(B:ℕ)(rare:Bool)(G r i l a w zCap P y m e δ f U:ℕ):=
 decide ((131071≤178286∧e*(l+178286-131071)+l≤m*178286) ∧
  131071*a≤Contact.limitAt 131071 l m e∧131071*B≤ i∧Tests.Below B 4 (a+B) (w+4) 7000000000000000) &&
 Four.ticket B rare a w zCap P y G r m e U f l δ &&
 Four.volumeTest B a w zCap P y G r (Contact.limitAt 131071 i m e) i (Four.tariff B rare f i δ) &&
 Four.volumeTest B a w zCap P y G r (Contact.limitAt 131071 l m e) l (Four.tariff B rare f l δ)
def canPair(B:ℕ)(rare:Bool)(G r j:ℕ):= ∃a w zCap P y m e U f δ,
  Four.ticket B rare a w zCap P y G r m e U f j δ=true ∧
  Four.advantage B a w zCap P y G r (Contact.limitAt 131071 j m e) j (Four.tariff B rare f j δ) ∧
  Tests.Below B 4 (a+B) (w+4) 7000000000000000
theorem pair_sound(h:pairTest B rare G r i l a w zCap P y m e δ f U=true)
  (hi:i≤j)(hl:j≤l):canPair B rare G r j:=by
 simp only[pairTest,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨⟨h₃,hd,h₀,hb⟩,hm⟩,h₁⟩,h₂⟩:=h
 change allowed 131071 l m e at h₃
 refine⟨a,w,zCap,P,y,m,e,U,f,δ,?_,?_,hb⟩
 · exact hm
 obtain⟨p,q,hp,hg⟩:=weights hi hl
 have ha:=h₃.mono (hi.trans hl)
 have hj:=h₃.mono hl
 have hx:=hg.limits (OnLine.fixed p q 131071) ha hj h₃
 have he:=hx.sub hg ha.limit hj.limit h₃.limit
 have ht {k:ℕ} (hk:k≤l):131071*a≤Contact.limitAt 131071 k m e:=
  hd.trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
   (Nat.add_le_add_right hk _) _)) _)
 have hs:=hg.sub (OnLine.fixed p q (131071*B)) h₀ (h₀.trans hi) (h₀.trans (hi.trans hl))
 have hr:=((OnLine.fixed p q δ).add (hs.scale (Four.rate B rare*f))).below.add
  (he.pairHi (a-B) (w-4) (zCap-1) (P-r) (a+w-y-G) 131071)
 exact hr.strict (hx.pairEq (w:=w) zCap P (a+w-y) (ht (hi.trans hl)) (ht hl) hd) hp
  (Four.volume_sound h₁) (Four.volume_sound h₂)
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nuq8(hi:655355≤j)(hl:j≤1460000):
  canPair 5 true 5 1 j:=by
 exact pair_sound (i:=655355) (l:=1460000) (a:=23518) (w:=10681) (zCap:=2939) (P:=4997)
   (y:=3919) (m:=18357) (e:=117) (δ:=1192756148835509473536) (f:=2196730766644) (U:=6438391366179132)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nuq9(hi:655355≤j)(hl:j≤1460000):
  canPair 5 true 5 2 j:=by
 exact pair_sound (i:=655355) (l:=1460000) (a:=24052) (w:=10568) (zCap:=3061) (P:=4263)
   (y:=3935) (m:=18585) (e:=94) (δ:=1221742870226778427968) (f:=2220054928549) (U:=6569017210545570)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nur0(hi:655355≤j)(hl:j≤1460000):
  canPair 5 true 6 1 j:=by
 exact pair_sound (i:=655355) (l:=1460000) (a:=23518) (w:=10681) (zCap:=2939) (P:=4997)
   (y:=3919) (m:=18357) (e:=117) (δ:=1193938266137921633664) (f:=2194277692446) (U:=6440792036160348)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nur1(hi:655355≤j)(hl:j≤1460000):
  canPair 5 true 6 2 j:=by
 exact pair_sound (i:=655355) (l:=1460000) (a:=24052) (w:=10568) (zCap:=3061) (P:=4263)
   (y:=3935) (m:=18585) (e:=94) (δ:=1222847580738223076800) (f:=2218055698683) (U:=6571512737751316)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nur2(hi:655355≤j)(hl:j≤1460000):
  canPair 5 true 7 1 j:=by
 exact pair_sound (i:=655355) (l:=1460000) (a:=23518) (w:=10681) (zCap:=2939) (P:=4997)
   (y:=3919) (m:=18357) (e:=117) (δ:=1195121453227000826176) (f:=2191822739217) (U:=6443195171772088)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nur3(hi:655355≤j)(hl:j≤1460000):
  canPair 5 true 7 2 j:=by
 exact pair_sound (i:=655355) (l:=1460000) (a:=24052) (w:=10568) (zCap:=3061) (P:=4263)
   (y:=3935) (m:=18585) (e:=94) (δ:=1223953300321418946368) (f:=2216054943657) (U:=6574010803178636)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nur4(hi:655355≤j)(hl:j≤1460000):
  canPair 5 true 8 1 j:=by
 exact pair_sound (i:=655355) (l:=1460000) (a:=23518) (w:=10681) (zCap:=2939) (P:=4997)
   (y:=3919) (m:=18357) (e:=117) (δ:=1196358862025162373504) (f:=2189365905998) (U:=6445803530683062)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nur5(hi:655355≤j)(hl:j≤1460000):
  canPair 5 true 8 2 j:=by
 exact pair_sound (i:=655355) (l:=1460000) (a:=24052) (w:=10568) (zCap:=3061) (P:=4263)
   (y:=3935) (m:=18585) (e:=94) (δ:=1225059363628286292480) (f:=2214052662696) (U:=6576508868059812)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nur6(hi:655355≤j)(hl:j≤1460000):
  canPair 5 true 9 1 j:=by
 exact pair_sound (i:=655355) (l:=1460000) (a:=23518) (w:=10681) (zCap:=2939) (P:=4997)
   (y:=3919) (m:=18357) (e:=117) (δ:=1197607825219148092288) (f:=2186907191830) (U:=6448454349185662)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nur7(hi:655355≤j)(hl:j≤1460000):
  canPair 5 true 9 2 j:=by
 exact pair_sound (i:=655355) (l:=1460000) (a:=24052) (w:=10568) (zCap:=3061) (P:=4263)
   (y:=3935) (m:=18585) (e:=94) (δ:=1226166436863531950400) (f:=2212048855025) (U:=6579009473097900)
   Kq hi hl
theorem nn02(hs:5≤G∧G≤9)(hr:r=1∨r=2)
  (hi:655355≤j)(hl:j≤1460000):canPair 5 true G r j:=by
 have hg:G=5∨G=6∨G=7∨G=8∨G=9:=by omega
 rcases hg with rfl|rfl|rfl|rfl|rfl<;>rcases hr with rfl|rfl
 · exact nuq8 hi hl
 · exact nuq9 hi hl
 · exact nur0 hi hl
 · exact nur1 hi hl
 · exact nur2 hi hl
 · exact nur3 hi hl
 · exact nur4 hi hl
 · exact nur5 hi hl
 · exact nur6 hi hl
 · exact nur7 hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem remainder5(hi:1460001≤j)(hl:j≤1604574):
  usable 131071 5 4 7000000000000000 j:=
 schedule_sound (xs:=[
  ⟨9854,5905,9864,300,1525000,348571986004986⟩,
  ⟨5698,3486,5657,161,1604574,41811204787586⟩]) Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nus0(hi:786426≤j)(hl:j≤1460000):
  canPair 6 true 6 1 j:=by
 exact pair_sound (i:=786426) (l:=1460000) (a:=19155) (w:=8699) (zCap:=2394) (P:=4070)
   (y:=3192) (m:=14951) (e:=95) (δ:=559364175333174528288) (f:=959789532215) (U:=2986533116532557)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nus1(hi:786426≤j)(hl:j≤1460000):
  canPair 6 true 6 2 j:=by
 exact pair_sound (i:=786426) (l:=1460000) (a:=19628) (w:=8624) (zCap:=2498) (P:=3479)
   (y:=3211) (m:=15167) (e:=77) (δ:=576595556852447513408) (f:=978347696294) (U:=3068753681632720)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nus2(hi:786426≤j)(hl:j≤1460000):
  canPair 6 true 7 1 j:=by
 exact pair_sound (i:=786426) (l:=1460000) (a:=19155) (w:=8699) (zCap:=2394) (P:=4070)
   (y:=3192) (m:=14951) (e:=95) (δ:=559875715480228033536) (f:=958711456864) (U:=2987526667786597)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nus3(hi:786426≤j)(hl:j≤1460000):
  canPair 6 true 7 2 j:=by
 exact pair_sound (i:=786426) (l:=1460000) (a:=19628) (w:=8624) (zCap:=2498) (P:=3479)
   (y:=3211) (m:=15167) (e:=77) (δ:=577055167292845028768) (f:=977456017619) (U:=3069714741508810)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nus4(hi:786426≤j)(hl:j≤1460000):
  canPair 6 true 8 1 j:=by
 exact pair_sound (i:=786426) (l:=1460000) (a:=19155) (w:=8699) (zCap:=2394) (P:=4070)
   (y:=3192) (m:=14951) (e:=95) (δ:=560387470306064658368) (f:=957632367490) (U:=2988520137063177)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nus5(hi:786426≤j)(hl:j≤1460000):
  canPair 6 true 8 2 j:=by
 exact pair_sound (i:=786426) (l:=1460000) (a:=19628) (w:=8624) (zCap:=2498) (P:=3479)
   (y:=3211) (m:=15167) (e:=77) (δ:=577515297838675908800) (f:=976563505210) (U:=3070677044695995)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nus6(hi:786426≤j)(hl:j≤1460000):
  canPair 6 true 9 1 j:=by
 exact pair_sound (i:=786426) (l:=1460000) (a:=19155) (w:=8699) (zCap:=2394) (P:=4070)
   (y:=3192) (m:=14951) (e:=95) (δ:=560899795181458508768) (f:=956552263457) (U:=2989514879429161)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nus7(hi:786426≤j)(hl:j≤1460000):
  canPair 6 true 9 2 j:=by
 exact pair_sound (i:=786426) (l:=1460000) (a:=19628) (w:=8624) (zCap:=2498) (P:=3479)
   (y:=3211) (m:=15167) (e:=77) (δ:=577975587309213775264) (f:=975670158547) (U:=3071639212937150)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nur8(hi:786426≤j)(hl:j≤1460000):
  canPair 6 true 10 1 j:=by
 exact pair_sound (i:=786426) (l:=1460000) (a:=19155) (w:=8699) (zCap:=2394) (P:=4070)
   (y:=3192) (m:=14951) (e:=95) (δ:=561412335004878477280) (f:=955471144129) (U:=2990509539714653)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nur9(hi:786426≤j)(hl:j≤1460000):
  canPair 6 true 10 2 j:=by
 exact pair_sound (i:=786426) (l:=1460000) (a:=19628) (w:=8624) (zCap:=2498) (P:=3479)
   (y:=3211) (m:=15167) (e:=77) (δ:=578445876341511666976) (f:=974775977111) (U:=3072638784822426)
   Kq hi hl
theorem nn03(hs:6≤G∧G≤10)(hr:r=1∨r=2)
  (hi:786426≤j)(hl:j≤1460000):canPair 6 true G r j:=by
 have hg:G=6∨G=7∨G=8∨G=9∨G=10:=by omega
 rcases hg with rfl|rfl|rfl|rfl|rfl<;>rcases hr with rfl|rfl
 · exact nus0 hi hl
 · exact nus1 hi hl
 · exact nus2 hi hl
 · exact nus3 hi hl
 · exact nus4 hi hl
 · exact nus5 hi hl
 · exact nus6 hi hl
 · exact nus7 hi hl
 · exact nur8 hi hl
 · exact nur9 hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem remainder6(hi:1460001≤j)(hl:j≤1782860):
  usable 131071 6 4 7000000000000000 j:=
 schedule_sound (xs:=[
  ⟨13307,7429,13136,387,1508750,998804489566374⟩,
  ⟨14723,8289,14767,435,1581875,1567918685738836⟩,
  ⟨7926,4866,8019,228,1691562,163481439683817⟩,
  ⟨9851,6472,10317,299,1782860,470588804693335⟩]) Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nut2(hi:917497≤j)(hl:j≤1460000):
  canPair 7 true 7 1 j:=by
 exact pair_sound (i:=917497) (l:=1460000) (a:=16157) (w:=7338) (zCap:=2019) (P:=3433)
   (y:=2692) (m:=12611) (e:=80) (δ:=300423348649833709312) (f:=482361094278) (U:=1588479968049679)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nut3(hi:917497≤j)(hl:j≤1460000):
  canPair 7 true 7 2 j:=by
 exact pair_sound (i:=917497) (l:=1460000) (a:=16578) (w:=7284) (zCap:=2110) (P:=2939)
   (y:=2712) (m:=12811) (e:=65) (δ:=311093197976568305152) (f:=495045713020) (U:=1640817445969548)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nut4(hi:917497≤j)(hl:j≤1460000):
  canPair 7 true 8 1 j:=by
 exact pair_sound (i:=917497) (l:=1460000) (a:=16157) (w:=7338) (zCap:=2019) (P:=3433)
   (y:=2692) (m:=12611) (e:=80) (δ:=300663521442818299264) (f:=481815605759) (U:=1588895793749174)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nut5(hi:917497≤j)(hl:j≤1460000):
  canPair 7 true 8 2 j:=by
 exact pair_sound (i:=917497) (l:=1460000) (a:=16578) (w:=7284) (zCap:=2110) (P:=2939)
   (y:=2712) (m:=12811) (e:=65) (δ:=311323567143175058048) (f:=494591254993) (U:=1641279373432378)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nut6(hi:917497≤j)(hl:j≤1460000):
  canPair 7 true 9 1 j:=by
 exact pair_sound (i:=917497) (l:=1460000) (a:=16157) (w:=7338) (zCap:=2019) (P:=3433)
   (y:=2692) (m:=12611) (e:=80) (δ:=300904015378086623616) (f:=481269508775) (U:=1589312286381964)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nut7(hi:917497≤j)(hl:j≤1460000):
  canPair 7 true 9 2 j:=by
 exact pair_sound (i:=917497) (l:=1460000) (a:=16578) (w:=7284) (zCap:=2110) (P:=2939)
   (y:=2712) (m:=12811) (e:=65) (δ:=311554245815444290560) (f:=494136293784) (U:=1641742020011358)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nus8(hi:917497≤j)(hl:j≤1460000):
  canPair 7 true 10 1 j:=by
 exact pair_sound (i:=917497) (l:=1460000) (a:=16157) (w:=7338) (zCap:=2019) (P:=3433)
   (y:=2692) (m:=12611) (e:=80) (δ:=301144617687985245056) (f:=480722802875) (U:=1589728633890174)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nus9(hi:917497≤j)(hl:j≤1460000):
  canPair 7 true 10 2 j:=by
 exact pair_sound (i:=917497) (l:=1460000) (a:=16578) (w:=7284) (zCap:=2110) (P:=2939)
   (y:=2712) (m:=12811) (e:=65) (δ:=311785016432166258176) (f:=493680829020) (U:=1642204555434194)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nut0(hi:917497≤j)(hl:j≤1460000):
  canPair 7 true 11 1 j:=by
 exact pair_sound (i:=917497) (l:=1460000) (a:=16157) (w:=7338) (zCap:=2019) (P:=3433)
   (y:=2692) (m:=12611) (e:=80) (δ:=301385541538504649856) (f:=480175487605) (U:=1590145649021084)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nut1(hi:917497≤j)(hl:j≤1460000):
  canPair 7 true 11 2 j:=by
 exact pair_sound (i:=917497) (l:=1460000) (a:=16578) (w:=7284) (zCap:=2110) (P:=2939)
   (y:=2712) (m:=12811) (e:=65) (δ:=312016096931024708480) (f:=493224860331) (U:=1642667810727782)
   Kq hi hl
theorem nn04(hs:7≤G∧G≤11)(hr:r=1∨r=2)
  (hi:917497≤j)(hl:j≤1460000):canPair 7 true G r j:=by
 have hg:G=7∨G=8∨G=9∨G=10∨G=11:=by omega
 rcases hg with rfl|rfl|rfl|rfl|rfl<;>rcases hr with rfl|rfl
 · exact nut2 hi hl
 · exact nut3 hi hl
 · exact nut4 hi hl
 · exact nut5 hi hl
 · exact nut6 hi hl
 · exact nut7 hi hl
 · exact nus8 hi hl
 · exact nus9 hi hl
 · exact nut0 hi hl
 · exact nut1 hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem remainder7(hi:1460001≤j)(hl:j≤1961146):
  usable 131071 7 4 7000000000000000 j:=
 schedule_sound (xs:=[
  ⟨6974,3553,6777,192,1496562,62114230793719⟩,
  ⟨13006,7060,12883,373,1551405,876062997205764⟩,
  ⟨13185,7751,13109,366,1633669,1124281166021462⟩,
  ⟨11477,7141,11769,333,1757065,760792173661990⟩,
  ⟨11152,7436,11685,317,1942159,836223590985124⟩,
  ⟨9611,6832,7939,77,1961146,530886976563206⟩]) Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nuu4(hi:1048568≤j)(hl:j≤1500000):
  canPair 8 true 8 1 j:=by
 exact pair_sound (i:=1048568) (l:=1500000) (a:=13913) (w:=6314) (zCap:=1628) (P:=2936)
   (y:=1971) (m:=10231) (e:=0) (δ:=166195873930478297440) (f:=313936426771) (U:=930998665891102)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nuu5(hi:1048568≤j)(hl:j≤1500000):
  canPair 8 true 8 2 j:=by
 exact pair_sound (i:=1048568) (l:=1500000) (a:=14589) (w:=6631) (zCap:=1805) (P:=2652)
   (y:=2002) (m:=10728) (e:=0) (δ:=201800262850557324128) (f:=374715891427) (U:=1124321398394066)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nuu6(hi:1048568≤j)(hl:j≤1500000):
  canPair 8 true 9 1 j:=by
 exact pair_sound (i:=1048568) (l:=1500000) (a:=14638) (w:=6642) (zCap:=1799) (P:=3082)
   (y:=2038) (m:=10764) (e:=0) (δ:=204608252343747839584) (f:=386657877499) (U:=1146331206852709)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nuu7(hi:1048568≤j)(hl:j≤1500000):
  canPair 8 true 9 2 j:=by
 exact pair_sound (i:=1048568) (l:=1500000) (a:=14672) (w:=6667) (zCap:=1858) (P:=2667)
   (y:=1992) (m:=10789) (e:=0) (δ:=206813007135876008960) (f:=383863763808) (U:=1152098199413981)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nut8(hi:1048568≤j)(hl:j≤1500000):
  canPair 8 true 10 1 j:=by
 exact pair_sound (i:=1048568) (l:=1500000) (a:=14638) (w:=6638) (zCap:=1871) (P:=3088)
   (y:=1994) (m:=10764) (e:=0) (δ:=205178058431593719328) (f:=387377159369) (U:=1149185349059725)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nut9(hi:1048568≤j)(hl:j≤1500000):
  canPair 8 true 10 2 j:=by
 exact pair_sound (i:=1048568) (l:=1500000) (a:=13913) (w:=6290) (zCap:=1676) (P:=2516)
   (y:=1720) (m:=10231) (e:=0) (δ:=165017464113734553984) (f:=305175558572) (U:=918214830384855)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nuu0(hi:1048568≤j)(hl:j≤1500000):
  canPair 8 true 11 1 j:=by
 exact pair_sound (i:=1048568) (l:=1500000) (a:=14589) (w:=6597) (zCap:=1840) (P:=3071)
   (y:=1872) (m:=10728) (e:=0) (δ:=201265328882845514144) (f:=379266155013) (U:=1126585740416177)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nuu1(hi:1048568≤j)(hl:j≤1500000):
  canPair 8 true 11 2 j:=by
 exact pair_sound (i:=1048568) (l:=1500000) (a:=14774) (w:=6666) (zCap:=1712) (P:=2666)
   (y:=1764) (m:=10864) (e:=0) (δ:=208254009581976502208) (f:=384350796750) (U:=1158055963889807)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nuu2(hi:1048568≤j)(hl:j≤1500000):
  canPair 8 true 12 1 j:=by
 exact pair_sound (i:=1048568) (l:=1500000) (a:=14638) (w:=6633) (zCap:=1919) (P:=3082)
   (y:=1951) (m:=10764) (e:=0) (δ:=205342768695834082016) (f:=387234298111) (U:=1149678509426036)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nuu3(hi:1048568≤j)(hl:j≤1500000):
  canPair 8 true 12 2 j:=by
 exact pair_sound (i:=1048568) (l:=1500000) (a:=14823) (w:=6661) (zCap:=1744) (P:=2664)
   (y:=1484) (m:=10900) (e:=0) (δ:=209849298180242750464) (f:=386518218464) (U:=1166192080233034)
   Kq hi hl
theorem nn05(hs:8≤G∧G≤12)(hr:r=1∨r=2)
  (hi:1048568≤j)(hl:j≤1500000):canPair 8 true G r j:=by
 have hg:G=8∨G=9∨G=10∨G=11∨G=12:=by omega
 rcases hg with rfl|rfl|rfl|rfl|rfl<;>rcases hr with rfl|rfl
 · exact nuu4 hi hl
 · exact nuu5 hi hl
 · exact nuu6 hi hl
 · exact nuu7 hi hl
 · exact nut8 hi hl
 · exact nut9 hi hl
 · exact nuu0 hi hl
 · exact nuu1 hi hl
 · exact nuu2 hi hl
 · exact nuu3 hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem remainder8(hi:1500001≤j)(hl:j≤2139432):
  usable 131071 8 4 7000000000000000 j:=
 schedule_sound (xs:=[
  ⟨11544,6039,11360,323,1548750,503633752203696⟩,
  ⟨9039,4994,8865,242,1603593,216184179016423⟩,
  ⟨11565,6802,11636,322,1685857,685596166167763⟩,
  ⟨10327,6388,10662,298,1809253,503854893373642⟩,
  ⟨7066,4570,7414,197,1994347,128907585672222⟩,
  ⟨6822,4749,7315,187,2139432,139264730761758⟩]) Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nuu8(hi:1179639≤j)(hl:j≤1460000):
  canPair 9 false 12 1 j:=by
 by_cases h0:j≤1319819
 · exact pair_sound (i:=1179639) (l:=1319819) (a:=12229) (w:=5595) (zCap:=1630) (P:=2627)
    (y:=2186) (m:=11488) (e:=314) (δ:=115782600297385558016) (f:=5832350323946) (U:=447507919085335)
    Kq (by omega) (by omega)
 by_cases h1:j≤1389910
 · exact pair_sound (i:=1319820) (l:=1389910) (a:=11735) (w:=5621) (zCap:=1794) (P:=2604)
    (y:=1901) (m:=11258) (e:=311) (δ:=111801668345683509248) (f:=5549265697958) (U:=432038784228550)
    Kq (by omega) (by omega)
 by_cases h2:j≤1424955
 · exact pair_sound (i:=1389911) (l:=1424955) (a:=11720) (w:=5625) (zCap:=1784) (P:=2602)
    (y:=1898) (m:=11247) (e:=311) (δ:=111657584064360087552) (f:=5557943999168) (U:=431497824615776)
    Kq (by omega) (by omega)
 by_cases h3:j≤1442478
 · exact pair_sound (i:=1424956) (l:=1442478) (a:=7972) (w:=3806) (zCap:=1109) (P:=1827)
    (y:=1250) (m:=7617) (e:=210) (δ:=23571919493296553984) (f:=907300321080) (U:=90827037157691)
    Kq (by omega) (by omega)
 by_cases h4:j≤1451239
 · exact pair_sound (i:=1442479) (l:=1451239) (a:=12252) (w:=5662) (zCap:=1585) (P:=2605)
    (y:=1910) (m:=11690) (e:=319) (δ:=123693457305614417920) (f:=0) (U:=471853093359430)
    Kq (by omega) (by omega)
 exact pair_sound (i:=1451240) (l:=1460000) (a:=11083) (w:=5318) (zCap:=1661) (P:=2470)
   (y:=1746) (m:=10635) (e:=294) (δ:=90438306698929373184) (f:=0) (U:=344994761272161)
   Kq (by omega) (by omega)
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nuu9(hi:1179639≤j)(hl:j≤1460000):
  canPair 9 false 12 2 j:=by
 exact pair_sound (i:=1179639) (l:=1460000) (a:=11698) (w:=5603) (zCap:=1793) (P:=2417)
   (y:=1839) (m:=11197) (e:=307) (δ:=110845098300723691520) (f:=4141466119147) (U:=426981959514852)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nuv0(hi:1179639≤j)(hl:j≤1460000):
  canPair 9 false 13 1 j:=by
 by_cases h0:j≤1319819
 · exact pair_sound (i:=1179639) (l:=1319819) (a:=12229) (w:=5595) (zCap:=1630) (P:=2627)
    (y:=2594) (m:=11488) (e:=314) (δ:=115816683837595058176) (f:=5483970273343) (U:=447289557422372)
    Kq (by omega) (by omega)
 by_cases h1:j≤1389910
 · exact pair_sound (i:=1319820) (l:=1389910) (a:=10589) (w:=5048) (zCap:=1583) (P:=2349)
    (y:=1928) (m:=10145) (e:=279) (δ:=73430817733408456704) (f:=3615849312905) (U:=283732188933146)
    Kq (by omega) (by omega)
 by_cases h2:j≤1424955
 · exact pair_sound (i:=1389911) (l:=1424955) (a:=10583) (w:=4866) (zCap:=1333) (P:=2261)
    (y:=1821) (m:=10036) (e:=273) (δ:=66618470535672365056) (f:=3195991847151) (U:=257325289239700)
    Kq (by omega) (by omega)
 by_cases h3:j≤1442478
 · exact pair_sound (i:=1424956) (l:=1442478) (a:=12328) (w:=5855) (zCap:=1750) (P:=2755)
    (y:=1979) (m:=11772) (e:=324) (δ:=133377243556297834496) (f:=4942070558138) (U:=513735876848947)
    Kq (by omega) (by omega)
 by_cases h4:j≤1446859
 · exact pair_sound (i:=1442479) (l:=1446859) (a:=10919) (w:=5185) (zCap:=1552) (P:=2444)
    (y:=1735) (m:=10434) (e:=287) (δ:=83013649351161675776) (f:=0) (U:=316671941189429)
    Kq (by omega) (by omega)
 by_cases h5:j≤1451239
 · exact pair_sound (i:=1446860) (l:=1451239) (a:=11026) (w:=5236) (zCap:=1564) (P:=2465)
    (y:=1757) (m:=10545) (e:=290) (δ:=86448902045664018432) (f:=0) (U:=329776390249878)
    Kq (by omega) (by omega)
 exact pair_sound (i:=1451240) (l:=1460000) (a:=11027) (w:=5249) (zCap:=1512) (P:=2540)
   (y:=1872) (m:=10560) (e:=290) (δ:=87202875107416211456) (f:=0) (U:=332652569226899)
   Kq (by omega) (by omega)
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nuv1(hi:1179639≤j)(hl:j≤1460000):
  canPair 9 false 13 2 j:=by
 by_cases h0:j≤1319819
 · exact pair_sound (i:=1179639) (l:=1319819) (a:=11303) (w:=5241) (zCap:=1668) (P:=2116)
    (y:=1861) (m:=10746) (e:=288) (δ:=89561579591574749184) (f:=4136011156873) (U:=345786323929909)
    Kq (by omega) (by omega)
 by_cases h1:j≤1389910
 · exact pair_sound (i:=1319820) (l:=1389910) (a:=11303) (w:=5241) (zCap:=1668) (P:=2116)
    (y:=1861) (m:=10746) (e:=288) (δ:=89561579591574749184) (f:=4136011156873) (U:=345786323929909)
    Kq (by omega) (by omega)
 by_cases h2:j≤1424955
 · exact pair_sound (i:=1389911) (l:=1424955) (a:=11940) (w:=5533) (zCap:=1685) (P:=2246)
    (y:=1745) (m:=11358) (e:=305) (δ:=111356571272150253568) (f:=5147980608405) (U:=429939588549652)
    Kq (by omega) (by omega)
 by_cases h3:j≤1442478
 · exact pair_sound (i:=1424956) (l:=1442478) (a:=11389) (w:=5372) (zCap:=1589) (P:=2398)
    (y:=1489) (m:=10856) (e:=297) (δ:=95871177143924031488) (f:=3551837925093) (U:=369271355228270)
    Kq (by omega) (by omega)
 exact pair_sound (i:=1442479) (l:=1460000) (a:=11450) (w:=5309) (zCap:=1758) (P:=2138)
   (y:=1501) (m:=10888) (e:=292) (δ:=95487982138773471232) (f:=0) (U:=364257744364828)
   Kq (by omega) (by omega)
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nuv8(hi:1179639≤j)(hl:j≤1460000):
  canPair 9 true 9 1 j:=by
 exact pair_sound (i:=1179639) (l:=1460000) (a:=12837) (w:=5849) (zCap:=1630) (P:=2718)
   (y:=1907) (m:=9439) (e:=0) (δ:=129608837620479794056) (f:=231562466040) (U:=722644051677394)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nuv9(hi:1179639≤j)(hl:j≤1460000):
  canPair 9 true 9 2 j:=by
 exact pair_sound (i:=1179639) (l:=1460000) (a:=12769) (w:=5816) (zCap:=1547) (P:=2326)
   (y:=1852) (m:=9389) (e:=0) (δ:=125646839093351247556) (f:=220427622524) (U:=696555840044806)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nuv2(hi:1179639≤j)(hl:j≤1460000):
  canPair 9 true 10 1 j:=by
 exact pair_sound (i:=1179639) (l:=1460000) (a:=12837) (w:=5847) (zCap:=1629) (P:=2719)
   (y:=1895) (m:=9439) (e:=0) (δ:=129588467600170553197) (f:=231373075235) (U:=722379684596668)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nuv3(hi:1179639≤j)(hl:j≤1460000):
  canPair 9 true 10 2 j:=by
 exact pair_sound (i:=1179639) (l:=1460000) (a:=12263) (w:=5586) (zCap:=1532) (P:=2234)
   (y:=1767) (m:=9017) (e:=0) (δ:=107248169613879624540) (f:=188117004132) (U:=594525474350886)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nuv4(hi:1179639≤j)(hl:j≤1460000):
  canPair 9 true 11 1 j:=by
 exact pair_sound (i:=1179639) (l:=1460000) (a:=12905) (w:=5868) (zCap:=1638) (P:=2734)
   (y:=1856) (m:=9489) (e:=0) (δ:=132021124657856050061) (f:=235375536387) (U:=735604319166635)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nuv5(hi:1179639≤j)(hl:j≤1460000):
  canPair 9 true 11 2 j:=by
 exact pair_sound (i:=1179639) (l:=1460000) (a:=12803) (w:=5843) (zCap:=1569) (P:=2337)
   (y:=1904) (m:=9414) (e:=0) (δ:=127708608009312122456) (f:=224109535528) (U:=708049719693053)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nuv6(hi:1179639≤j)(hl:j≤1460000):
  canPair 9 true 12 1 j:=by
 exact pair_sound (i:=1179639) (l:=1460000) (a:=12905) (w:=5880) (zCap:=1740) (P:=2737)
   (y:=1898) (m:=9489) (e:=0) (δ:=133076723573628993982) (f:=237322282146) (U:=741549801963631)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nuv7(hi:1179639≤j)(hl:j≤1460000):
  canPair 9 true 12 2 j:=by
 exact pair_sound (i:=1179639) (l:=1460000) (a:=12988) (w:=5866) (zCap:=1596) (P:=2346)
   (y:=1592) (m:=9550) (e:=0) (δ:=132701007777103320647) (f:=231571845481) (U:=734448988998821)
   Kq hi hl
theorem nn06(hs:9≤G∧G≤12)(hr:r=1∨r=2)
  (hi:1179639≤j)(hl:j≤1460000):canPair 9 true G r j:=by
 have hg:G=9∨G=10∨G=11∨G=12:=by omega
 rcases hg with rfl|rfl|rfl|rfl<;>rcases hr with rfl|rfl
 · exact nuv8 hi hl
 · exact nuv9 hi hl
 · exact nuv2 hi hl
 · exact nuv3 hi hl
 · exact nuv4 hi hl
 · exact nuv5 hi hl
 · exact nuv6 hi hl
 · exact nuv7 hi hl
theorem nc9m(hs:12≤G∧G≤13)(hr:r=1∨r=2)
  (hi:1179639≤j)(hl:j≤1460000):canPair 9 false G r j:=by
 have hg:G=12∨G=13:=by omega
 rcases hg with rfl|rfl<;>rcases hr with rfl|rfl
 · exact nuu8 hi hl
 · exact nuu9 hi hl
 · exact nuv0 hi hl
 · exact nuv1 hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem remainder9(hi:1460001≤j)(hl:j≤2317718):
  usable 131071 9 4 7000000000000000 j:=
 schedule_sound (xs:=[
  ⟨11912,5807,11482,318,1487000,482194986310634⟩,
  ⟨11741,5744,11384,315,1517375,463833449883089⟩,
  ⟨11645,5809,11409,317,1562937,475472318677117⟩,
  ⟨11037,5801,10811,289,1631280,437926941183270⟩,
  ⟨5363,2975,5372,145,1733794,28311748847859⟩,
  ⟨7831,4831,7991,209,1887565,169862716543939⟩,
  ⟨6272,4167,6575,165,2118221,88158232918808⟩,
  ⟨7992,5669,8641,208,2317718,289823302651728⟩]) Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nuo6(hi:1310710≤j)(hl:j≤1465000):
  canPair 10 false 12 1 j:=by
 by_cases h0:j≤1387855
 · exact pair_sound (i:=1310710) (l:=1387855) (a:=11903) (w:=5670) (zCap:=1731) (P:=2651)
    (y:=1876) (m:=11415) (e:=314) (δ:=118231180756089732828) (f:=1962396303214) (U:=452978543273189)
    Kq (by omega) (by omega)
 by_cases h1:j≤1426428
 · exact pair_sound (i:=1387856) (l:=1426428) (a:=11903) (w:=5670) (zCap:=1731) (P:=2651)
    (y:=1876) (m:=11415) (e:=314) (δ:=118231180756089732828) (f:=1962396303214) (U:=452978543273189)
    Kq (by omega) (by omega)
 by_cases h2:j≤1445714
 · exact pair_sound (i:=1426429) (l:=1445714) (a:=11704) (w:=5531) (zCap:=1738) (P:=2568)
    (y:=1936) (m:=11176) (e:=307) (δ:=107985199602053504962) (f:=1413057654753) (U:=413343892523902)
    Kq (by omega) (by omega)
 exact pair_sound (i:=1445715) (l:=1465000) (a:=11903) (w:=5670) (zCap:=1731) (P:=2651)
   (y:=1876) (m:=11415) (e:=314) (δ:=118745607247806857216) (f:=0) (U:=452978543273189)
   Kq (by omega) (by omega)
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nuo7(hi:1310710≤j)(hl:j≤1465000):
  canPair 10 false 12 2 j:=by
 exact pair_sound (i:=1310710) (l:=1465000) (a:=11440) (w:=5309) (zCap:=1734) (P:=2139)
   (y:=1762) (m:=10888) (e:=292) (δ:=95135897205414156216) (f:=1114521398236) (U:=364029159827387)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nuo8(hi:1310710≤j)(hl:j≤1465000):
  canPair 10 false 13 1 j:=by
 by_cases h0:j≤1387855
 · exact pair_sound (i:=1310710) (l:=1387855) (a:=12058) (w:=5590) (zCap:=1587) (P:=2568)
    (y:=1885) (m:=11529) (e:=314) (δ:=117063317123281854928) (f:=1879903637736) (U:=448441005030385)
    Kq (by omega) (by omega)
 by_cases h1:j≤1426428
 · exact pair_sound (i:=1387856) (l:=1426428) (a:=12128) (w:=5579) (zCap:=1575) (P:=2579)
    (y:=2095) (m:=11504) (e:=313) (δ:=116199108211382292412) (f:=1882408814558) (U:=445146814814942)
    Kq (by omega) (by omega)
 by_cases h2:j≤1445714
 · exact pair_sound (i:=1426429) (l:=1445714) (a:=11964) (w:=5612) (zCap:=1706) (P:=2633)
    (y:=1883) (m:=11409) (e:=312) (δ:=116223046785143486096) (f:=1436938574664) (U:=444792666385586)
    Kq (by omega) (by omega)
 by_cases h3:j≤1455357
 · exact pair_sound (i:=1445715) (l:=1455357) (a:=12063) (w:=5666) (zCap:=1757) (P:=2651)
    (y:=2007) (m:=11524) (e:=315) (δ:=121305510264646402048) (f:=0) (U:=462743798311792)
    Kq (by omega) (by omega)
 exact pair_sound (i:=1455358) (l:=1465000) (a:=12037) (w:=5666) (zCap:=1753) (P:=2649)
   (y:=2003) (m:=11522) (e:=315) (δ:=121230729139741523968) (f:=0) (U:=462458530959097)
   Kq (by omega) (by omega)
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nuo9(hi:1310710≤j)(hl:j≤1465000):
  canPair 10 false 13 2 j:=by
 by_cases h0:j≤1387855
 · exact pair_sound (i:=1310710) (l:=1387855) (a:=11981) (w:=5540) (zCap:=1831) (P:=2232)
    (y:=1252) (m:=11396) (e:=305) (δ:=113604149478142001274) (f:=1737278496829) (U:=435102703620368)
    Kq (by omega) (by omega)
 exact pair_sound (i:=1387856) (l:=1465000) (a:=9887) (w:=4588) (zCap:=1513) (P:=1848)
   (y:=1364) (m:=9407) (e:=252) (δ:=53111924604306395260) (f:=603744471102) (U:=203209653425026)
   Kq (by omega) (by omega)
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nup0(hi:1310710≤j)(hl:j≤1465000):
  canPair 10 false 14 1 j:=by
 exact pair_sound (i:=1310710) (l:=1465000) (a:=7636) (w:=3817) (zCap:=1271) (P:=1907)
   (y:=1285) (m:=7150) (e:=181) (δ:=21645493148698542080) (f:=1702663957314) (U:=85976331442073)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nup1(hi:1310710≤j)(hl:j≤1465000):
  canPair 10 false 14 2 j:=by
 exact pair_sound (i:=1310710) (l:=1465000) (a:=8518) (w:=4255) (zCap:=1417) (P:=2126)
   (y:=1704) (m:=7968) (e:=201) (δ:=33445383040088145920) (f:=2657762392214) (U:=132899536015233)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nup2(hi:1310710≤j)(hl:j≤1465000):
  canPair 10 true 10 1 j:=by
 exact pair_sound (i:=1310710) (l:=1465000) (a:=12370) (w:=5663) (zCap:=1584) (P:=2632)
   (y:=1952) (m:=9095) (e:=0) (δ:=119255158679562943028) (f:=202037620902) (U:=662029190486855)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nup3(hi:1310710≤j)(hl:j≤1465000):
  canPair 10 true 10 2 j:=by
 exact pair_sound (i:=1310710) (l:=1465000) (a:=12217) (w:=5593) (zCap:=1526) (P:=2237)
   (y:=1914) (m:=8991) (e:=1) (δ:=112566355852509762138) (f:=186888407475) (U:=620984116596177)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nup4(hi:1310710≤j)(hl:j≤1465000):
  canPair 10 true 11 1 j:=by
 exact pair_sound (i:=1310710) (l:=1465000) (a:=12351) (w:=5660) (zCap:=1558) (P:=2631)
   (y:=1976) (m:=9081) (e:=0) (δ:=118672666260746726606) (f:=201042687545) (U:=658787261433779)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nup5(hi:1310710≤j)(hl:j≤1465000):
  canPair 10 true 11 2 j:=by
 exact pair_sound (i:=1310710) (l:=1465000) (a:=12349) (w:=5651) (zCap:=1533) (P:=2260)
   (y:=1925) (m:=9088) (e:=1) (δ:=117404053896830581210) (f:=194786729459) (U:=647534965591396)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nup6(hi:1310710≤j)(hl:j≤1465000):
  canPair 10 true 12 1 j:=by
 exact pair_sound (i:=1310710) (l:=1465000) (a:=12336) (w:=5663) (zCap:=1568) (P:=2634)
   (y:=2025) (m:=9070) (e:=0) (δ:=118635065108752080480) (f:=200983233232) (U:=658582878365658)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nup7(hi:1310710≤j)(hl:j≤1465000):
  canPair 10 true 12 2 j:=by
 exact pair_sound (i:=1310710) (l:=1465000) (a:=12300) (w:=5646) (zCap:=1545) (P:=2258)
   (y:=1979) (m:=9052) (e:=1) (δ:=116414628890030345406) (f:=193337185089) (U:=642274694438925)
   Kq hi hl
theorem nn00(hs:10≤G∧G≤12)(hr:r=1∨r=2)
  (hi:1310710≤j)(hl:j≤1465000):canPair 10 true G r j:=by
 have hg:G=10∨G=11∨G=12:=by omega
 rcases hg with rfl|rfl|rfl<;>rcases hr with rfl|rfl
 · exact nup2 hi hl
 · exact nup3 hi hl
 · exact nup4 hi hl
 · exact nup5 hi hl
 · exact nup6 hi hl
 · exact nup7 hi hl
theorem nc9l(hs:12≤G∧G≤14)(hr:r=1∨r=2)
  (hi:1310710≤j)(hl:j≤1465000):canPair 10 false G r j:=by
 have hg:G=12∨G=13∨G=14:=by omega
 rcases hg with rfl|rfl|rfl<;>rcases hr with rfl|rfl
 · exact nuo6 hi hl
 · exact nuo7 hi hl
 · exact nuo8 hi hl
 · exact nuo9 hi hl
 · exact nup0 hi hl
 · exact nup1 hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nw6n(hi:1465001≤j)(hl:j≤2496004):
  usable 131071 10 4 7000000000000000 j:=
 schedule_sound (xs:=[
  ⟨10611,4964,10154,276,1476390,277987741327761⟩,
  ⟨11315,5369,10878,297,1493475,372529273148215⟩,
  ⟨12267,5660,11803,318,1519102,489951900494458⟩,
  ⟨11337,5544,11060,304,1557542,409399526522898⟩,
  ⟨7613,3861,7399,195,1615202,91495479578920⟩,
  ⟨8756,4552,8663,229,1701692,174027295455367⟩,
  ⟨10072,5785,10307,278,1831427,394792877081642⟩,
  ⟨6112,3875,6394,166,2026029,70283933663081⟩,
  ⟨7953,5402,8640,214,2317932,257087372135273⟩,
  ⟨6840,4924,7446,169,2496004,169912718083323⟩]) Kq hi hl
def pairBound(B:ℕ):ℕ:=if B=5 then 1460000 else if B=6 then 1460000 else if B=7 then 1460000 else if B=8 then 1500000 else if B=9 then 1460000 else 1465000
theorem weightedCases(hb:5≤B∧B≤10)(hs:B≤G∧G≤B+4)(ht:G≤12)
  (hr:r=1∨r=2)(hi:131071*B≤j)(hl:j≤pairBound B):
  canPair B true G r j:=by
 obtain⟨hb₀,hb₁⟩:=hb
 interval_cases B
 · exact nn02 (by omega) hr hi hl
 · exact nn03 (by omega) hr hi hl
 · exact nn04 (by omega) hr hi hl
 · exact nn05 (by omega) hr hi hl
 · exact nn06 (by omega) hr hi hl
 · exact nn00 (by omega) hr hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nup8(hi:1441781≤j)(hl:j≤1505000):
  canPair 11 false 11 1 j:=by
 exact pair_sound (i:=1441781) (l:=1505000) (a:=10594) (w:=5104) (zCap:=1635) (P:=2364)
   (y:=1752) (m:=10244) (e:=282) (δ:=77418527854879834112) (f:=0) (U:=295328246516723)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nup9(hi:1441781≤j)(hl:j≤1505000):
  canPair 11 false 11 2 j:=by
 exact pair_sound (i:=1441781) (l:=1505000) (a:=8626) (w:=4034) (zCap:=1244) (P:=1637)
   (y:=1293) (m:=8275) (e:=222) (δ:=31804151802562347008) (f:=0) (U:=121323210916757)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nuq0(hi:1441781≤j)(hl:j≤1505000):
  canPair 11 false 12 1 j:=by
 by_cases h0:j≤1473390
 · exact pair_sound (i:=1441781) (l:=1473390) (a:=7501) (w:=3555) (zCap:=1085) (P:=1663)
    (y:=1271) (m:=7195) (e:=197) (δ:=18584745160249180160) (f:=0) (U:=70895176545140)
    Kq (by omega) (by omega)
 exact pair_sound (i:=1473391) (l:=1505000) (a:=8923) (w:=4263) (zCap:=1299) (P:=1996)
   (y:=1488) (m:=8615) (e:=236) (δ:=38306366071274471424) (f:=0) (U:=146127189908121)
   Kq (by omega) (by omega)
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nuq1(hi:1441781≤j)(hl:j≤1505000):
  canPair 11 false 12 2 j:=by
 exact pair_sound (i:=1441781) (l:=1505000) (a:=10523) (w:=4992) (zCap:=1579) (P:=2164)
   (y:=1699) (m:=10131) (e:=275) (δ:=73080471877519409152) (f:=0) (U:=278779876241758)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nuq2(hi:1441781≤j)(hl:j≤1505000):
  canPair 11 false 13 1 j:=by
 by_cases h0:j≤1449683
 · exact pair_sound (i:=1441781) (l:=1449683) (a:=10959) (w:=5124) (zCap:=1595) (P:=2386)
    (y:=1995) (m:=10450) (e:=285) (δ:=81609580138826039296) (f:=0) (U:=311315842204384)
    Kq (by omega) (by omega)
 by_cases h1:j≤1457585
 · exact pair_sound (i:=1449684) (l:=1457585) (a:=10931) (w:=5130) (zCap:=1591) (P:=2391)
    (y:=1975) (m:=10442) (e:=285) (δ:=81654081138361630720) (f:=0) (U:=311485600045630)
    Kq (by omega) (by omega)
 by_cases h2:j≤1473390
 · exact pair_sound (i:=1457586) (l:=1473390) (a:=10551) (w:=4970) (zCap:=1571) (P:=2309)
    (y:=1884) (m:=10111) (e:=276) (δ:=71860088263901446144) (f:=0) (U:=274124482207876)
    Kq (by omega) (by omega)
 exact pair_sound (i:=1473391) (l:=1505000) (a:=10825) (w:=5139) (zCap:=1662) (P:=2389)
   (y:=1944) (m:=10440) (e:=285) (δ:=81938823674726711296) (f:=0) (U:=312571806620509)
   Kq (by omega) (by omega)
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nuq3(hi:1441781≤j)(hl:j≤1505000):
  canPair 11 false 13 2 j:=by
 exact pair_sound (i:=1441781) (l:=1505000) (a:=7839) (w:=3537) (zCap:=976) (P:=1415)
   (y:=1229) (m:=7479) (e:=197) (δ:=19989332031646728192) (f:=0) (U:=76253250242793)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nuq4(hi:1441781≤j)(hl:j≤1505000):
  canPair 11 false 14 1 j:=by
 exact pair_sound (i:=1441781) (l:=1505000) (a:=10700) (w:=5152) (zCap:=1715) (P:=2573)
   (y:=2270) (m:=10026) (e:=248) (δ:=80458464873498542080) (f:=3661302002124) (U:=310585987951444)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nuq5(hi:1441781≤j)(hl:j≤1505000):
  canPair 11 false 14 2 j:=by
 exact pair_sound (i:=1441781) (l:=1505000) (a:=10092) (w:=4869) (zCap:=1620) (P:=2420)
   (y:=2190) (m:=9457) (e:=234) (δ:=63929740211667337216) (f:=2913569647930) (U:=246786174825494)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nuq6(hi:1441781≤j)(hl:j≤1505000):
  canPair 11 false 15 1 j:=by
 exact pair_sound (i:=1441781) (l:=1505000) (a:=9166) (w:=4384) (zCap:=1460) (P:=2191)
   (y:=2190) (m:=8576) (e:=211) (δ:=42754579855592914944) (f:=1886377876212) (U:=164982156744288)
   Kq hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nuq7(hi:1441781≤j)(hl:j≤1505000):
  canPair 11 false 15 2 j:=by
 exact pair_sound (i:=1441781) (l:=1505000) (a:=10390) (w:=4954) (zCap:=1647) (P:=2476)
   (y:=2474) (m:=9720) (e:=239) (δ:=70137198193618190336) (f:=3080476158100) (U:=270632654325894)
   Kq hi hl
theorem nn01(hs:11≤G∧G≤15)(hr:r=1∨r=2)
  (hi:1441781≤j)(hl:j≤1505000):canPair 11 false G r j:=by
 have hg:G=11∨G=12∨G=13∨G=14∨G=15:=by omega
 rcases hg with rfl|rfl|rfl|rfl|rfl<;>rcases hr with rfl|rfl
 · exact nup8 hi hl
 · exact nup9 hi hl
 · exact nuq0 hi hl
 · exact nuq1 hi hl
 · exact nuq2 hi hl
 · exact nuq3 hi hl
 · exact nuq4 hi hl
 · exact nuq5 hi hl
 · exact nuq6 hi hl
 · exact nuq7 hi hl
end Scalar7109.Biv
end
/- The column count is unchanged. Savings from low precision pins can be
summed before the uniform upper bound is imposed on the remaining ranks. -/
noncomputable section
section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e h i j m n p q r s t u v w δ U W:ℕ}
 {F G H Q R:Form k}{α β:k}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{r₀ μ:ι→ℕ}
structure Weighted(b u a w m e U W δ:ℕ):Prop where
 size:b≤a
 width:u≤w
 high:∃n,m≤n∧Balanced (a-b) (w-u) n
 localFee:∀j≤b+u,
  cost a w w (m-e*j)+(9-j)*W≤U+cost (a-b) (w-u) (w-u) (m-(e+1)*j)
 settle:262144*U≤262144*δ+244144*W
theorem weighted_pick(hc:Fintype.card ι=262144)
  (hcredit:244144≤ ∑i,(9-μ i))
  (hpay:262144*U≤262144*δ+244144*W)
  (h₁:∀i,finrank k ((physical k a w w d n).map
  (modTest H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (r₀ i)))+(9-μ i)*W≤U)
  (h₂:262144*δ+columns (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H)
   d (n-altitude d H)<columns a w w d n):
  ∃F∈physical k a w w d n,¬H∣F∧ ∀i,∃G,lineX (pin i)^(r₀ i) ∣
   tube (pin i) (msg i) (F-H*G):=by
 by_contra! h
 let f (i:ι):=modTest H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (r₀ i)
 have he:∀F∈physical k a w w d n,(∀i,f i F=0)→F∈multiple H a w d n:=by
  intro F hF hh
  apply factor_physical hF
  by_contra hn
  obtain⟨i,hi⟩:=h F hF hn
  obtain⟨G,_,hg⟩:=modTest_zero.mp (hh i)
  exact hi G hg
 let T (i:ι):=Image (pin i) (r₀ i) ⧸ shadow H (pin i) (msg i)
   (a-H.totalDegree) (w-Raw.index H) (r₀ i)
 let _:∀i,AddCommGroup (T i):=fun i=>by unfold T;infer_instance
 let _:∀i,Module k (T i):=fun i=>by unfold T;infer_instance
 let V:=physical k a w w d n
 have ht:=simultaneous (V:=physical k a w w d n) (W:=multiple H a w d n) (P:=T) f he
 rw[physical_dim] at ht
 apply h₂.not_ge
 refine ht.trans (Nat.add_le_add ?_ (multiple_dim ..))
 have hsum:(∑i,finrank k (V.map (f i)))+(∑i,(9-μ i))*W≤262144*U:=by
  rw[sum_mul,←sum_add_distrib,←hc,←card_univ,←smul_eq_mul,←sum_const]
  exact sum_le_sum fun i _=>h₁ i
 change (∑i,finrank k (V.map (f i)))≤262144*δ
 have:=Nat.mul_le_mul_right W hcredit
 omega
variable[CharP k 2130706433]
theorem Weighted.fee(h:Weighted H.totalDegree (Raw.index H) a w m e U W δ)
  (hH:Atom R H)(hp:Precision α β H j)(d n:ℕ):
  finrank k ((physical k a w w d n).map
   (modTest H α β (a-H.totalDegree) (w-Raw.index H) (m-e*j)))+(9-j)*W≤U:=by
 obtain⟨t,ht,hb⟩:=h.high
 have hh:=modTest_bound (H:=H) (full_box.mpr ⟨le_rfl,le_rfl⟩)
  h.size h.width hp hb (show m-e*j-j≤t by omega)
  (physical k a w w d n) phys_le
 have hl:=h.localFee j (contact_bound hH hp.divides)
 rw[Nat.succ_mul,←Nat.sub_sub] at hl
 omega
theorem Weighted.pick(h:Weighted H.totalDegree (Raw.index H) a w m e U W δ)
  (hH:Atom R H)(hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hc:Fintype.card ι=262144)(hcredit:244144≤ ∑i,(9-μ i))
  (hg:Gain d (altitude d H) H.totalDegree (Raw.index H) a w m e δ):
  ∃F∈physical k a w w d (limitAt d (altitude d H) m e),
   ¬H∣F∧congruent pin msg (fun i=>m-e*μ i) H F:=
 weighted_pick (r₀:=fun i=>m-e*μ i) hc hcredit h.settle (fun i=>h.fee hH (hp i) _ _) hg
end Aster71.Contact
end
section
namespace Scalar7109.Biv
open Finset
open scoped Classical
variable{a b d e i j l m n u w δ U W:ℕ}
def weightedTest(b u a w m e U W δ:ℕ):=
 decide (b≤a∧u≤w∧w≤a∧w-u≤a-b∧262144*U≤262144*δ+244144*W) &&
  hot (a-b) (w-u) m &&
  Tests.check (fun j=>decide (costFast a w (m-e*j)+(9-j)*W ≤
   U+costFast (a-b) (w-u) (m-(e+1)*j))) (b+u+1)
theorem weighted_sound(h:weightedTest b u a w m e U W δ=true):
  Contact.Weighted b u a w m e U W δ:=by
 simp only[weightedTest,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨hb,hu,hw,ht,hs⟩,hg⟩,hj⟩:=h
 refine⟨hb,hu,hot_sound ht hg,fun j h=> ?_,hs⟩
 rw[cost_fast hw,cost_fast ht]
 exact of_decide_eq_true (Tests.checked hj (Nat.lt_succ_of_le h))
def weightedUsable(b u n j:ℕ):=
 ∃a w m e U W δ,Contact.Weighted b u a w m e U W δ ∧
  Contact.Gain 131071 j b u a w m e δ∧Tests.Below b u (a+b) (w+u) n
theorem weighted_interval(h:weightedTest b u a w m e U W δ=true)
  (ha:allowed 131071 l m e)(hc:Tests.Below b u (a+b) (w+u) n)
  (h₁:endTest 131071 i b u a w m e δ=true)
  (h₂:endTest 131071 l b u a w m e δ=true)
  (hi:i≤j)(hl:j≤l):weightedUsable b u n j:=
 ⟨_,_,_,_,_,_,_,weighted_sound h,interpolate (end_sound h₁) (end_sound h₂) ha hi hl,hc⟩
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem nEw2(hi:1441781≤j)(hl:j≤1459781):
  weightedUsable 11 3 7000000000000000 j:=
 weighted_interval (a:=29354) (w:=16480) (m:=28267) (e:=791)
  (U:=21760214604655788) (W:=391749417119536) (δ:=21395364485281582)
  Kq (by unfold allowed;decide+kernel)
  Kq Kq Kq hi hl
end Scalar7109.Biv
end
section
namespace Scalar7109.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Census
open Scalar7109.Layers Scalar7109.Raw Scalar7109.Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open ProximityPrize.Benchmark Koala73.Protocol
variable{fam:Family}{ρ:K →+* k}{z:K}
variable[CharP k 2130706433][CharP E 2130706433][Infinite E]
 {δ:ℕ}
local notation "jets" => fieldJet E ρ fam
open Aster71.Bevel Aster71.Bevel.Flat
theorem slope_cost(h:Rich fam jets R H n)(g:Source ρ fam R E)
  (hd:Fits fam d)(hm:meter H.totalDegree (Raw.index H) a w j (topSlope H) m e δ=true)
  (hg:advantage H.totalDegree (Raw.index H) a w j (topSlope H) d
    (limitAt d (altitude d H) m e) (altitude d H) δ):
  (n:ℚ)<Layers.slice H.totalDegree (Raw.index H)
   (a+H.totalDegree) (w+Raw.index H):=by
 choose μ hμ using fun i=>precision_exists h.toAtom.native (grid ρ i) (word ρ fam i)
 have ha:Aster71.Raw.Atom R H:=⟨h.prime,h.divides,h.positive⟩
 have ht:∀i,Aster71.Contact.Precision (grid ρ i) (word ρ fam i) H (μ i):=
  fun i=>⟨(hμ i).divides,(hμ i).next⟩
 obtain⟨F,hF,hn,he⟩:=Aster71.Bevel.Flat.separate ha ht IRSProfile.card_index hm hg
 change F∈physical k a w w d (limitAt d (altitude d H) m e) at hF
 obtain⟨table⟩:=g.table
 have hf:F≠0:=fun h=>hn (h ▸ dvd_zero H)
 obtain⟨x,hx⟩:=support_nonempty.mpr hf
 have hp:=(Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
 obtain⟨hb,hh⟩:=(physical_iff hp).mp hF
 apply regular_section h table.toSetup hb hn
 intro z hz h₁ h₂
 obtain⟨s,hc,hs⟩:=chosen ρ fam hz
 exact regular_vanish (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (hd z hz))
  hs hc hμ he h₁ h₂ hh
theorem third_cost{U W:ℕ}(h:Rich fam jets R H n)(g:Source ρ fam R E)
  (hd:Fits fam 131071)(hb:H.totalDegree=11)(hu:Raw.index H=3)
  (hl:altitude 131071 H≤1459781)(hs:14≤topSlope H)
  (hm:Aster71.Contact.Weighted H.totalDegree (Raw.index H) a w m e U W δ)
  (hg:Aster71.Contact.Gain 131071 (altitude 131071 H) H.totalDegree (Raw.index H) a w m e δ):
  (n:ℚ)<Layers.slice H.totalDegree (Raw.index H)
   (a+H.totalDegree) (w+Raw.index H):=by
 choose μ hμ using fun i=>precision_exists h.toAtom.native (grid ρ i) (word ρ fam i)
 have ha:Aster71.Raw.Atom R H:=⟨h.prime,h.divides,h.positive⟩
 have ht:∀i,Aster71.Contact.Precision (grid ρ i) (word ρ fam i) H (μ i):=
  fun i=>⟨(hμ i).divides,(hμ i).next⟩
 have hh:=Four.third_credit (grid_inj ρ) IRSProfile.card_index ht hb hu hl hs
 obtain⟨F,hF,hn,he⟩:=hm.pick ha ht IRSProfile.card_index hh hg
 obtain⟨table⟩:=g.table
 have hf:F≠0:=fun h=>hn (h ▸ dvd_zero H)
 obtain⟨x,hx⟩:=support_nonempty.mpr hf
 have hp:=(Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
 obtain⟨hbox,htall⟩:=(physical_iff hp).mp hF
 apply regular_section h table.toSetup hbox hn
 intro z hz h₁ h₂
 obtain⟨s,hc,hits⟩:=chosen ρ fam hz
 exact regular_vanish (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (hd z hz))
  hits hc hμ he h₁ h₂ htall
set_option maxHeartbeats 4500000 in
theorem third_reject(g:Source ρ fam R E)(h:Rich fam jets R H 7000000000000000)
  (hb:H.totalDegree=11)(hu:Raw.index H=3)(hd:Fits fam 131071):False:=by
 by_cases he:(H.totalDegree+Raw.index H)*178286≤altitude 131071 H
 · have h₁:=(tall_cost h g he (le_refl 131071) hd).le
   rw[hb,hu] at h₁
   exact(Tests.Below.sound (b:=11) (u:=3) (a:=97+11) (w:=40+3)
    (n:=7000000000000000) Kq).not_ge h₁
 have hl:=altitude_degree 131071 h.prime.ne_zero
 by_cases hsmall:altitude 131071 H≤1459781
 · have hs:=slope_range H
   change H.totalDegree≤topSlope H∧topSlope H≤H.totalDegree+Raw.index H at hs
   by_cases hs':14≤topSlope H
   · have hx:Biv.weightedUsable H.totalDegree (Raw.index H) 7000000000000000
       (altitude 131071 H):=by
      rw[hb,hu]
      exact Biv.nEw2 (by omega) hsmall
     obtain⟨a,w,m,e,U,W,δ,hm,hg,hc⟩:=hx
     exact hc.sound.not_ge (third_cost h g hd hb hu hsmall hs' hm hg).le
   have hx:Biv.canCut H.totalDegree (Raw.index H) 131071 (topSlope H) 7000000000000000
     (altitude 131071 H):=by
    rw[hb,hu]
    exact Biv.third_low (by omega) (by omega) (by omega) hsmall
   obtain⟨a,w,y,m,e,δ,hm,hg,hc⟩:=hx
   exact hc.sound.not_ge (slope_cost h g hd hm hg).le
 have hx:=Biv.nCH9 (j:=altitude 131071 H) (by omega) (by omega)
 have hx:Biv.usable 131071 H.totalDegree (Raw.index H) 7000000000000000
   (altitude 131071 H):=by rw[hb,hu];exact hx
 obtain⟨a,w,m,e,δ,hm,hg,hc⟩:=hx
 exact hc.sound.not_ge (grid_cost h g hd hm hg).le
set_option maxHeartbeats 4500000 in
theorem ns9P(h:Rich fam jets R H 7000000000000000)(g:Source ρ fam R E)
  (hd:Fits fam 131071)(hb:H.totalDegree=11)(hu:Raw.index H=4)
  (hs:11≤topSlope H∧topSlope H≤15)
  (hi:1441781≤altitude 131071 H)(hl:altitude 131071 H≤1505000):False:=by
 have hd':pderiv 3 H≠0:=by
  intro hzero
  apply h.full.derivative
  rw[pderiv_map,hzero,map_zero]
 have ht:Aster71.Clipped.endWeight H=1:=by
  have he:=Four.cap_four hu
  have hh:Aster71.Clipped.endWeight H≠0:=by
   rw[Aster71.Clipped.endWeight_eq]
   exact fun hh=>hd' (pderiv_eq_zero_of_degreeOf_eq_zero hh)
  omega
 choose μ hμ using fun i=>precision_exists h.toAtom.native (grid ρ i) (word ρ fam i)
 have ha:Aster71.Raw.Atom R H:=⟨h.prime,h.divides,h.positive⟩
 have hprec:∀i,Aster71.Contact.Precision (grid ρ i) (word ρ fam i) H (μ i):=
  fun i=>⟨(hμ i).divides,(hμ i).next⟩
 have hr:=Four.topPair_cases hu ht
 have ready:=Biv.nn01 hs hr hi hl
 have hcredit:=Four.eleven_credit (grid_inj ρ) IRSProfile.card_index hprec hb hu hl
  (Aster71.DoubleCut.topPair H)
 obtain⟨a,w,zCap,P,y,m,e,U,f,δ,hm,hg,hc⟩:=ready
 refine hc.sound.not_ge (le_of_lt ?_)
 change (7000000000000000:ℚ)<Layers.slice 11 4 (a+11) (w+4)
 rw[←hu,←hb]
 obtain⟨F,hF,hn,he⟩:=Four.separate ha (grid_inj ρ) hprec IRSProfile.card_index hb hu ht rfl rfl hcredit hm hg
 change F∈physical k a w w 131071 (limitAt 131071 (altitude 131071 H) m e) at hF
 obtain⟨table⟩:=g.table
 have hf:F≠0:=fun h=>hn (h ▸ dvd_zero H)
 obtain⟨x,hx⟩:=support_nonempty.mpr hf
 have hp:=(Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
 obtain⟨hb,hh⟩:=(physical_iff hp).mp hF
 apply regular_section h table.toSetup hb hn
 intro z hz h₁ h₂
 obtain⟨s,hc,hs⟩:=chosen ρ fam hz
 exact regular_vanish (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (hd z hz))
  hs hc hμ he h₁ h₂ hh
theorem nB31(g:Source ρ fam R E)(h:Rich fam jets R H 7000000000000000)
  (hb:H.totalDegree=11)(hu:Raw.index H=4)(hd:Fits fam 131071):False:=by
 by_cases he:(H.totalDegree+Raw.index H)*178286≤altitude 131071 H
 · have h₁:=(tall_cost h g he (le_refl 131071) hd).le
   rw[hb,hu] at h₁
   exact(Tests.Below.sound (b:=11) (u:=4) (a:=97+11) (w:=40+4)
    (n:=7000000000000000) Kq).not_ge h₁
 have hl:=altitude_degree 131071 h.prime.ne_zero
 by_cases hsmall:altitude 131071 H≤1505000
 · have hs:=slope_range H
   change H.totalDegree≤topSlope H∧topSlope H≤H.totalDegree+Raw.index H at hs
   exact ns9P h g hd hb hu (by omega) (by omega) hsmall
 have hx:=Biv.nCH8 (j:=altitude 131071 H) (by omega) (by omega)
 have hx:Biv.usable 131071 H.totalDegree (Raw.index H) 7000000000000000
   (altitude 131071 H):=by rw[hb,hu];exact hx
 obtain⟨a,w,m,e,δ,hm,hg,hc⟩:=hx
 exact hc.sound.not_ge (grid_cost h g hd hm hg).le
set_option maxHeartbeats 3500000 in
theorem pair_reject{B:ℕ}(h:Rich fam jets R H 7000000000000000)(g:Source ρ fam R E)
  (hd:Fits fam 131071)(hb:H.totalDegree=B)(hu:Raw.index H=4)
  (hB:5≤B∧B≤10)(hs:B≤topSlope H∧topSlope H≤B+4)
  (hi:131071*B≤altitude 131071 H)
  (hl:altitude 131071 H≤Biv.pairBound B):False:=by
 have hd':pderiv 3 H≠0:=by
  intro hzero
  apply h.full.derivative
  rw[pderiv_map,hzero,map_zero]
 have ht:Aster71.Clipped.endWeight H=1:=by
  have he:=Four.cap_four hu
  have hh:Aster71.Clipped.endWeight H≠0:=by
   rw[Aster71.Clipped.endWeight_eq]
   exact fun hh=>hd' (pderiv_eq_zero_of_degreeOf_eq_zero hh)
  omega
 choose μ hμ using fun i=>precision_exists h.toAtom.native (grid ρ i) (word ρ fam i)
 have ha:Aster71.Raw.Atom R H:=⟨h.prime,h.divides,h.positive⟩
 have hprec:∀i,Aster71.Contact.Precision (grid ρ i) (word ρ fam i) H (μ i):=
  fun i=>⟨(hμ i).divides,(hμ i).next⟩
 have ready:∃rare:Bool,
   Biv.canPair B rare (topSlope H) (Aster71.DoubleCut.topPair H) (altitude 131071 H) ∧
   Four.credit B rare (topSlope H) (Aster71.DoubleCut.topPair H) (altitude 131071 H) ≤
    ∑i,Four.coupon B rare (μ i):=by
  have hr:=Four.topPair_cases hu ht
  by_cases hh:13≤topSlope H
  · have hcases:B=9∨B=10:=by omega
    rcases hcases with rfl | rfl
    · exact⟨false,Biv.nc9m (by omega) hr hi hl,
       Four.nine_peak (grid_inj ρ) IRSProfile.card_index hprec hb hu hh _ _⟩
    exact⟨false,Biv.nc9l (by omega) hr hi hl,
     Four.slope_credit (grid_inj ρ) IRSProfile.card_index hprec hb hu hh _⟩
  by_cases bad:∃x∈H.support,x.degree=9∧3≤x 1+x 2+x 3
  · obtain⟨x,hx,hdeg,hg⟩:=bad
    have hx':Finsupp.weight Aster71.Bevel.slope x≤topSlope H:=
     Finset.le_sup (f:=Finsupp.weight Aster71.Bevel.slope) hx
    rw[Aster71.Bevel.slope_eq,hdeg] at hx'
    have he:Finsupp.weight Aster71.Bevel.slope x=topSlope H:=by
     rw[Aster71.Bevel.slope_eq,hdeg]
     omega
    have hw:x 0≤6:=by rw[Aster71.Contact.deg_eq] at hdeg;omega
    have htotal:x.degree≤H.totalDegree:=le_totalDegree hx
    have hcases:B=9∨B=10:=by omega
    rcases hcases with rfl | rfl
    · exact⟨false,Biv.nc9m (by omega) hr hi hl,
       Four.nine_credit (grid_inj ρ) IRSProfile.card_index hprec hx he hdeg (by omega) _ _⟩
    exact⟨false,Biv.nc9l (by omega) hr hi hl,
     Four.crest_credit (grid_inj ρ) IRSProfile.card_index hprec hx he (.inl ⟨hdeg,hw⟩) _ _ (by omega)⟩
  have hbox:=Scalar7109.Prism.mk_box (hb.le.trans hB.2) hu (by omega) (by
   intro x hx hdeg
   by_contra! h3
   exact bad ⟨x,hx,hdeg,by omega⟩)
  refine⟨true,Biv.weightedCases hB hs (by omega) hr hi hl,?_⟩
  exact Four.level_credit (B:=B) (j:=altitude 131071 H) IRSProfile.card_index
   (Scalar7109.Prism.allowance E ρ hd hbox hu hb hB.2
    (m:=altitude 131071 H-131071*B) (by omega) μ hprec) _ _
 obtain⟨rare,ready,hcredit⟩:=ready
 obtain⟨a,w,zCap,P,y,m,e,U,f,δ,hm,hg,hc⟩:=ready
 refine hc.sound.not_ge (le_of_lt ?_)
 change (7000000000000000:ℚ)<Layers.slice B 4 (a+B) (w+4)
 rw[←hu,←hb]
 obtain⟨F,hF,hn,he⟩:=Four.separate ha (grid_inj ρ) hprec IRSProfile.card_index hb hu ht rfl rfl hcredit hm hg
 change F∈physical k a w w 131071 (limitAt 131071 (altitude 131071 H) m e) at hF
 obtain⟨table⟩:=g.table
 have hf:F≠0:=fun h=>hn (h ▸ dvd_zero H)
 obtain⟨x,hx⟩:=support_nonempty.mpr hf
 have hp:=(Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
 obtain⟨hb,hh⟩:=(physical_iff hp).mp hF
 apply regular_section h table.toSetup hb hn
 intro z hz h₁ h₂
 obtain⟨s,hc,hs⟩:=chosen ρ fam hz
 exact regular_vanish (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (hd z hz))
  hs hc hμ he h₁ h₂ hh
theorem slope5_reject(g:Source ρ fam R E)(h:Rich fam jets R H 7000000000000000)
  (hb:H.totalDegree=5)(hu:Raw.index H=4)(hd:Fits fam 131071):False:=by
 by_cases he:(H.totalDegree+Raw.index H)*178286≤altitude 131071 H
 · have h₁:=(tall_cost h g he (le_refl 131071) hd).le
   rw[hb,hu] at h₁
   exact(Tests.Below.sound (b:=5) (u:=4) (a:=97+5) (w:=40+4)
    (n:=7000000000000000) Kq).not_ge h₁
 have hl:=altitude_degree 131071 h.prime.ne_zero
 by_cases hsmall:altitude 131071 H≤1460000
 · have hs:=slope_range H
   change H.totalDegree≤topSlope H∧topSlope H≤H.totalDegree+Raw.index H at hs
   exact pair_reject h g hd hb hu Dp (by omega) (by omega) hsmall
 have hx:=Biv.remainder5 (j:=altitude 131071 H) (by omega) (by omega)
 have hx:Biv.usable 131071 H.totalDegree (Raw.index H) 7000000000000000
   (altitude 131071 H):=by rw[hb,hu];exact hx
 obtain⟨a,w,m,e,δ,hm,hg,hc⟩:=hx
 exact hc.sound.not_ge (grid_cost h g hd hm hg).le
theorem slope6_reject(g:Source ρ fam R E)(h:Rich fam jets R H 7000000000000000)
  (hb:H.totalDegree=6)(hu:Raw.index H=4)(hd:Fits fam 131071):False:=by
 by_cases he:(H.totalDegree+Raw.index H)*178286≤altitude 131071 H
 · have h₁:=(tall_cost h g he (le_refl 131071) hd).le
   rw[hb,hu] at h₁
   exact(Tests.Below.sound (b:=6) (u:=4) (a:=97+6) (w:=40+4)
    (n:=7000000000000000) Kq).not_ge h₁
 have hl:=altitude_degree 131071 h.prime.ne_zero
 by_cases hsmall:altitude 131071 H≤1460000
 · have hs:=slope_range H
   change H.totalDegree≤topSlope H∧topSlope H≤H.totalDegree+Raw.index H at hs
   exact pair_reject h g hd hb hu Dp (by omega) (by omega) hsmall
 have hx:=Biv.remainder6 (j:=altitude 131071 H) (by omega) (by omega)
 have hx:Biv.usable 131071 H.totalDegree (Raw.index H) 7000000000000000
   (altitude 131071 H):=by rw[hb,hu];exact hx
 obtain⟨a,w,m,e,δ,hm,hg,hc⟩:=hx
 exact hc.sound.not_ge (grid_cost h g hd hm hg).le
theorem slope7_reject(g:Source ρ fam R E)(h:Rich fam jets R H 7000000000000000)
  (hb:H.totalDegree=7)(hu:Raw.index H=4)(hd:Fits fam 131071):False:=by
 by_cases he:(H.totalDegree+Raw.index H)*178286≤altitude 131071 H
 · have h₁:=(tall_cost h g he (le_refl 131071) hd).le
   rw[hb,hu] at h₁
   exact(Tests.Below.sound (b:=7) (u:=4) (a:=97+7) (w:=40+4)
    (n:=7000000000000000) Kq).not_ge h₁
 have hl:=altitude_degree 131071 h.prime.ne_zero
 by_cases hsmall:altitude 131071 H≤1460000
 · have hs:=slope_range H
   change H.totalDegree≤topSlope H∧topSlope H≤H.totalDegree+Raw.index H at hs
   exact pair_reject h g hd hb hu Dp (by omega) (by omega) hsmall
 have hx:=Biv.remainder7 (j:=altitude 131071 H) (by omega) (by omega)
 have hx:Biv.usable 131071 H.totalDegree (Raw.index H) 7000000000000000
   (altitude 131071 H):=by rw[hb,hu];exact hx
 obtain⟨a,w,m,e,δ,hm,hg,hc⟩:=hx
 exact hc.sound.not_ge (grid_cost h g hd hm hg).le
theorem slope8_reject(g:Source ρ fam R E)(h:Rich fam jets R H 7000000000000000)
  (hb:H.totalDegree=8)(hu:Raw.index H=4)(hd:Fits fam 131071):False:=by
 by_cases he:(H.totalDegree+Raw.index H)*178286≤altitude 131071 H
 · have h₁:=(tall_cost h g he (le_refl 131071) hd).le
   rw[hb,hu] at h₁
   exact(Tests.Below.sound (b:=8) (u:=4) (a:=97+8) (w:=40+4)
    (n:=7000000000000000) Kq).not_ge h₁
 have hl:=altitude_degree 131071 h.prime.ne_zero
 by_cases hsmall:altitude 131071 H≤1500000
 · have hs:=slope_range H
   change H.totalDegree≤topSlope H∧topSlope H≤H.totalDegree+Raw.index H at hs
   exact pair_reject h g hd hb hu Dp (by omega) (by omega) hsmall
 have hx:=Biv.remainder8 (j:=altitude 131071 H) (by omega) (by omega)
 have hx:Biv.usable 131071 H.totalDegree (Raw.index H) 7000000000000000
   (altitude 131071 H):=by rw[hb,hu];exact hx
 obtain⟨a,w,m,e,δ,hm,hg,hc⟩:=hx
 exact hc.sound.not_ge (grid_cost h g hd hm hg).le
theorem slope9_reject(g:Source ρ fam R E)(h:Rich fam jets R H 7000000000000000)
  (hb:H.totalDegree=9)(hu:Raw.index H=4)(hd:Fits fam 131071):False:=by
 by_cases he:(H.totalDegree+Raw.index H)*178286≤altitude 131071 H
 · have h₁:=(tall_cost h g he (le_refl 131071) hd).le
   rw[hb,hu] at h₁
   exact(Tests.Below.sound (b:=9) (u:=4) (a:=97+9) (w:=40+4)
    (n:=7000000000000000) Kq).not_ge h₁
 have hl:=altitude_degree 131071 h.prime.ne_zero
 by_cases hsmall:altitude 131071 H≤1460000
 · have hs:=slope_range H
   change H.totalDegree≤topSlope H∧topSlope H≤H.totalDegree+Raw.index H at hs
   exact pair_reject h g hd hb hu Dp (by omega) (by omega) hsmall
 have hx:=Biv.remainder9 (j:=altitude 131071 H) (by omega) (by omega)
 have hx:Biv.usable 131071 H.totalDegree (Raw.index H) 7000000000000000
   (altitude 131071 H):=by rw[hb,hu];exact hx
 obtain⟨a,w,m,e,δ,hm,hg,hc⟩:=hx
 exact hc.sound.not_ge (grid_cost h g hd hm hg).le
theorem slope_reject(g:Source ρ fam R E)(h:Rich fam jets R H 7000000000000000)
  (hb:H.totalDegree=10)(hu:Raw.index H=4)(hd:Fits fam 131071):False:=by
 by_cases he:(H.totalDegree+Raw.index H)*178286≤altitude 131071 H
 · have h₁:=(tall_cost h g he (le_refl 131071) hd).le
   rw[hb,hu] at h₁
   exact(Tests.Below.sound (b:=10) (u:=4) (a:=97+10) (w:=40+4)
    (n:=7000000000000000) Kq).not_ge h₁
 have hl:=altitude_degree 131071 h.prime.ne_zero
 by_cases hsmall:altitude 131071 H≤1465000
 · have hs:=slope_range H
   change H.totalDegree≤topSlope H∧topSlope H≤H.totalDegree+Raw.index H at hs
   exact pair_reject h g hd hb hu Dp (by omega) (by omega) hsmall
 have hx:=Biv.nw6n (j:=altitude 131071 H) (by omega) (by omega)
 have hx:Biv.usable 131071 H.totalDegree (Raw.index H) 7000000000000000
   (altitude 131071 H):=by rw[hb,hu];exact hx
 obtain⟨a,w,m,e,δ,hm,hg,hc⟩:=hx
 exact hc.sound.not_ge (grid_cost h g hd hm hg).le
end Scalar7109.Contact
end
end
noncomputable section
namespace Scalar7109
open Koala73.Protocol
open Scalar7109.Layers Scalar7109.Contact
open scoped Classical
set_option maxHeartbeats 1500000 in
theorem scalar_false(fam:Family)(hcount:10000000000000000=fam.labels.card)
  (hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤131071):False:=by
 let k:=AlgebraicClosure K
 let ρ:=algebraMap K k
 let E:=FractionRing (Polynomial k)
 let _:CharP k 2130706433:=charP_of_injective_ringHom ρ.injective 2130706433
 let _:CharP E 2130706433:=
  charP_of_injective_ringHom (lifted E (F:=k)).injective 2130706433
 let _:Infinite E:=Infinite.of_injective (algebraMap (Polynomial k) E)
  (IsFractionRing.injective ..)
 obtain⟨F,hF,ha⟩:=Contact.new_seed (E:=E) ρ fam hcount hdeg
 obtain⟨g⟩:=Contact.realized (E:=E) Biv.sources ρ fam hdeg
 refine Raw.scalar_exclusion hF g Tests.complete ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 · intro H h hb hu
   exact Contact.slope_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h hb hu (fun _ hz=>hdeg hz)
 · intro H h hb hu
   exact Contact.nB31 (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h hb hu (fun _ hz=>hdeg hz)
 · intro H h hb hu
   refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz=>hdeg hz)
   rw[hb,hu]
   exact Biv.terminal5
 · intro H h hb hu
   refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz=>hdeg hz)
   rw[hb,hu]
   exact Biv.terminal6
 · intro H h hb hu
   refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz=>hdeg hz)
   rw[hb,hu]
   exact Biv.nCI0
 · intro H h hb hu
   refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz=>hdeg hz)
   rw[hb,hu]
   exact Biv.terminal7
 · intro H h hb hu
   refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz=>hdeg hz)
   rw[hb,hu]
   exact Biv.terminal2
 · intro H h hb hu
   refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz=>hdeg hz)
   rw[hb,hu]
   exact Biv.terminal3
 · intro H h hb hu
   refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz=>hdeg hz)
   rw[hb,hu]
   exact Biv.terminal4
 · intro H h hb hu
   exact Contact.third_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h hb hu (fun _ hz=>hdeg hz)
 · intro H h hb hu
   refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz=>hdeg hz)
   rw[hb,hu]
   exact Biv.nCI1
 · intro H h hb hu
   refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz=>hdeg hz)
   rw[hb,hu]
   exact Biv.nCI3
 · intro H h hb hu
   refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz=>hdeg hz)
   rw[hb,hu]
   exact Biv.nCI4
 · intro H h hb hu
   refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz=>hdeg hz)
   rw[hb,hu]
   exact Biv.nCI5
 · intro H h hb hu
   refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz=>hdeg hz)
   rw[hb,hu]
   exact Biv.nCI6
 · intro H h hb hu
   refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz=>hdeg hz)
   rw[hb,hu]
   exact Biv.nCI2
 · intro H h hb hu
   refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz=>hdeg hz)
   rw[hb,hu]
   exact Biv.terminal8
 · intro H h hb hu
   exact Contact.slope6_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h hb hu (fun _ hz=>hdeg hz)
 · intro H h hb hu
   exact Contact.slope7_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h hb hu (fun _ hz=>hdeg hz)
 · intro H h hb hu
   exact Contact.slope8_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h hb hu (fun _ hz=>hdeg hz)
 · intro H h hb hu
   exact Contact.slope9_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h hb hu (fun _ hz=>hdeg hz)
 · intro H h hb hu
   exact Contact.slope5_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h hb hu (fun _ hz=>hdeg hz)
end Scalar7109
end
section
namespace Koala7101.Protocol
open Polynomial ProximityPrize.Benchmark FrobeniusLocator
noncomputable section
private theorem small_deg{f:Polynomial K}(hf:f.degree<(P1.k:WithBot ℕ)):
  f.natDegree≤131071:=by
 by_cases hz:f=0
 · simp[hz]
 have a:f.natDegree<131072:=(natDegree_lt_iff_degree_lt hz).mpr hf
 omega
theorem separating_point(s:Finset (Polynomial K))
  (hs:s.card≤countBudget+1)
  (hd:∀f∈s,f.degree<(P1.k:WithBot ℕ)):
  ∃z:K,(∀i:I,P1.node i≠z)∧Set.InjOn (fun f=>eval z f) (s:Set (Polynomial K)):=by
 classical
 let bad (p:Polynomial K×Polynomial K):=(p.1-p.2).roots.toFinset
 let collision:=(s ×ˢ s).biUnion bad
 let nodes:Finset K:=Finset.univ.image P1.node
 have hcol:collision.card≤ s.card*s.card*131071:=by
  rw[←Finset.card_product]
  refine Finset.card_biUnion_le_card_mul _ _ _ ?_
  intro p hp
  obtain⟨hu,hv⟩:=Finset.mem_product.mp hp
  exact(Multiset.toFinset_card_le _).trans ((card_roots' _).trans
   ((natDegree_sub_le _ _).trans (max_le (small_deg (hd _ hu)) (small_deg (hd _ hv)))))
 have hnodes:nodes.card≤262144:=
  Finset.card_image_le.trans (le_of_eq (Finset.card_univ.trans IRSProfile.card_index))
 have hsmall:(collision ∪ nodes).card<(Finset.univ:Finset K).card:=by
  rw[Finset.card_univ,Sol1.C64.native_field_card]
  exact lt_of_le_of_lt ((Finset.card_union_le _ _).trans
   (Nat.add_le_add (hcol.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hs hs))) hnodes))
   Kq
 obtain⟨z,_,hz⟩:=Finset.exists_mem_notMem_of_card_lt_card hsmall
 refine⟨z,fun i hi=>hz (Finset.mem_union.mpr (Or.inr
  (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩))), ?_⟩
 intro f hf g hg hfg
 by_contra hne
 apply hz
 refine Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr
  ⟨(f,g),Finset.mem_product.mpr ⟨hf,hg⟩, ?_⟩))
 change z∈(f-g).roots.toFinset
 rw[Multiset.mem_toFinset,mem_roots (sub_ne_zero.mpr hne),IsRoot.def,eval_sub]
 exact sub_eq_zero.mpr hfg
end
end Koala7101.Protocol
end
noncomputable section
namespace Koala7101.Protocol
open Polynomial ProximityPrize.Benchmark FrobeniusLocator Koala73.Slices.Orbit
open scoped Classical
abbrev mereScalarCap:ℕ:=9999999999999999
theorem scalar_list:CJ0.ScalarList A mereScalarCap:=by
 intro w
 have hfin:(CJ0.close A w).Finite:=
  (ReedSolomon.closePolynomialSet_finite_and_ncard_mul_choose_le CJ0.node w
   (show CJ0.k≤A by decide)).1
 refine⟨hfin, ?_⟩
 by_contra! h
 obtain⟨s,ss,hs⟩:=Finset.exists_subset_card_eq
  (show mereScalarCap+1≤hfin.toFinset.card by
   rw[←Set.ncard_eq_toFinset_card _ hfin];exact h)
 have hs':∀f∈s,f∈CJ0.close A w:=fun f hf=>hfin.mem_toFinset.mp (ss hf)
 obtain⟨z,_,hi⟩:=separating_point s (by rw[hs];decide) (fun f hf=>(hs' _ hf).1)
 let t:=s.image (eval z)
 have ht:t.card=mereScalarCap+1:=(Finset.card_image_of_injOn hi).trans hs
 have hu:∀x∈t, ∃f∈s,eval z f=x:=fun _ hx=>Finset.mem_image.mp hx
 choose! g hg he using hu
 have hn:Set.InjOn g (t:Set K):=by
  intro x hx y hy heq
  rw[←he x hx,←he y hy,heq]
 have hd:∀x∈t,(g x).natDegree≤131071:=by
  intro x hx
  by_cases hz:g x=0
  · simp[hz]
  exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hz).mpr (hs' _ (hg _ hx)).1:
   (g x).natDegree<131072)
 have hm:∀x∈t,178286≤(marks w (g x)).card:=
  fun x hx=>(hs' _ (hg x hx)).2
 let fam:Aster71.Family:=⟨w,g,t,by rw[ht];decide,hm,
  fun {x} hx=>(hd x hx).trans Dp,hn⟩
 exact Scalar7109.scalar_false fam ht.symm (fun {x} hx=>hd x hx)
end Koala7101.Protocol
end
end
