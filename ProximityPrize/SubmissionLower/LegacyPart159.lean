-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart148
import ProximityPrize.SubmissionLower.LegacyPart154
import ProximityPrize.SubmissionLower.LegacyPart156
import ProximityPrize.SubmissionLower.LegacyPart157
import ProximityPrize.SubmissionLower.LegacyPart158
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace mfr
set_option autoImplicit true
noncomputable section
open K1 a6C lER mfq
private theorem mgx(i j:Fin 4):
  Function.Commute (mfJ i) (mfJ j):=by
 intro Q
 by_cases hij:i=j
 · subst j
   rfl
 apply MvPolynomial.ext
 intro d
 simp only[mfJ,MvPolynomial.coeff_pderiv,Finsupp.add_apply,Finsupp.single_apply,
  ite_eq_right hij,ite_eq_right (Ne.symm hij),add_zero]
 rw[add_right_comm d (Finsupp.single i 1) (Finsupp.single j 1)]
 ring
private theorem mm8{q:hEX}{P:Jet}{k:ℕ}
  {y v:lE9}(hyv:lEX q y v)(hk:k<p)
  (h:∀a b:ℕ,a+b<k→lF7 1 b (lF7 0 a P)∈q.asIdeal):
  mfo.mfl (RingHom.ker (mfo.mfZ y v)) P k:=by
 let T:=dHs.toJet
 let g:=mfo.mfZ y v
 have iter0 (r:ℕ) (Q:Jet):(mfJ 0)^[r] (T Q) =
   r.factorial•T (lF7 0 r Q):=mgT 0 r Q
 have iter1 (r:ℕ) (Q:Jet):(mfJ 1)^[r] (T Q) =
   r.factorial•T (lF7 1 r Q):=mgT 1 r Q
 have scale (i:Fin 4) (n r:ℕ) (Q:dHs.dJB):
   (mfJ i)^[r] (n•Q)=n•(mfJ i)^[r] Q:=by
  have hcomm:Function.Commute (mfJ i) (fun A:dHs.dJB=>n•A):=
   fun A=>map_nsmul (MvPolynomial.pderiv (R:=FX) i) n A
  exact(hcomm.iterate_left r) Q
 intro a b hab
 have hforward:T (lF7 1 b (lF7 0 a P))∈RingHom.ker g:=by
  change lF7 1 b (lF7 0 a P)∈(RingHom.ker g).comap T
  rw[mgQ hyv]
  exact h a b hab
 have hcomm:=((mgx 0 1).iterate_iterate a b) (T P)
 change (mfJ 0)^[a] ((mfJ 1)^[b] (T P)) =
  (mfJ 1)^[b] ((mfJ 0)^[a] (T P)) at hcomm
 have hleft:(mfJ 0)^[a] ((mfJ 1)^[b] (T P)) =
   b.factorial•a.factorial•T (lF7 0 a (lF7 1 b P)):=by
  rw[iter1,scale,iter0]
 have hright:(mfJ 1)^[b] ((mfJ 0)^[a] (T P)) =
   a.factorial•b.factorial•T (lF7 1 b (lF7 0 a P)):=by
  rw[iter0,scale,iter1]
 have he:=congrArg g (hleft.symm.trans (hcomm.trans hright))
 simp only[map_nsmul,RingHom.mem_ker.mp hforward,nsmul_zero] at he
 let:CharP lE9 p:=
  charP_of_injective_ringHom (algebraMap K lE9).injective p
 have hp:=CharP.char_is_prime_of_two_le K p (by decide)
 have hfac (n:ℕ) (hn:n<p):(n.factorial:lE9)≠0:=by
  intro hz
  exact(not_le_of_gt hn)
   (hp.dvd_factorial.mp ((CharP.cast_eq_zero_iff lE9 p _).mp hz))
 simp only[nsmul_eq_mul] at he
 exact RingHom.mem_ker.mpr
  ((mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (hfac b (by omega)))).resolve_left
   (hfac a (by omega)))
theorem proof:lNR.c1:=by
 intro q P k hq hk hP y v hyv
 let I:=RingHom.ker (mfo.mfZ y v)
 have hjet:mfo.mfk P y v k:=
  mfq.proof I (mgg hq hyv) P k hk (mm8 hyv hk hP) y v rfl
 exact mle (lFs P) y v k hjet
end
end mfr
section
section Merged_PortHighFinish
set_option autoImplicit true
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 900000
namespace mlU.Bridge
noncomputable section
open Polynomial
open P0 (p)
open a6C (lEB Shape Jet Equation Seeds FX lF7)
open dHs (dJB toJet lEH lFP lFO lFp dIt)
open lEQ (Active dual)
open lER (hEX Parent lE9 SeedField JetField lEL lEN lF5 lF6 lFB lFv dZZ lE2)
open mfo (mfZ mfY)
open mh6 (mia toJet_equiv)
open mfp (mfS dYC lTu mgM mge)
open mfr (mgP toJet_C toJet_y toJet_v toJet_seed mga mfW mf0 mf2 mf1 mgK)
def mnh(I:Ideal dJB)(hI:I.IsPrime):hEX:=
 ⟨I.comap toJet,hI.comap _⟩
private theorem mmZ(a b:lE9):
  (mfY a b).comp (toJet.comp lFv) =
   lF6.comp mga.symm.toRingHom:=by
 have hV:((mfY a b).comp (toJet.comp lFv)) (Polynomial.X (R:=(Polynomial FX))) =
   (lF6.comp mga.symm.toRingHom) Polynomial.X:=by
  simp[lFv,mf1,toJet_v,mfY,lF6,dIt]
 apply Polynomial.ringHom_ext' _ hV
 have hY:(((mfY a b).comp (toJet.comp lFv)).comp C)
   (Polynomial.X (R:=FX)) =
   ((lF6.comp mga.symm.toRingHom).comp C) Polynomial.X:=by
  simp[lFv,mf2,toJet_y,mfY,lF6,dIt]
 apply Polynomial.ringHom_ext' _ hY
 ext x
 simp[lFv,mf0,toJet_C,mfY,mgK]
private theorem mni{I:Ideal dJB}(hI:I.IsPrime)(hh:I.height=2):
  (mnh I hI).asIdeal.height=2:=by
 change (I.comap toJet).height=2
 rw[toJet_equiv]
 exact(mia.symm.height_comap I).trans hh
private theorem mnf{I:Ideal dJB}(hI:Active I):
  ∃y v,lER.lEX (mnh I hI.prime) y v ∧
   IsSeparable SeedField y∧IsSeparable SeedField v:=by
 obtain⟨f,hf,hsep⟩:= @mfS lFP _ dYC I hI.prime
  hI.lGa hI.lGc.1 hI.lGc.2
 refine⟨f (MvPolynomial.X 0),f (MvPolynomial.X 1), ?_,hsep _,hsep _⟩
 unfold lER.lEX
 rw[←mgP, ←RingHom.comap_ker,mgM,hf]
 rfl
private theorem mm0{I:Ideal dJB}(hI:I.IsPrime)
  (a b:lE9)(hjker:RingHom.ker (mfY a b)=I)
  (ha:IsSeparable SeedField a)(hb:IsSeparable SeedField b):
  ∃g:Jet →+* lEL,
   g.comp lFv=lFB∧RingHom.ker g=(mnh I hI).asIdeal ∧
   ∀i:Fin 2,IsSeparable JetField (g (C (C (MvPolynomial.X i)))):=by
 let e:=mfW.symm
 let top:JetField →+* lEL:=algebraMap JetField lEL
 let:Algebra SeedField lEL:=(top.comp e.toRingHom).toAlgebra
 let l:lE9 →ₐ[SeedField] lEL:=
  IsAlgClosed.lift (R:=SeedField) (S:=lE9) (M:=lEL)
 let F:=l.toRingHom.comp ((mfY a b).comp toJet)
 have hscalar (x:SeedField):
   l (algebraMap SeedField lE9 x)=algebraMap JetField lEL (e x):=by
  exact l.commutes x
 refine⟨F, ?_, ?_, ?_⟩
 · apply RingHom.ext
   intro x
   change l ((mfY a b).comp (toJet.comp lFv) x)=_
   rw[mmZ,RingHom.comp_apply]
   change l (algebraMap SeedField lE9 (algebraMap Seeds SeedField
    (mga.symm x)))=_
   rw[hscalar]
   change top (e (algebraMap Seeds SeedField (mga.symm x))) =
    top (algebraMap lEN JetField x)
   apply congrArg top
   apply mfW.injective
   rw[RingEquiv.apply_symm_apply]
   exact(IsFractionRing.ringEquivOfRingEquiv_algebraMap (A:=lEN)
    (K:=JetField) (B:=Seeds) (L:=SeedField) mga.symm x).symm
 · change RingHom.ker (l.toRingHom.comp ((mfY a b).comp toJet))=_
   rw[RingHom.ker_comp_of_injective _ l.injective, ←RingHom.comap_ker,hjker]
   rfl
 · have hs (x:lE9) (hx:IsSeparable SeedField x):IsSeparable JetField (l x):=by
    have hx':(minpoly SeedField x).Separable:=hx
    apply(hx'.map (f:=e.toRingHom)).of_dvd
    apply minpoly.dvd
    rw[aeval_def,Polynomial.eval₂_map]
    change (minpoly SeedField x).eval₂ (algebraMap SeedField lEL) (l x)=0
    rw[←aeval_def,aeval_algHom_apply l,minpoly.aeval,map_zero]
   intro i
   fin_cases i
   · change IsSeparable JetField (l ((mfY a b) (toJet (C (C (MvPolynomial.X 0))))))
     rw[toJet_seed]
     simpa[mfY] using hs a ha
   · change IsSeparable JetField (l ((mfY a b) (toJet (C (C (MvPolynomial.X 1))))))
     rw[toJet_seed]
     simpa[mfY] using hs b hb
theorem mm6{I:Ideal dJB}(hI:Active I)(hh:I.height=2)(hj:dual I):
  Parent (mnh I hI.prime):=by
 obtain⟨g,hg,hsep⟩:= @mfS lFO _ lTu I hI.prime hI.lFE hj hI.lFF
 have hker:RingHom.ker (mfY (g (MvPolynomial.X 0)) (g (MvPolynomial.X 1)))=I:=by
  rw[mge,hg]
 exact⟨mni hI.prime hh,mnf hI,
  mm0 hI.prime _ _ hker (hsep _) (hsep _)⟩
end
end mlU.Bridge
end
namespace mlU.Bridge
section
private theorem mmo:lQj.c1:=
 ma7.proof
private theorem mmq:lQk.c1:=
 lY0.proof
private theorem mmr:lQk.c2:=
 lQl.proof
private theorem mms:lQk.c3:=
 lQm.proof
private theorem mmp:lQj.c2:=
 lQk.dIQ mmq mmr mms
private theorem mmt:lQj.c3:=
 lY1.proof
private theorem mmu:lQj.c4:=
 lQn.proof
private theorem mmv:lQj.c5:=
 lQo.proof
theorem ml1:lNu.c2:=
 lQj.dIQ mmo mmp mmt mmu mmv
private theorem mmw:lQp.c1:=
 lQq.proof
private theorem mmA:lQp.c2:=
 lQr.proof
private theorem mmG:lY3.c1:=
 mh7.proof
private theorem mmH:lY3.c2:=
 miy.proof
private theorem mmI:lY3.c3:=
 mh8.proof
private theorem mmJ:lY3.c4:=
 mjE.proof
private theorem mmF:lY2.c1:=
 lY3.dIQ mmG mmH mmI mmJ
private theorem mmK:lY2.c2:=
 lY4.proof
private theorem mmE:lQp.c3:=
 lY2.dIQ mmF mmK
theorem ml0:lNu.c3:=
 lQp.dIQ mmw mmA mmE
private theorem mmL:lQs.c1:=
 kW8.proof
private theorem mmM:lQs.c2:=
 lQt.proof
private theorem mmN:lQs.c3:=
 lQu.proof
private theorem mmP:lQv.c1:=
 lQw.proof
private theorem mmQ:lQv.c2:=
 lQx.proof
private theorem mmR:lQv.c3:=
 lQy.proof
private theorem mmS:lQv.c4:=
 lY5.proof
private theorem mmT:lQv.c5:=
 lQz.proof
private theorem mmU:lQv.c6:=
 kW9.proof
private theorem mmW:lQA.c1:=
 lQB.proof
private theorem mmX:lQA.c2:=
 lQC.proof
private theorem mmV:lQv.c7:=
 lQA.dIQ mmW mmX
private theorem mmY:lQv.c8:=
 mdv.proof
private theorem mmO:lQs.c4:=
 lQv.dIQ
  mmP mmQ mmR mmS mmT mmU mmV mmY
theorem mlZ:lNu.c4:=
 lQs.dIQ mmL mmM mmN mmO
end
section
private theorem ml3:ma9.c1:=
 mba.proof
private theorem ml4:ma9.c2:=
 mbb.proof
theorem ml2:dHu.c1:=
 ma9.dIQ ml3 ml4
private theorem ml6:dHv.c1:=
 mlL.proof
private theorem ml7:dHv.c2:=
 mlM.proof
theorem ml5:dHu.c2:=
 dHv.dIQ ml6 ml7
private theorem ml9:dJP.c1:=
 l8y.proof
private theorem mmb:l8z.c1:=
 l8A.proof
private theorem mmc:l8z.c2:=
 l8B.proof
private theorem mma:dJP.c2:=
 l8z.dIQ mmb mmc
private theorem mme:dHw.c1:=
 l8C.proof
private theorem mmf:dHw.c2:=
 mfm.proof
private theorem mmg:dHw.c3:=
 dHx.proof
private theorem mmd:dJP.c3:=
 dHw.dIQ mme mmf mmg
theorem ml8:dHu.c3:=
 dJP.dIQ ml9 mma mmd
private theorem mmi:dHy.c1:=
 dHz.proof
private theorem mmj:dHy.c2:=
 dHA.proof
private theorem mmk:dHy.c3:=
 dHB.proof
theorem mmh:dHu.c4:=
 dHy.dIQ mmi mmj mmk
private theorem mmm:dJQ.c1:=
 mfn.proof
private theorem mmn:dJQ.c2:=
 dJR.proof
theorem mml:dHu.c5:=
 dJQ.dIQ mmm mmn
private theorem mmx:mlO.c1:=
 mlP.proof
private theorem mmy:mlO.c2:=
 mlQ.proof
private theorem mmz:mlN.c1:=
 mlO.dIQ mmx mmy
private theorem mmB:mlR.c1:=
 mlS.proof
private theorem mmC:mlR.c2:=
 mlT.proof
private theorem mmD:mlN.c2:=
 mlR.dIQ mmB mmC
theorem mnb:dHt.c3:=
 mlN.dIQ mmz mmD
end
end mlU.Bridge
section
set_option backward.isDefEq.respectTransparency false
section
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 1200000
namespace mlV
noncomputable section
open P0 (K p)
open a6C dHs lEQ lNL lES Polynomial
open lER (lFa lF9 lFH lFJ lFK lFI lF0)
open scoped BigOperators Classical
open lNN (lOF lOG)
open miZ (mjc)
theorem mnc:lNL.c4:=
 lNO.dIQ lNP.proof mer.proof mes.proof
theorem mnd:lNL.c6:=
 ma4.dIQ ma5.proof ma6.proof
private theorem height_le{I:Ideal dJB}(hI:I.IsPrime)
  (hdim:ringKrullDim (CoordinateRing I)=2):I.height≤2:=by
 let x:PrimeSpectrum dJB:=⟨I,hI⟩
 have hc:Order.coheight x=2:=by
  rw[ringKrullDim_quotient] at hdim
  change Order.krullDim (Set.Ici x)=2 at hdim
  rw[←Order.coheight_eq_krullDim_Ici] at hdim
  exact WithBot.coe_injective hdim
 have hd:ringKrullDim dJB=4:=by simp[ringKrullDim_eq_zero_of_field]
 have hh:(↑(Order.height x+Order.coheight x):WithBot ℕ∞)≤ringKrullDim dJB:=by
  rw[ringKrullDim,Order.krullDim_eq_iSup_height_add_coheight_of_nonempty]
  exact WithBot.coe_le_coe.mpr (le_iSup (fun y:PrimeSpectrum dJB=>
   Order.height y+Order.coheight y) x)
 rw[hc, ←x.height_eq_orderHeight,hd] at hh
 have hh':I.height+2≤(2:ℕ∞)+2:=WithBot.coe_le_coe.mp hh
 exact(ENat.add_le_add_iff_right (by simp:(2:ℕ∞)≠ ⊤)).mp hh'
theorem mlY{P Q:Jet}{I:Ideal dJB}(hp:lE3 P Q)
  (hI:I.IsPrime)(hdim:ringKrullDim (CoordinateRing I)=2)
  (hP:toJet P∈I)(hQ:toJet Q∈I):I.height=2:=by
 let J:=I.comap lNN.lOF.toRingHom
 let:J.IsPrime:=hI.comap _
 have hP':P∈J:=by change lNN.lOF P∈I;rwa[lOG]
 have hQ':Q∈J:=by change lNN.lOF Q∈I;rwa[lOG]
 exact le_antisymm (height_le hI hdim)
  ((lNN.lOF.height_comap I) ▸ mjc hp J hP' hQ')
theorem mm3(f:Equation)(hi:Irreducible f)(hd:0<f.natDegree)
  (hp:f.natDegree<p):
  ∃S:Finset (Ideal dJB),
   (∀I∈S,I.IsPrime∧ringKrullDim (CoordinateRing I)=2∧I.height=2 ∧
    lNI I∧toJet (C f)∈I) ∧
   ajh S (lO9 (lFV f) f.natDegree) ∧
   ∀z R,lFe f z R=0→ ∃I∈S,lEV I z R:=by
 obtain⟨g,a,hclear,hproper,hfCaps,hgCaps⟩:=l1N.proof f hi hd hp
 obtain⟨S,hS,hcover⟩:=lNN.proof _ _ hproper
 obtain⟨hfinite,hfits⟩:=mnc _ _ hproper
  ⟨0,f.natDegree,0,lFV f⟩ ⟨0,f.natDegree,1,lFV f⟩
  (Nat.zero_le _) hd hfCaps hgCaps S hS
 refine⟨S, ?_, ?_, ?_⟩
 · intro I hI
   obtain⟨hprime,hdim,hrow,hcut⟩:=hS I hI
   exact⟨hprime,hdim,mlY hproper hprime hdim hrow hcut,hfinite I hI,hrow⟩
 · intro k
   have h:=hfits k
   fin_cases k<;>simpa[lPm,lO9,two_mul,Nat.add_mul] using h
 · intro z R hz
   exact hcover z R (by simpa[gbv,lFe] using hz) (lNR.lN3 hclear hz)
end
end mlV
end
section
set_option maxHeartbeats 800000
namespace mlW
noncomputable section
open a6C dHs lEQ lNt Polynomial
open mh6 (mfR mih mib toJet_equiv mia)
structure mlX{P Q:Jet} {s t:Shape} (A:lEI P s) (B:lEI Q t) where
 agv:Equation
 left:Jet
 right:Jet
 mm4:agv≠0
 left_ne:left≠0
 right_ne:right≠0
 mm2:P=lFw A.equation*(C agv*left)
 mna:Q=lFw B.equation*(C agv*right)
 mm7:IsRelPrime (toJet left) (toJet right)
 mdd:a8L agv≤ s.U
 mm5:agv.natDegree≤ s.B
 mm1:lE5 left (lND s (a8L agv) agv.natDegree)
 mm9:lE5 right (lND t (a8L agv) agv.natDegree)
theorem mng{P Q:Jet}{s t:Shape}(A:lEI P s)(B:lEI Q t)
  (hP:P≠0)(hQ:Q≠0)(hPs:lE5 P s)(hQs:lE5 Q t)
  (hno:lER.lET P Q):Nonempty (mlX A B):=by
 let:UniqueFactorizationMonoid Seeds:=MvPolynomial.uniqueFactorizationMonoid (Fin 2)
 let:UniqueFactorizationMonoid Equation:=Polynomial.uniqueFactorizationMonoid (D:=Seeds)
 let:UniqueFactorizationMonoid Jet:=Polynomial.uniqueFactorizationMonoid (D:=Equation)
 let gcdJet:GCDMonoid Jet:=UniqueFactorizationMonoid.toGCDMonoid Jet
 let D:Jet:=gcdJet.gcd A.residual B.residual
 obtain⟨L,R,hL,hR,hrel⟩:= @extract_gcd Jet _ gcdJet A.residual B.residual
 change A.residual=D*L at hL
 change B.residual=D*R at hR
 have hF:P=lFw A.equation*(D*L):=
  A.factorization.trans (congrArg (lFw A.equation * ·) hL)
 have hG:Q=lFw B.equation*(D*R):=
  B.factorization.trans (congrArg (lFw B.equation * ·) hR)
 have hFL:=right_ne_zero_of_mul (hF ▸ hP)
 have hGR:=right_ne_zero_of_mul (hG ▸ hQ)
 have hDne:=left_ne_zero_of_mul hFL
 have hDdeg:D.natDegree=0:=by
  apply mih
  intro F hIrr hfd
  by_contra hpos
  have hleft:=hfd.trans (gcdJet.gcd_dvd_left A.residual B.residual)
  have hright:=hfd.trans (gcdJet.gcd_dvd_right A.residual B.residual)
  obtain⟨G,hG⟩:=hno F hIrr (mib A hleft)
   (mib B hright) (Nat.pos_of_ne_zero hpos)
  exact A.lGf G (hG ▸ hIrr) (hG ▸ hleft)
 let H:=D.coeff 0
 have hD:D=C H:=eq_C_of_natDegree_eq_zero hDdeg
 have hH:H≠0:=fun hz=>hDne (by rw[hD,hz,map_zero])
 rw[hD] at hF hG
 obtain⟨hFu,hFb,hLc⟩:=mfR hP hH hPs hF
 obtain⟨_,_,hRc⟩:=mfR hQ hH hQs hG
 have hprime:IsRelPrime (toJet L) (toJet R):=by
  have hr:=(@gcd_isUnit_iff_isRelPrime Jet _ gcdJet L R).mp hrel
  rw[toJet_equiv]
  intro E hEL hER
  have h1:mia E∣L:=by
   simpa using map_dvd mia.toRingHom hEL
  have h2:mia E∣R:=by
   simpa using map_dvd mia.toRingHom hER
  simpa using (hr h1 h2).map mia.symm.toRingHom
 exact⟨⟨H,L,R,hH,right_ne_zero_of_mul hFL,right_ne_zero_of_mul hGR,
  hF,hG,hprime,hFu,hFb,hLc,hRc⟩⟩
end
end mlW
end
end
end Merged_PortHighFinish
end
