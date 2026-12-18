import ProximityPrize.SubmissionBinaryLower.JPole53
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 6100
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open B6444Field
open Polynomial
open scoped Classical BigOperators
noncomputable section
namespace Affine53
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {D:ℕ} {p:F[X]}
/- A polynomial left inverse for a family of linearized systems. The unknown
  slope can be any element of the ambient field. -/
section
variable (η:BF64 →+* F)
private def evalList (a:F) : List BF64 → F
 | [] => 0
 | b::bs => η b+a*evalList a bs
private def probe (a:F) (P:F[X]) : List (List BF64) → F
 | [] => 0
 | v::vs => readVec η 0 v P + a*probe a P vs
private theorem addProbe (a:F) (p q:F[X]) (W:List (List BF64)):
  probe η a (p+q) W=probe η a p W+probe η a q W:=by
 induction W with
 | nil => simp [probe]
 | cons v vs ih => rw [probe,probe,probe,ih,read_add];ring
private theorem scaleProbe (a c:F) (p:F[X]) (W:List (List BF64)):
  probe η a (C c*p) W=c*probe η a p W:=by
 induction W with
 | nil => simp [probe]
 | cons v vs ih => rw [probe,probe,ih,read_scale];ring
private theorem zeroProbe (a:F) (W:List (List BF64)):probe η a 0 W=0:=by
 induction W with
 | nil=>rfl
 | cons v vs ih=>rw [probe,ih,read_zero,mul_zero,add_zero]
private theorem pad (a:F) (xs:List BF64) (n:ℕ):
  evalList η a (List.replicate n 0 ++ xs)=a^n*evalList η a xs:=by
 induction n with
 | zero=>simp
 | succ n ih=>rw [List.replicate_succ,List.cons_append,evalList,ih,map_zero,zero_add,
   pow_succ',mul_assoc]
private theorem nils (a:F) (n:ℕ):evalList η a (List.replicate n 0)=0:=by
 simpa [evalList] using pad η a [] n
private theorem tailPad (a:F) (xs:List BF64) (n:ℕ):
  evalList η a (xs ++ List.replicate n 0)=evalList η a xs:=by
 induction xs with
 | nil=>exact nils η a n
 | cons c cs ih=>rw [List.cons_append,evalList,evalList,ih]
private theorem readMonomial (n:ℕ) (v:List BF64) (i:ℕ):
  readVec η n v (Polynomial.X^(2^(n+i)))=η (atIndex v i):=by
 induction v generalizing n i with
 | nil =>simp [readVec,atIndex]
 | cons c cs ih =>
  rw [readVec]
  cases i with
  | zero=>
   have h:readVec η (n+1) cs (Polynomial.X^(2^(n+0)))=0:=by
    rw [←read_zero η (n+1) cs]
    apply read_agree
    intro j lo hi
    have hlt:=Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) (show n+0<j by omega)
    rw [coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt (by rw [natDegree_X_pow];exact hlt)
   rw [h]
   simp [coeff_X_pow,atIndex]
  | succ i=>
   have hlt:=Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) (show n<n+i.succ by omega)
   have z:(Polynomial.X^(2^(n+i.succ)):F[X]).coeff (2^n)=0:=by
    simp [coeff_X_pow,hlt.ne,hlt.ne']
   rw [z,show n+i.succ=n+1+i by omega,ih,mul_zero,zero_add]
   simp [atIndex]
private theorem readSmall (q:F[X]) (dq:q.natDegree≤1) (v:List BF64) (i:ℕ):
  readVec η 0 v (q^(2^i))=η (atIndex v i)*q.coeff 1^(2^i):=by
 have e:q=C (q.coeff 1)*Polynomial.X+C (q.coeff 0):=by
  ext n
  rcases n with _|(_|n)
  ·simp
  ·simp
  simp [coeff_eq_zero_of_natDegree_lt (show q.natDegree<n+2 by omega)]
 have eq:q^(2^i)=C (q.coeff 1^(2^i))*Polynomial.X^(2^i)+C (q.coeff 0^(2^i)):=by
  calc
   _=(C (q.coeff 1)*Polynomial.X+C (q.coeff 0))^(2^i):=congrArg (·^(2^i)) e
   _=_:=by rw [add_pow_char_pow _ _ 2,mul_pow,map_pow,map_pow]
 have z:readVec η 0 v (C (q.coeff 0^(2^i)))=0:=by
  rw [←read_zero η 0 v]
  apply read_agree
  intro j _ _
  rw [coeff_zero]
  exact coeff_eq_zero_of_natDegree_lt (by rw [natDegree_C];positivity)
 have m:=readMonomial η 0 v i
 rw [zero_add] at m
 rw [eq,read_add,z,add_zero,read_scale,m,mul_comm]
private theorem readLarge (q:F[X]) (v:List BF64) (hv:v.length≤10) (i:ℕ):
  readVec η 0 v ((q^1024)^(2^i))=0:=by
 rw [←read_zero η 0 v]
 apply read_agree
 intro j lo hi
 have sw:(q^1024)^(2^i)=(q^(2^i))^(2^10):=by
  rw [←pow_mul,←pow_mul,Nat.mul_comm 1024];rfl
 rw [sw,coeff_zero]
 by_contra ne
 obtain ⟨r,hr,_⟩:=support_pow _ _ _ ne
 have lt:2^j<1024:=Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) (show j<10 by omega)
 have jp:0<2^j:=by positivity
 omega
private def dots (xs:List BF64) (W:List (List BF64)):= W.map (fun w=>dot 0 w xs)
private def colAt (i:ℕ) (W:List (List BF64)):=W.map (fun w=>atIndex w i)
private theorem smallEq (xs:List BF64) (q:F[X]) (dq:q.natDegree≤1) (W:List (List BF64))
  (i:ℕ):
  probe η (q.coeff 1) ((linear η xs+q)^(2^i)) W=
   evalList η (q.coeff 1) (dots (shift i xs) W)+
   q.coeff 1^(2^i)*evalList η (q.coeff 1) (colAt i W):=by
 induction W with
 | nil=> simp [probe,dots,colAt,evalList]
 | cons v vs ih=>
  rw [probe,ih]
  rw [add_pow_char_pow _ _ 2,read_add,readSmall η q dq,linear_shift,read_linear]
  simp only [dots,colAt,List.map_cons,evalList]
  ring
private theorem bigEq (xs:List BF64) (q:F[X]) (W:List (List BF64))
  (hw:∀ v∈W,v.length≤10) (i:ℕ):
  probe η (q.coeff 1) ((linear η xs+q^1024)^(2^i)) W=
   evalList η (q.coeff 1) (dots (shift i xs) W):=by
 induction W with
 | nil=>rfl
 | cons v vs ih=>
  rw [probe,ih (fun w hw'=>hw w (List.mem_cons_of_mem _ hw'))]
  rw [add_pow_char_pow _ _ 2,read_add,readLarge η q v (hw v (by simp)),linear_shift,read_linear]
  simp only [dots,List.map_cons,evalList,add_zero]
private def rows53:List (List BF64):=[
 [elt 7852310324287767303,elt 12043033739808493414,elt 13898959391313960207,elt 18416358893595638146,elt 11544011874792588364,elt 59019743937208713,elt 11669158112206699635,elt 17170850781187490610,elt 4260039850308597650,elt 2273440932794921194],
 [elt 12809802532536753683,elt 14200256694516101475,elt 12088813723617929954,elt 4395430522454156795,elt 13144750429006808333,elt 11087918111507534743,elt 6603981690816543452,elt 1230053824257328319,elt 14928671519750605493,elt 5998509531781232682],
 [elt 4174512203876641287,elt 2670241986482520211,elt 6394558868806601607,elt 5575644476514954382,elt 10230169768148598160,elt 16996264567126723909,elt 17133322641791615967,elt 5540711440036504784,elt 1245652119952361108,elt 9736378755208436663],
 [elt 7489309848904844024,elt 3568539310928925015,elt 10199204269786050096,elt 15462115881211422915,elt 13231666417223406852,elt 6825554199908322997,elt 5805624741696412743,elt 3789006315779369784,elt 2167907597364648053,elt 1729804171660132006],
 [elt 6948114270587743150,elt 15619533187678934267,elt 11965680917278920265,elt 5830479357383235582,elt 14258112750154676643,elt 10854856566238149735,elt 9885777110315339224,elt 16439565343570166589,elt 9812857238987017063,elt 18432687384143184206],
 [elt 8213219846566774027,elt 7733771167249986985,elt 17695286616235290315,elt 8182275281656945113,elt 14953231026539125904,elt 9254880741371652214,elt 9967896582630509462,elt 386579827148633768,elt 11363925866896967330,elt 10185847359731333579],
 [elt 10097962291555285129,elt 10621880356652581322,elt 2555641293379026806,elt 17600562697615441844,elt 14625770927326893172,elt 16461358727259719834,elt 12404273569416560748,elt 15041881266711751145,elt 48311890091932344,elt 1562147481139871528],
 [elt 17385961396133968254,elt 15190743184684187467,elt 11108818593965609896,0,elt 1383735384963366171,elt 3924305084943599314,elt 18158711411843953613,elt 11907094243259122696,elt 1079284009326482043,elt 15346994102084241805],
 [elt 6532027512494136786,elt 1516108659375710074,elt 487029059734666724,0,elt 1414781947753114213,elt 14336053744402514235,elt 17788572264766919276,elt 3361365554603524443,elt 14172997017752974288,elt 1933721844246596899],
 [elt 11194692672116782605,elt 9893105727812834799,elt 13553353376837607540,0,elt 1138704473370592881,elt 3066589391388227753,elt 17664432802596700599,elt 7389143686894835129,elt 17672276509961842893,elt 3421018778438319926],
 [elt 2310456222143986840,elt 10387152523753965565,elt 12697070341335273298,0,elt 4634381481075176855,elt 12952655649265962378,elt 715927362394855389,elt 8508209003587301166,elt 118197690338894010,elt 8933247140300179549],
 [elt 9803582698581779103,elt 16770007419684964699,0,0,elt 18318851733260060389,elt 7637948630968474987,elt 3439600518675167799,elt 11984076132348228416,elt 4937381632821835895,elt 9451754375678500205],
 [elt 8076712459857552035,elt 7442446022851430830,0,0,elt 17862513330509848944,elt 13282317699397725198,elt 4052661889097744557,elt 13621287641152619231,elt 4074597817227694349,elt 4408209947236770578],
 [elt 15000416682222935482,0,0,0,elt 15438734335470696139,elt 17490560110432210440,elt 25495502292095396,elt 3396494044571773600,elt 14702741013577514740,elt 2067830609603275891],
 [0,0,0,0,elt 4309576613974974766,elt 3754466516474568368,elt 6416773050869248817,elt 4023863500749034682,elt 16739288079887470568,elt 15169304151678704309]]
private theorem lengths53:∀ v∈rows53,v.length≤10:=by decide +kernel
private def fixed0:List BF64:=[elt 15106501456131604877,elt 16495366075478174036,elt 6968005807143142718,elt 6599959795977431681,elt 6318006798845402184,elt 9920348466408400594,elt 12386826283731707369,elt 2627256842609167987,elt 16505615542411941983,elt 2605943247650469149]
private theorem shift0eq:shift 0 low8=fixed0:=by decide +kernel
private theorem check0:dots fixed0 rows53=List.replicate 15 0:=by decide +kernel
private def fixed1:List BF64:=[0,elt 9158326827523393227,elt 6482736654892209697,elt 15876300802673912100,elt 13381561737605908189,elt 16992344487832168176,elt 9497451841950448962,elt 13830569347276752923,elt 2927571725181025902,elt 6465835359994121592,elt 3017810787958839846]
private theorem shift1eq:shift 1 low8=fixed1:=by decide +kernel
private theorem check1:dots fixed1 rows53=List.replicate 15 0:=by decide +kernel
private def fixed2:List BF64:=[0,0,elt 13853645106257191410,elt 17908870440224204909,elt 2969542794763813517,elt 11875116620339056907,elt 789391445589156737,elt 15286385353061923909,elt 13060815038639359912,elt 7752938063327597967,elt 16851890254278694235,elt 7964994287021530980]
private theorem shift2eq:shift 2 low8=fixed2:=by decide +kernel
private theorem check2:dots fixed2 rows53=List.replicate 15 0:=by decide +kernel
private def fixed3:List BF64:=[0,0,0,elt 8090118790907838002,elt 4959244458758202839,elt 8853641157121574737,elt 12242529151800618435,elt 1728827783438920413,elt 4512669367666593824,elt 13240499667915595434,elt 14980625566574664329,elt 6907510793186970840,elt 11195828344439769511]
private theorem shift3eq:shift 3 low8=fixed3:=by decide +kernel
private theorem check3:dots fixed3 rows53=List.replicate 15 0:=by decide +kernel
private def fixed4:List BF64:=[0,0,0,0,elt 15421980679815327348,elt 11593156244546491913,elt 15127147055285575873,elt 13514467798652784003,elt 6616145302695307258,elt 7303409578921105435,elt 16394756586811552425,elt 8574937998528191147,elt 12399655958283915419,elt 11089811789098746696]
private theorem shift4eq:shift 4 low8=fixed4:=by decide +kernel
private theorem check4:dots fixed4 rows53=1 :: List.replicate 14 0:=by decide +kernel
private def fixed5:List BF64:=[elt 1462363865569063631,elt 13441323501902239633,elt 2322049297448366215,elt 7356811269969866638,elt 495541006127658561,elt 7549703835726118081,elt 7048459002220392391,elt 17888673349677367955,elt 7210186885956321138,elt 6279147176467313812,elt 18061388202325500989,elt 1]
private theorem shift5eq:shift 0 high8=fixed5:=by decide +kernel
private theorem check5:dots fixed5 rows53 ++ List.replicate (2^0) 0=
  List.replicate (2^0) 0 ++ colAt 0 rows53:=by decide +kernel
private def fixed6:List BF64:=[0,elt 1996493105157908309,elt 17414174628332667191,elt 3175425424908977877,elt 15607252919758498888,elt 1556635814323292854,elt 14975067897373785197,elt 14708047315811519506,elt 42203700401925416,elt 11358436996113392820,elt 17277542053276244951,elt 1584895018686421264,elt 1]
private theorem shift6eq:shift 1 high8=fixed6:=by decide +kernel
private theorem check6:dots fixed6 rows53 ++ List.replicate (2^1) 0=
  List.replicate (2^1) 0 ++ colAt 1 rows53:=by decide +kernel
private def fixed7:List BF64:=[0,0,elt 6408802207450598605,elt 1394355242559128147,elt 3108625154537852106,elt 4073375863315135197,elt 6610380169721169096,elt 7445710693482303179,elt 7143937695300394226,elt 4990726079222186732,elt 11060270376076309754,elt 1950452029663107071,elt 840203972272512263,elt 1]
private theorem shift7eq:shift 2 high8=fixed7:=by decide +kernel
private theorem check7:dots fixed7 rows53 ++ List.replicate (2^2) 0=
  List.replicate (2^2) 0 ++ colAt 2 rows53:=by decide +kernel
private def fixed8:List BF64:=[0,0,0,elt 12520946048692256141,elt 6499741950313146293,elt 3163616784797158899,elt 8108592117424070881,elt 16764069514853605424,elt 15602645750351760181,elt 10193398186043413672,elt 11578650651619446560,elt 11082109901165224450,elt 644677884509234062,elt 4824954489184847634,elt 1]
private theorem shift8eq:shift 3 high8=fixed8:=by decide +kernel
private theorem check8:dots fixed8 rows53 ++ List.replicate (2^3) 0=
  List.replicate (2^3) 0 ++ colAt 3 rows53:=by decide +kernel
end
section
variable (η:BF64 →+* F)
private theorem onLow (q:F[X]) (i:ℕ) (hi:i≤4):
  probe η (q.coeff 1) ((linear η low8+q^1024)^(2^i)) rows53=
   if i=4 then 1 else 0:=by
 rw [bigEq η low8 q rows53 lengths53]
 interval_cases i
 ·rw [shift0eq,check0,nils];rfl
 ·rw [shift1eq,check1,nils];rfl
 ·rw [shift2eq,check2,nils];rfl
 ·rw [shift3eq,check3,nils];rfl
 ·rw [shift4eq,check4,evalList,nils,mul_zero,add_zero,map_one];rfl
private theorem onHigh (q:F[X]) (dq:q.natDegree≤1) (i:ℕ) (hi:i≤3):
  probe η (q.coeff 1) ((linear η high8+q)^(2^i)) rows53=0:=by
 have h:dots (shift i high8) rows53 ++ List.replicate (2^i) 0=
   List.replicate (2^i) 0 ++ colAt i rows53:=by
  interval_cases i
  ·rw [shift5eq];exact check5
  ·rw [shift6eq];exact check6
  ·rw [shift7eq];exact check7
  ·rw [shift8eq];exact check8
 have e:=congrArg (evalList η (q.coeff 1)) h
 rw [tailPad,pad] at e
 rw [smallEq η high8 q dq,e,CharTwo.add_self_eq_zero]
private def chain (u v:F[X]) (a b c d e f g h i:F) :=
 C a*u^(2^0)+C b*u^(2^1)+C c*u^(2^2)+C d*u^(2^3)+C e*u^(2^4)+
  C f*v^(2^0)+C g*v^(2^1)+C h*v^(2^2)+C i*v^(2^3)
private theorem terminus {u v:F[X]} (du:u.natDegree≤1024) (dv:v.natDegree=2048)
  (a b c d f g h i:F) (eq:chain u v a b c d 0 f g h i=0):i=0:=by
 have su (j:ℕ) (le:j≤3) : (u^(2^j)).coeff 16384=0:=by
  apply coeff_eq_zero_of_natDegree_lt
  rw [natDegree_pow]
  interval_cases j <;> omega
 have sv (j:ℕ) (le:j≤2) : (v^(2^j)).coeff 16384=0:=by
  apply coeff_eq_zero_of_natDegree_lt
  rw [natDegree_pow,dv]
  interval_cases j <;> decide
 have vn:v≠0:=by intro z;rw [z,natDegree_zero] at dv;omega
 have live:(v^(2^3)).coeff 16384≠0:=by
  rw [show 16384=(v^(2^3)).natDegree by rw [natDegree_pow,dv];decide]
  exact leadingCoeff_ne_zero.mpr (pow_ne_zero _ vn)
 have e:=congrArg (fun p:F[X]=>p.coeff 16384) eq
 simp only [chain,coeff_add,coeff_C_mul,coeff_zero,su 0 (by decide),su 1 (by decide),
  su 2 (by decide),su 3 (by decide),sv 0 (by decide),sv 1 (by decide),sv 2 (by decide),
  mul_zero,zero_mul,zero_add] at e
 exact (mul_eq_zero.mp e).resolve_right live
private theorem independent (q:F[X]) (dq:q.natDegree≤1)
  (du:(linear η low8+q^1024).natDegree≤1024)
  (dv:(linear η high8+q).natDegree=2048)
  (w:Fin 5 ⊕ Fin 4→ F) (ne:w≠0):
  (∑ i,C (w i)*orbit 4 3 (linear η low8+q^1024) (linear η high8+q) i)≠0:=by
 let u:=linear η low8+q^1024
 let v:=linear η high8+q
 have step (a b c d e f g h i:F) (eq:chain u v a b c d e f g h i=0):
   e=0 ∧ i=0 ∧ chain u v 0 (a^2) (b^2) (c^2) (d^2) 0 (f^2) (g^2) (h^2)=0:=by
  have z:=congrArg (fun p:F[X]=>probe η (q.coeff 1) p rows53) eq
  have ez:e=0:=by
   simp only [chain,addProbe,scaleProbe,zeroProbe,u,v,
    onLow η q 0 (by decide),onLow η q 1 (by decide),onLow η q 2 (by decide),
    onLow η q 3 (by decide),onLow η q 4 (by decide),onHigh η q dq 0 (by decide),
    onHigh η q dq 1 (by decide),onHigh η q dq 2 (by decide),onHigh η q dq 3 (by decide)] at z
   simpa using z
  subst e
  have iz:=terminus du dv a b c d f g h i eq
  subst i
  refine ⟨rfl,rfl,?_⟩
  have es:=congrArg (fun p:F[X]=>p^2) eq
  simp only [chain,map_zero,zero_mul,zero_add,add_zero,add_pow_char _ _ 2,mul_pow,
   ←map_pow,←pow_mul,zero_pow (by decide:(2:ℕ)≠0)] at es ⊢
  exact es
 intro eq
 have rel:chain u v (w (.inl 0)) (w (.inl 1)) (w (.inl 2)) (w (.inl 3)) (w (.inl 4))
   (w (.inr 0)) (w (.inr 1)) (w (.inr 2)) (w (.inr 3))=0:=by
  simpa [chain,u,v,Fintype.sum_sum_type,Fin.sum_univ_succ,orbit,add_assoc] using eq
 obtain ⟨a4,b3,r1⟩:=step _ _ _ _ _ _ _ _ _ rel
 obtain ⟨a3,b2,r2⟩:=step _ _ _ _ _ _ _ _ _ r1
 obtain ⟨a2,b1,r3⟩:=step _ _ _ _ _ _ _ _ _ r2
 obtain ⟨a1,b0,r4⟩:=step _ _ _ _ _ _ _ _ _ r3
 obtain ⟨a0,_,_⟩:=step _ _ _ _ _ _ _ _ _ r4
 simp only [sq_eq_zero_iff] at a0 a1 a2 a3 b0 b1 b2
 apply ne
 funext i
 rcases i with i|i
 ·fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4
 fin_cases i <;> first | exact b0 | exact b1 | exact b2 | exact b3
theorem rank81sharp (f:Frame S 1024 2048 (linear η high8) (linear η low8) p)
  (e0:S.e.natDegree=0) (dp:p.natDegree≤1):Cut S 64:=by
 obtain ⟨q,dq,dv,du,zv,zu⟩:=normalize f e0
 let u:=linear η low8+q^1024
 let v:=linear η high8+q
 have up:u.natDegree≤1024:=by
  have h:S.U.natDegree=max (1024*S.e.natDegree+512) (1024*p.natDegree):=f.top
  unfold u;omega
 have vp:v.natDegree=2048:=by rw [show v.natDegree=S.J.natDegree from dv,f.jd,e0,zero_add]
 apply sparse_cut S (orbit 4 3 u v) 6 8
 ·rintro (i|i)
  ·exact ((sparse_linear η low8).add ((sparse_small (dq.trans (dp.trans (by decide)))).twist 10)).twist _
  ·exact ((sparse_linear η high8).add (sparse_small (dq.trans (dp.trans (by decide))))).twist _
 ·rintro (i|i)
  ·change (u^(2^i.val)).natDegree≤_
   rw [natDegree_pow]
   exact (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide:0<(2:ℕ)) (show i.val≤4 by omega)) up).trans (by decide)
  change (v^(2^i.val)).natDegree≤_
  rw [natDegree_pow,vp]
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide:0<(2:ℕ)) (show i.val≤3 by omega))).trans (by decide)
 ·rintro (i|i) R _ _ σ x y nil hJ hU he
  ·rw [orbit,map_pow,show eval₂RingHom σ (x+y) u=0 from zu R σ x y nil hJ hU he,
    zero_pow (by positivity)]
  ·rw [orbit,map_pow,show eval₂RingHom σ (x+y) v=0 from zv R σ x y nil hJ hU he,
    zero_pow (by positivity)]
 ·exact independent η q (dq.trans dp) up vp
 ·simp
end
end Affine53
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
