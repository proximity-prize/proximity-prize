import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500
namespace ProximityPrize.SubmissionBinaryLower.ubQ
lemma lhu (o g a h yy m k P Q Di R T th ep pb pa N zz e2 wp Z v zd:ℤ)
  (h0:(a>=0))
  (h1:(h ≥ -1))
  (h2:((a+h)=((2*o)+yy)))
  (h3:(th=(o+(2*g))))
  (h4:(m>=0))
  (h5:(m<=(2*th)))
  (h6:(ep=((m+1)/2)))
  (h7:(k>=((2*ep)-2)))
  (h8:(Di<=((max 0 ((2*m)-th))+2)))
  (h9:((yy=0)\/(yy=1)))
  (rR:((zz=0)\/(zz=1)))
  (lW:(zd>=0))
  (qG:(o=((2*e2)+zz)))
  (DW:(Q=(e2+(2*N))))
  (BO:(pb=(((max 0 (th-ep-h-1))+1)/2)))
  (Gh:(pa=(((max 0 (th-ep-a))+1)/2)))
  (Cl:((ep>(th-m))->((th-m-1-a)=(2*R))))
  (mD:(Q>=((o+g)-a-R-pa)))
  (lO:(wp>=0))
  (sU:(P=(e2+(2*wp))))
  (tV:(P>=(g-1-R-pb)))
  (lJ:(v=(max (a+3) (max ((4*m)+3) (((2*m)+a+2)-h)))))
  (BT:((4*T)>=(-(v+1))))
  (My:((Z>0)->((Z<=(max (-(zd+R)) (-(N+T))))/\((4*Z)<=(max (v-(4*zd)) (-(zz+(4*T))))))))
  :(((2*Di)+(2*Z))<=((4*k)+P+e2+14)):=by
 by_cases e:(ep>(th-m))
 ·have p:=Cl e
  clear Cl
  by_cases U:(Z>0)
  ·obtain⟨j,d⟩:=My U
   clear My
   by_cases wI:(0<=((2*m)-th))
   ·rw[max_eq_right wI] at h8
    by_cases G:(0<=(th-ep-h-1))
    ·rw[max_eq_right G] at BO
     by_cases L:(0<=(th-ep-a))
     ·rw[max_eq_right L] at Gh
      by_cases wJ:(((4*m)+3)<=(((2*m)+a+2)-h))
      ·rw[max_eq_right wJ] at lJ
       clear*-wJ L e h1 h0
       omega
      ·rw[max_eq_left (le_of_not_ge wJ)] at lJ
       by_cases wK:((a+3)<=((4*m)+3))
       ·rw[max_eq_right wK] at lJ
        by_cases xH:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right xH] at j
         clear*-j p BT lJ tV mD Gh BO DW h8 h7 h6 h5 h3 h1 h0
         omega
        ·rw[max_eq_left (le_of_not_ge xH)] at j
         clear*-L j U p tV BO qG lW rR h8 h7 h6 h3 h1 h0
         omega
       ·rw[max_eq_left (le_of_not_ge wK)] at lJ
        clear*-wK L G e h1
        omega
     ·rw[max_eq_left (le_of_not_ge L)] at Gh
      by_cases V:(((4*m)+3)<=(((2*m)+a+2)-h))
      ·rw[max_eq_right V] at lJ
       by_cases wL:((a+3)<=(((2*m)+a+2)-h))
       ·rw[max_eq_right wL] at lJ
        by_cases W:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right W] at j
         by_cases wM:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wM] at d
          clear*-d p e BT lJ tV BO qG h8 h7 h6 h5 h3 h1
          omega
         ·rw[max_eq_left (le_of_not_ge wM)] at d
          clear*-W d p e BT lJ tV mD Gh BO DW h8 h7 h6 h5 h3 h1
          omega
        ·rw[max_eq_left (le_of_not_ge W)] at j
         by_cases wN:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wN] at d
          clear*-d p e BT lJ tV BO qG h8 h7 h6 h5 h3 h1
          omega
         ·rw[max_eq_left (le_of_not_ge wN)] at d
          clear*-d p e lJ tV BO qG lW rR h8 h7 h6 h5 h3 h1
          omega
       ·rw[max_eq_left (le_of_not_ge wL)] at lJ
        clear*-wL G e h1
        omega
      ·rw[max_eq_left (le_of_not_ge V)] at lJ
       by_cases X:((a+3)<=((4*m)+3))
       ·rw[max_eq_right X] at lJ
        by_cases wO:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right wO] at j
         clear*-j p BT lJ tV mD Gh BO DW h8 h7 h6 h5 h3 h1
         omega
        ·rw[max_eq_left (le_of_not_ge wO)] at j
         clear*-V j p tV BO qG lW rR h8 h7 h6 h5 h3
         omega
       ·rw[max_eq_left (le_of_not_ge X)] at lJ
        clear*-X V G e h1
        omega
    ·rw[max_eq_left (le_of_not_ge G)] at BO
     by_cases B:(0<=(th-ep-a))
     ·rw[max_eq_right B] at Gh
      by_cases Y:(((4*m)+3)<=(((2*m)+a+2)-h))
      ·rw[max_eq_right Y] at lJ
       clear*-Y B e h1 h0
       omega
      ·rw[max_eq_left (le_of_not_ge Y)] at lJ
       by_cases i:((a+3)<=((4*m)+3))
       ·rw[max_eq_right i] at lJ
        by_cases wP:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right wP] at j
         clear*-j p BT lJ tV mD Gh BO DW h8 h7 h6 h5 h3 h0
         omega
        ·rw[max_eq_left (le_of_not_ge wP)] at j
         clear*-B j U p tV BO qG lW rR h8 h7 h6 h3 h0
         omega
       ·rw[max_eq_left (le_of_not_ge i)] at lJ
        clear*-i B e h0
        omega
     ·rw[max_eq_left (le_of_not_ge B)] at Gh
      by_cases F:(((4*m)+3)<=(((2*m)+a+2)-h))
      ·rw[max_eq_right F] at lJ
       by_cases wQ:((a+3)<=(((2*m)+a+2)-h))
       ·rw[max_eq_right wQ] at lJ
        by_cases wa:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right wa] at j
         by_cases wR:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wR] at d
          clear*-d p e BT lJ tV BO qG h8 h7 h6 h5 h3 h1
          omega
         ·rw[max_eq_left (le_of_not_ge wR)] at d
          clear*-wa G d p e BT lJ tV mD Gh BO DW h8 h7 h6 h5 h3
          omega
        ·rw[max_eq_left (le_of_not_ge wa)] at j
         by_cases wS:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wS] at d
          clear*-d p e BT lJ tV BO qG h8 h7 h6 h5 h3 h1
          omega
         ·rw[max_eq_left (le_of_not_ge wS)] at d
          clear*-G d p e lJ tV BO qG lW rR h8 h7 h6 h5 h3
          omega
       ·rw[max_eq_left (le_of_not_ge wQ)] at lJ
        by_cases wb:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right wb] at j
         by_cases wT:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wT] at d
          clear*-d p e BT lJ tV BO qG h8 h7 h6 h5 h3
          omega
         ·rw[max_eq_left (le_of_not_ge wT)] at d
          clear*-wb d p e BT lJ tV mD Gh BO DW h8 h7 h6 h5 h3
          omega
        ·rw[max_eq_left (le_of_not_ge wb)] at j
         by_cases wU:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wU] at d
          clear*-d p e BT lJ tV BO qG h8 h7 h6 h5 h3
          omega
         ·rw[max_eq_left (le_of_not_ge wU)] at d
          clear*-d p e lJ tV BO qG lW rR h8 h7 h6 h5 h3
          omega
      ·rw[max_eq_left (le_of_not_ge F)] at lJ
       by_cases wV:((a+3)<=((4*m)+3))
       ·rw[max_eq_right wV] at lJ
        by_cases wW:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right wW] at j
         clear*-j p BT lJ tV mD Gh BO DW h8 h7 h6 h5 h3
         omega
        ·rw[max_eq_left (le_of_not_ge wW)] at j
         by_cases wc:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wc] at d
          clear*-wc B d j p BT lJ tV BO qG h8 h7 h6 h5 h3
          omega
         ·rw[max_eq_left (le_of_not_ge wc)] at d
          clear*-d j e lJ tV BO qG lW rR h8 h7 h6 h5 h3
          omega
       ·rw[max_eq_left (le_of_not_ge wV)] at lJ
        by_cases wX:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right wX] at j
         clear*-F j p e BT lJ sU lO mD Gh DW qG rR h9 h8 h7 h6 h5 h3 h2
         omega
        ·rw[max_eq_left (le_of_not_ge wX)] at j
         by_cases wY:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wY] at d
          clear*-d p e BT lJ tV BO qG h8 h7 h6 h5 h3
          omega
         ·rw[max_eq_left (le_of_not_ge wY)] at d
          clear*-d p e lJ tV BO qG lW rR h8 h7 h6 h5 h3
          omega
   ·rw[max_eq_left (le_of_not_ge wI)] at h8
    clear*-wI e h6 h5
    omega
  ·clear My
   by_cases wd:(0<=((2*m)-th))
   ·rw[max_eq_right wd] at h8
    clear*-U e sU lO qG rR h9 h8 h7 h6 h5 h2 h1 h0
    omega
   ·rw[max_eq_left (le_of_not_ge wd)] at h8
    clear*-wd e h6 h5
    omega
 ·clear Cl
  by_cases l:(Z>0)
  ·obtain⟨c,b⟩:=My l
   clear My
   by_cases f:(0<=((2*m)-th))
   ·rw[max_eq_right f] at h8
    by_cases q:(0<=(th-ep-h-1))
    ·rw[max_eq_right q] at BO
     by_cases y:(0<=(th-ep-a))
     ·rw[max_eq_right y] at Gh
      by_cases H:(((4*m)+3)<=(((2*m)+a+2)-h))
      ·rw[max_eq_right H] at lJ
       clear*-H y f h9 h6 h3 h2 h1 h0
       omega
      ·rw[max_eq_left (le_of_not_ge H)] at lJ
       by_cases we:((a+3)<=((4*m)+3))
       ·rw[max_eq_right we] at lJ
        by_cases wZ:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right wZ] at c
         by_cases w0:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right w0] at b
          clear*-f b e BT lJ sU lO qG rR h9 h8 h7 h6 h2 h1 h0
          omega
         ·rw[max_eq_left (le_of_not_ge w0)] at b
          clear*-f b e lJ sU lO qG lW rR h9 h8 h7 h6 h2 h1 h0
          omega
        ·rw[max_eq_left (le_of_not_ge wZ)] at c
         by_cases w1:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right w1] at b
          clear*-b c l e BT lJ tV BO qG lW h8 h7 h6 h5 h3 h1
          omega
         ·rw[max_eq_left (le_of_not_ge w1)] at b
          clear*-H q b c lJ tV BO qG lW rR h8 h7 h6 h3 h1 h0
          omega
       ·rw[max_eq_left (le_of_not_ge we)] at lJ
        clear*-we H q f h6 h0
        omega
     ·rw[max_eq_left (le_of_not_ge y)] at Gh
      by_cases C:(((4*m)+3)<=(((2*m)+a+2)-h))
      ·rw[max_eq_right C] at lJ
       by_cases wf:((a+3)<=(((2*m)+a+2)-h))
       ·rw[max_eq_right wf] at lJ
        by_cases w2:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right w2] at c
         by_cases w3:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right w3] at b
          clear*-b BT lJ sU lO qG rR h9 h8 h7 h6 h5 h2 h1
          omega
         ·rw[max_eq_left (le_of_not_ge w3)] at b
          clear*-b lJ sU lO qG lW rR h9 h8 h7 h6 h5 h2 h1
          omega
        ·rw[max_eq_left (le_of_not_ge w2)] at c
         by_cases w4:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right w4] at b
          clear*-b BT lJ sU lO qG rR h9 h8 h7 h6 h5 h2 h1
          omega
         ·rw[max_eq_left (le_of_not_ge w4)] at b
          clear*-b lJ sU lO qG lW rR h9 h8 h7 h6 h5 h2 h1
          omega
       ·rw[max_eq_left (le_of_not_ge wf)] at lJ
        clear*-wf q f h6 h4
        omega
      ·rw[max_eq_left (le_of_not_ge C)] at lJ
       by_cases wg:((a+3)<=((4*m)+3))
       ·rw[max_eq_right wg] at lJ
        by_cases w5:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right w5] at c
         by_cases w6:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right w6] at b
          clear*-C y q b e BT lJ sU lO qG rR h9 h8 h7 h6 h2
          omega
         ·rw[max_eq_left (le_of_not_ge w6)] at b
          clear*-C y q b e lJ sU lO qG lW rR h9 h8 h7 h6 h2
          omega
        ·rw[max_eq_left (le_of_not_ge w5)] at c
         by_cases w7:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right w7] at b
          clear*-b c l e BT lJ tV BO qG lW h8 h7 h6 h5 h3 h1
          omega
         ·rw[max_eq_left (le_of_not_ge w7)] at b
          clear*-C y q b c e lJ tV BO qG lW rR h8 h7 h6 h3
          omega
       ·rw[max_eq_left (le_of_not_ge wg)] at lJ
        clear*-wg C y q f h6
        omega
    ·rw[max_eq_left (le_of_not_ge q)] at BO
     by_cases z:(0<=(th-ep-a))
     ·rw[max_eq_right z] at Gh
      by_cases wh:(((4*m)+3)<=(((2*m)+a+2)-h))
      ·rw[max_eq_right wh] at lJ
       clear*-wh z q h4
       omega
      ·rw[max_eq_left (le_of_not_ge wh)] at lJ
       by_cases wi:((a+3)<=((4*m)+3))
       ·rw[max_eq_right wi] at lJ
        by_cases w8:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right w8] at c
         by_cases w9:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right w9] at b
          clear*-q b e BT lJ sU lO qG rR h9 h8 h7 h6 h5 h2 h0
          omega
         ·rw[max_eq_left (le_of_not_ge w9)] at b
          clear*-q b l e lJ sU lO qG lW rR h9 h8 h7 h6 h2 h0
          omega
        ·rw[max_eq_left (le_of_not_ge w8)] at c
         by_cases xa:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xa] at b
          clear*-b c l e BT lJ tV BO qG lW h8 h7 h6 h5 h3
          omega
         ·rw[max_eq_left (le_of_not_ge xa)] at b
          clear*-b c l e lJ tV BO qG lW rR h8 h7 h6 h3
          omega
       ·rw[max_eq_left (le_of_not_ge wi)] at lJ
        clear*-wi z f h6 h4
        omega
     ·rw[max_eq_left (le_of_not_ge z)] at Gh
      by_cases t:(((4*m)+3)<=(((2*m)+a+2)-h))
      ·rw[max_eq_right t] at lJ
       by_cases D:((a+3)<=(((2*m)+a+2)-h))
       ·rw[max_eq_right D] at lJ
        by_cases xb:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right xb] at c
         by_cases xc:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xc] at b
          clear*-D q b e BT lJ sU lO qG rR h9 h8 h7 h6 h2
          omega
         ·rw[max_eq_left (le_of_not_ge xc)] at b
          clear*-D q b e lJ sU lO qG lW rR h9 h8 h7 h6 h2
          omega
        ·rw[max_eq_left (le_of_not_ge xb)] at c
         by_cases xd:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xd] at b
          clear*-D q b e BT lJ sU lO qG rR h9 h8 h7 h6 h2
          omega
         ·rw[max_eq_left (le_of_not_ge xd)] at b
          clear*-D q b e lJ sU lO qG lW rR h9 h8 h7 h6 h2
          omega
       ·rw[max_eq_left (le_of_not_ge D)] at lJ
        by_cases xe:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right xe] at c
         by_cases xf:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xf] at b
          clear*-q b BT lJ sU lO qG rR h9 h8 h7 h6 h5 h4 h2
          omega
         ·rw[max_eq_left (le_of_not_ge xf)] at b
          clear*-b lJ sU lO qG lW rR h9 h8 h7 h6 h5 h4 h2 h1
          omega
        ·rw[max_eq_left (le_of_not_ge xe)] at c
         by_cases xg:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xg] at b
          clear*-q b BT lJ sU lO qG rR h9 h8 h7 h6 h5 h4 h2
          omega
         ·rw[max_eq_left (le_of_not_ge xg)] at b
          clear*-q f b e lJ sU lO qG lW rR h9 h8 h7 h6 h2
          omega
      ·rw[max_eq_left (le_of_not_ge t)] at lJ
       by_cases I:((a+3)<=((4*m)+3))
       ·rw[max_eq_right I] at lJ
        by_cases xh:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right xh] at c
         by_cases xi:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xi] at b
          clear*-I t z b e BT lJ sU lO qG rR h9 h8 h7 h6 h2
          omega
         ·rw[max_eq_left (le_of_not_ge xi)] at b
          clear*-I t z b e lJ sU lO qG lW rR h9 h8 h7 h6 h2
          omega
        ·rw[max_eq_left (le_of_not_ge xh)] at c
         by_cases xj:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xj] at b
          clear*-b c l e BT lJ tV BO qG lW h8 h7 h6 h5 h3
          omega
         ·rw[max_eq_left (le_of_not_ge xj)] at b
          clear*-I z b c e lJ tV BO qG lW rR h8 h7 h6 h3
          omega
       ·rw[max_eq_left (le_of_not_ge I)] at lJ
        by_cases xk:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right xk] at c
         by_cases xl:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xl] at b
          clear*-t b l BT lJ sU lO qG h9 h8 h7 h6 h5 h2
          omega
         ·rw[max_eq_left (le_of_not_ge xl)] at b
          clear*-t b l lJ sU lO qG lW rR h9 h8 h7 h6 h5 h2
          omega
        ·rw[max_eq_left (le_of_not_ge xk)] at c
         by_cases xm:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xm] at b
          clear*-t b c BT lJ tV sU lO BO qG lW rR h9 h8 h7 h6 h5 h4 h3 h2
          omega
         ·rw[max_eq_left (le_of_not_ge xm)] at b
          clear*-t b c lJ tV sU lO BO qG lW rR h9 h8 h7 h6 h5 h4 h3 h2
          omega
   ·rw[max_eq_left (le_of_not_ge f)] at h8
    by_cases n:(0<=(th-ep-h-1))
    ·rw[max_eq_right n] at BO
     by_cases u:(0<=(th-ep-a))
     ·rw[max_eq_right u] at Gh
      by_cases A:(((4*m)+3)<=(((2*m)+a+2)-h))
      ·rw[max_eq_right A] at lJ
       by_cases J:((a+3)<=(((2*m)+a+2)-h))
       ·rw[max_eq_right J] at lJ
        by_cases xn:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right xn] at c
         by_cases xo:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xo] at b
          clear*-b BT lJ sU lO qG rR h9 h8 h7 h6 h4 h2 h1
          omega
         ·rw[max_eq_left (le_of_not_ge xo)] at b
          clear*-b lJ sU lO qG lW rR h9 h8 h7 h6 h4 h2 h1
          omega
        ·rw[max_eq_left (le_of_not_ge xn)] at c
         by_cases xp:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xp] at b
          clear*-b BT lJ sU lO qG rR h9 h8 h7 h6 h4 h2 h1
          omega
         ·rw[max_eq_left (le_of_not_ge xp)] at b
          clear*-b lJ sU lO qG lW rR h9 h8 h7 h6 h4 h2 h1
          omega
       ·rw[max_eq_left (le_of_not_ge J)] at lJ
        by_cases xq:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right xq] at c
         by_cases xr:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xr] at b
          clear*-J b BT lJ sU lO qG rR h9 h8 h7 h6 h4 h2
          omega
         ·rw[max_eq_left (le_of_not_ge xr)] at b
          clear*-b lJ sU lO qG lW rR h9 h8 h7 h6 h4 h2 h1
          omega
        ·rw[max_eq_left (le_of_not_ge xq)] at c
         by_cases xs:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xs] at b
          clear*-J b BT lJ sU lO qG rR h9 h8 h7 h6 h4 h2
          omega
         ·rw[max_eq_left (le_of_not_ge xs)] at b
          clear*-J b lJ sU lO qG lW rR h9 h8 h7 h6 h4 h2
          omega
      ·rw[max_eq_left (le_of_not_ge A)] at lJ
       by_cases wj:((a+3)<=((4*m)+3))
       ·rw[max_eq_right wj] at lJ
        by_cases xt:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right xt] at c
         by_cases xu:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xu] at b
          clear*-A b BT lJ sU lO qG rR h9 h8 h7 h6 h4 h2 h0
          omega
         ·rw[max_eq_left (le_of_not_ge xu)] at b
          clear*-b l lJ sU lO qG lW rR h9 h8 h7 h6 h2 h1 h0
          omega
        ·rw[max_eq_left (le_of_not_ge xt)] at c
         by_cases xv:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xv] at b
          clear*-b c l BT lJ tV BO qG lW h8 h7 h6 h4 h3 h1
          omega
         ·rw[max_eq_left (le_of_not_ge xv)] at b
          clear*-b c l lJ tV BO qG lW rR h8 h7 h6 h3 h1
          omega
       ·rw[max_eq_left (le_of_not_ge wj)] at lJ
        by_cases xw:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right xw] at c
         by_cases xx:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xx] at b
          clear*-wj A b BT lJ sU lO qG rR h9 h8 h7 h6 h4 h2
          omega
         ·rw[max_eq_left (le_of_not_ge xx)] at b
          clear*-A b l lJ sU lO qG lW rR h9 h8 h7 h6 h4 h2
          omega
        ·rw[max_eq_left (le_of_not_ge xw)] at c
         by_cases xy:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xy] at b
          clear*-A b c l BT lJ tV BO qG lW h8 h7 h6 h4 h3
          omega
         ·rw[max_eq_left (le_of_not_ge xy)] at b
          clear*-A b c l lJ tV BO qG lW rR h8 h7 h6 h4 h3
          omega
     ·rw[max_eq_left (le_of_not_ge u)] at Gh
      by_cases s:(((4*m)+3)<=(((2*m)+a+2)-h))
      ·rw[max_eq_right s] at lJ
       by_cases M:((a+3)<=(((2*m)+a+2)-h))
       ·rw[max_eq_right M] at lJ
        by_cases xz:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right xz] at c
         by_cases xA:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xA] at b
          clear*-b BT lJ sU lO qG rR h9 h8 h7 h6 h4 h2 h1
          omega
         ·rw[max_eq_left (le_of_not_ge xA)] at b
          clear*-b lJ sU lO qG lW rR h9 h8 h7 h6 h4 h2 h1
          omega
        ·rw[max_eq_left (le_of_not_ge xz)] at c
         by_cases xB:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xB] at b
          clear*-b BT lJ sU lO qG rR h9 h8 h7 h6 h4 h2 h1
          omega
         ·rw[max_eq_left (le_of_not_ge xB)] at b
          clear*-b lJ sU lO qG lW rR h9 h8 h7 h6 h4 h2 h1
          omega
       ·rw[max_eq_left (le_of_not_ge M)] at lJ
        by_cases xC:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right xC] at c
         by_cases xD:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xD] at b
          clear*-M b BT lJ sU lO qG rR h9 h8 h7 h6 h4 h2
          omega
         ·rw[max_eq_left (le_of_not_ge xD)] at b
          clear*-b lJ sU lO qG lW rR h9 h8 h7 h6 h4 h2 h1
          omega
        ·rw[max_eq_left (le_of_not_ge xC)] at c
         by_cases xE:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xE] at b
          clear*-M b BT lJ sU lO qG rR h9 h8 h7 h6 h4 h2
          omega
         ·rw[max_eq_left (le_of_not_ge xE)] at b
          clear*-b lJ sU lO qG lW rR h9 h8 h7 h6 h4 h2 h1
          omega
      ·rw[max_eq_left (le_of_not_ge s)] at lJ
       by_cases K:((a+3)<=((4*m)+3))
       ·rw[max_eq_right K] at lJ
        by_cases xF:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right xF] at c
         by_cases xG:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xG] at b
          clear*-s u n f b BT lJ sU lO qG rR h9 h8 h7 h6 h2
          omega
         ·rw[max_eq_left (le_of_not_ge xG)] at b
          clear*-s u n f b lJ sU lO qG lW rR h9 h8 h7 h6 h2
          omega
        ·rw[max_eq_left (le_of_not_ge xF)] at c
         by_cases wk:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wk] at b
          clear*-b c l BT lJ tV BO qG lW h8 h7 h6 h4 h3 h1
          omega
         ·rw[max_eq_left (le_of_not_ge wk)] at b
          clear*-s u n f b c lJ tV BO qG lW rR h8 h7 h6 h3
          omega
       ·rw[max_eq_left (le_of_not_ge K)] at lJ
        by_cases wl:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right wl] at c
         by_cases wm:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wm] at b
          clear*-K s u n b BT lJ sU lO qG rR h9 h8 h7 h6 h2
          omega
         ·rw[max_eq_left (le_of_not_ge wm)] at b
          clear*-K s u n b lJ sU lO qG lW rR h9 h8 h7 h6 h2
          omega
        ·rw[max_eq_left (le_of_not_ge wl)] at c
         by_cases wn:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wn] at b
          clear*-s b c l BT lJ tV BO qG lW h8 h7 h6 h4 h3
          omega
         ·rw[max_eq_left (le_of_not_ge wn)] at b
          clear*-K s u n b c lJ tV BO qG lW rR h8 h7 h6 h3
          omega
    ·rw[max_eq_left (le_of_not_ge n)] at BO
     by_cases r:(0<=(th-ep-a))
     ·rw[max_eq_right r] at Gh
      by_cases O:(((4*m)+3)<=(((2*m)+a+2)-h))
      ·rw[max_eq_right O] at lJ
       clear*-O r n h4
       omega
      ·rw[max_eq_left (le_of_not_ge O)] at lJ
       by_cases wo:((a+3)<=((4*m)+3))
       ·rw[max_eq_right wo] at lJ
        by_cases wq:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right wq] at c
         by_cases wr:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wr] at b
          clear*-n f b BT lJ sU lO qG rR h9 h8 h7 h6 h4 h2 h0
          omega
         ·rw[max_eq_left (le_of_not_ge wr)] at b
          clear*-n f b l lJ sU lO qG lW rR h9 h8 h7 h6 h2 h0
          omega
        ·rw[max_eq_left (le_of_not_ge wq)] at c
         by_cases ws:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right ws] at b
          clear*-b c l BT lJ tV BO qG lW h8 h7 h6 h5 h4 h3
          omega
         ·rw[max_eq_left (le_of_not_ge ws)] at b
          clear*-f b c l lJ tV BO qG lW rR h8 h7 h6 h3
          omega
       ·rw[max_eq_left (le_of_not_ge wo)] at lJ
        by_cases wt:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right wt] at c
         by_cases wu:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wu] at b
          clear*-n f b BT lJ sU lO qG rR h9 h8 h7 h6 h4 h2
          omega
         ·rw[max_eq_left (le_of_not_ge wu)] at b
          clear*-n f b lJ sU lO qG lW rR h9 h8 h7 h6 h4 h2
          omega
        ·rw[max_eq_left (le_of_not_ge wt)] at c
         by_cases wv:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wv] at b
          clear*-r b c l BT lJ tV BO qG lW h8 h7 h6 h4 h3
          omega
         ·rw[max_eq_left (le_of_not_ge wv)] at b
          clear*-r f b c lJ tV BO qG lW rR h8 h7 h6 h4 h3
          omega
     ·rw[max_eq_left (le_of_not_ge r)] at Gh
      by_cases w:(((4*m)+3)<=(((2*m)+a+2)-h))
      ·rw[max_eq_right w] at lJ
       by_cases x:((a+3)<=(((2*m)+a+2)-h))
       ·rw[max_eq_right x] at lJ
        by_cases ww:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right ww] at c
         by_cases wx:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wx] at b
          clear*-x n f b BT lJ sU lO qG rR h9 h8 h7 h6 h2
          omega
         ·rw[max_eq_left (le_of_not_ge wx)] at b
          clear*-x n f b lJ sU lO qG lW rR h9 h8 h7 h6 h2
          omega
        ·rw[max_eq_left (le_of_not_ge ww)] at c
         by_cases wy:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wy] at b
          clear*-x n f b BT lJ sU lO qG rR h9 h8 h7 h6 h2
          omega
         ·rw[max_eq_left (le_of_not_ge wy)] at b
          clear*-x n f b lJ sU lO qG lW rR h9 h8 h7 h6 h2
          omega
       ·rw[max_eq_left (le_of_not_ge x)] at lJ
        by_cases wz:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right wz] at c
         by_cases wA:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wA] at b
          clear*-n f b BT lJ sU lO qG rR h9 h8 h7 h6 h4 h2
          omega
         ·rw[max_eq_left (le_of_not_ge wA)] at b
          clear*-n f b lJ sU lO qG lW rR h9 h8 h7 h6 h4 h2
          omega
        ·rw[max_eq_left (le_of_not_ge wz)] at c
         by_cases wB:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wB] at b
          clear*-n f b BT lJ sU lO qG rR h9 h8 h7 h6 h4 h2
          omega
         ·rw[max_eq_left (le_of_not_ge wB)] at b
          clear*-n f b lJ sU lO qG lW rR h9 h8 h7 h6 h4 h2
          omega
      ·rw[max_eq_left (le_of_not_ge w)] at lJ
       by_cases E:((a+3)<=((4*m)+3))
       ·rw[max_eq_right E] at lJ
        by_cases wC:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right wC] at c
         by_cases wD:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wD] at b
          clear*-E r n f b BT lJ sU lO qG rR h9 h8 h7 h6 h2
          omega
         ·rw[max_eq_left (le_of_not_ge wD)] at b
          clear*-E r n f b lJ sU lO qG lW rR h9 h8 h7 h6 h2
          omega
        ·rw[max_eq_left (le_of_not_ge wC)] at c
         by_cases wE:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wE] at b
          clear*-b c l BT lJ tV BO qG lW h8 h7 h6 h5 h4 h3
          omega
         ·rw[max_eq_left (le_of_not_ge wE)] at b
          clear*-E r f b c lJ tV BO qG lW rR h8 h7 h6 h3
          omega
       ·rw[max_eq_left (le_of_not_ge E)] at lJ
        by_cases wF:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right wF] at c
         by_cases wG:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wG] at b
          clear*-w r f b BT lJ sU lO qG rR h9 h8 h7 h6 h4 h2
          omega
         ·rw[max_eq_left (le_of_not_ge wG)] at b
          clear*-w r f b lJ sU lO qG lW rR h9 h8 h7 h6 h4 h2
          omega
        ·rw[max_eq_left (le_of_not_ge wF)] at c
         by_cases S:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right S] at b
          clear*-S w f b c BT lJ tV sU lO BO qG rR h9 h8 h7 h6 h4 h3 h2
          omega
         ·rw[max_eq_left (le_of_not_ge S)] at b
          clear*-w f b c lJ tV sU lO BO qG lW rR h9 h8 h7 h6 h4 h3 h2
          omega
  ·clear My
   by_cases wH:(0<=((2*m)-th))
   ·rw[max_eq_right wH] at h8
    clear*-l sU lO qG rR h9 h8 h7 h6 h5 h4 h2 h1 h0
    omega
   ·rw[max_eq_left (le_of_not_ge wH)] at h8
    clear*-l sU lO qG rR h9 h8 h7 h6 h4 h2 h1 h0
    omega
