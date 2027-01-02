import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500
namespace ProximityPrize.SubmissionBinaryLower.ubQ
lemma lhp (o g a h yy m k P Q Di R T th ep pb pa M zz e2 wp Z x zd:ℤ)
  (h0:(a>=0))
  (h1:(h>=0))
  (h2:((a+h)=((2*o)+yy)))
  (h3:(th=(o+(2*g))))
  (h4:(m>=0))
  (h5:(m<=(2*th)))
  (h6:(ep=((m+1)/2)))
  (h7:(k>=((2*ep)-0)))
  (h8:(Di<=((max 0 ((2*m)-th))+0)))
  (h9:((yy=0)\/(yy=1)))
  (rR:((zz=0)\/(zz=1)))
  (lW:(zd>=0))
  (qG:(o=((2*e2)+zz)))
  (DW:(Q=(e2+(2*M))))
  (BO:(pb=(((max 0 (th-ep-h-0))+1)/2)))
  (Gh:(pa=(((max 0 (th-ep-a))+1)/2)))
  (Cl:((ep>(th-m))->((th-m-0-a)=(2*R))))
  (mD:(Q>=((o+g)-a-R-pa)))
  (lO:(wp>=0))
  (sU:(P=(e2+(2*wp))))
  (tV:(P>=(g-0-R-pb)))
  (lJ:(x=(max a (max (4*m) (((2*m)+a)-h)))))
  (BT:((4*T)>=(-(x+1))))
  (My:((Z>0)->((Z<=(max (-(zd+R)) (-(M+T))))/\((4*Z)<=(max (x-(4*zd)) (-(zz+(4*T))))))))
  :(((2*Di)+(2*Z))<=((4*k)+P+e2+0)):=by
 by_cases e:(ep>(th-m))
 ·have n:=Cl e
  clear Cl
  by_cases K:(Z>0)
  ·obtain⟨j,f⟩:=My K
   clear My
   by_cases wK:(0<=((2*m)-th))
   ·rw[max_eq_right wK] at h8
    by_cases u:(0<=(th-ep-h-0))
    ·rw[max_eq_right u] at BO
     by_cases L:(0<=(th-ep-a))
     ·rw[max_eq_right L] at Gh
      by_cases wL:((4*m)<=(((2*m)+a)-h))
      ·rw[max_eq_right wL] at lJ
       clear*-wL L e h1 h0
       omega
      ·rw[max_eq_left (le_of_not_ge wL)] at lJ
       by_cases wM:(a<=(4*m))
       ·rw[max_eq_right wM] at lJ
        by_cases xL:((-(zd+R))<=(-(M+T)))
        ·rw[max_eq_right xL] at j
         clear*-u j n BT lJ tV mD Gh BO DW h8 h7 h6 h3 h1 h0
         omega
        ·rw[max_eq_left (le_of_not_ge xL)] at j
         clear*-L j K n tV BO qG lW rR h8 h7 h6 h3 h1 h0
         omega
       ·rw[max_eq_left (le_of_not_ge wM)] at lJ
        clear*-wM L u e h1
        omega
     ·rw[max_eq_left (le_of_not_ge L)] at Gh
      by_cases U:((4*m)<=(((2*m)+a)-h))
      ·rw[max_eq_right U] at lJ
       by_cases wN:(a<=(((2*m)+a)-h))
       ·rw[max_eq_right wN] at lJ
        by_cases V:((-(zd+R))<=(-(M+T)))
        ·rw[max_eq_right V] at j
         by_cases wO:((x-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wO] at f
          clear*-f n e BT lJ tV BO qG h8 h7 h6 h5 h3 h1
          omega
         ·rw[max_eq_left (le_of_not_ge wO)] at f
          clear*-V f n e BT lJ tV mD Gh BO DW h8 h7 h6 h5 h3 h1
          omega
        ·rw[max_eq_left (le_of_not_ge V)] at j
         by_cases wP:((x-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wP] at f
          clear*-f n e BT lJ tV BO qG h8 h7 h6 h5 h3 h1
          omega
         ·rw[max_eq_left (le_of_not_ge wP)] at f
          clear*-u f n e lJ tV BO qG lW rR h8 h7 h6 h3 h1
          omega
       ·rw[max_eq_left (le_of_not_ge wN)] at lJ
        clear*-wN u e h1
        omega
      ·rw[max_eq_left (le_of_not_ge U)] at lJ
       by_cases W:(a<=(4*m))
       ·rw[max_eq_right W] at lJ
        by_cases wQ:((-(zd+R))<=(-(M+T)))
        ·rw[max_eq_right wQ] at j
         clear*-j n BT lJ tV mD Gh BO DW h8 h7 h6 h5 h3 h1
         omega
        ·rw[max_eq_left (le_of_not_ge wQ)] at j
         clear*-U j n tV BO qG lW rR h8 h7 h6 h5 h3
         omega
       ·rw[max_eq_left (le_of_not_ge W)] at lJ
        clear*-W U u e h1
        omega
    ·rw[max_eq_left (le_of_not_ge u)] at BO
     by_cases A:(0<=(th-ep-a))
     ·rw[max_eq_right A] at Gh
      by_cases X:((4*m)<=(((2*m)+a)-h))
      ·rw[max_eq_right X] at lJ
       clear*-X A u e h0
       omega
      ·rw[max_eq_left (le_of_not_ge X)] at lJ
       by_cases Y:(a<=(4*m))
       ·rw[max_eq_right Y] at lJ
        by_cases wR:((-(zd+R))<=(-(M+T)))
        ·rw[max_eq_right wR] at j
         clear*-j n BT lJ tV mD Gh BO DW h8 h7 h6 h5 h3 h0
         omega
        ·rw[max_eq_left (le_of_not_ge wR)] at j
         clear*-A j K n tV BO qG lW rR h8 h7 h6 h3 h0
         omega
       ·rw[max_eq_left (le_of_not_ge Y)] at lJ
        clear*-Y A e h0
        omega
     ·rw[max_eq_left (le_of_not_ge A)] at Gh
      by_cases i:((4*m)<=(((2*m)+a)-h))
      ·rw[max_eq_right i] at lJ
       by_cases wS:(a<=(((2*m)+a)-h))
       ·rw[max_eq_right wS] at lJ
        by_cases F:((-(zd+R))<=(-(M+T)))
        ·rw[max_eq_right F] at j
         by_cases wT:((x-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wT] at f
          clear*-f n e BT lJ tV BO qG h8 h7 h6 h5 h3 h1
          omega
         ·rw[max_eq_left (le_of_not_ge wT)] at f
          clear*-F u f n e BT lJ tV mD Gh BO DW h8 h7 h6 h5 h3
          omega
        ·rw[max_eq_left (le_of_not_ge F)] at j
         by_cases wU:((x-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wU] at f
          clear*-f n e BT lJ tV BO qG h8 h7 h6 h5 h3 h1
          omega
         ·rw[max_eq_left (le_of_not_ge wU)] at f
          clear*-u f n e lJ tV BO qG lW rR h8 h7 h6 h5 h3
          omega
       ·rw[max_eq_left (le_of_not_ge wS)] at lJ
        by_cases wa:((-(zd+R))<=(-(M+T)))
        ·rw[max_eq_right wa] at j
         by_cases wV:((x-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wV] at f
          clear*-f n e BT lJ tV BO qG h8 h7 h6 h5 h3
          omega
         ·rw[max_eq_left (le_of_not_ge wV)] at f
          clear*-wa f n e BT lJ tV mD Gh BO DW h8 h7 h6 h5 h3
          omega
        ·rw[max_eq_left (le_of_not_ge wa)] at j
         by_cases wW:((x-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wW] at f
          clear*-f n e BT lJ tV BO qG h8 h7 h6 h5 h3
          omega
         ·rw[max_eq_left (le_of_not_ge wW)] at f
          clear*-f n e lJ tV BO qG lW rR h8 h7 h6 h5 h3
          omega
      ·rw[max_eq_left (le_of_not_ge i)] at lJ
       by_cases wX:(a<=(4*m))
       ·rw[max_eq_right wX] at lJ
        by_cases wY:((-(zd+R))<=(-(M+T)))
        ·rw[max_eq_right wY] at j
         clear*-j n BT lJ tV mD Gh BO DW h8 h7 h6 h5 h3
         omega
        ·rw[max_eq_left (le_of_not_ge wY)] at j
         by_cases wb:((x-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wb] at f
          clear*-wb A f j n BT lJ tV BO qG h8 h7 h6 h5 h3
          omega
         ·rw[max_eq_left (le_of_not_ge wb)] at f
          clear*-f j K lJ tV BO qG lW rR h8 h7 h6 h5 h3
          omega
       ·rw[max_eq_left (le_of_not_ge wX)] at lJ
        by_cases wZ:((-(zd+R))<=(-(M+T)))
        ·rw[max_eq_right wZ] at j
         clear*-i j n e BT lJ sU lO mD Gh DW qG rR h9 h8 h7 h6 h5 h3 h2
         omega
        ·rw[max_eq_left (le_of_not_ge wZ)] at j
         by_cases w0:((x-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right w0] at f
          clear*-f n e BT lJ tV BO qG h8 h7 h6 h5 h3
          omega
         ·rw[max_eq_left (le_of_not_ge w0)] at f
          clear*-f n e lJ tV BO qG lW rR h8 h7 h6 h5 h3
          omega
   ·rw[max_eq_left (le_of_not_ge wK)] at h8
    clear*-wK e h6 h5
    omega
  ·clear My
   by_cases wc:(0<=((2*m)-th))
   ·rw[max_eq_right wc] at h8
    clear*-K e sU lO qG rR h9 h8 h7 h6 h5 h2 h1 h0
    omega
   ·rw[max_eq_left (le_of_not_ge wc)] at h8
    clear*-wc e h6 h5
    omega
 ·clear Cl
  by_cases d:(Z>0)
  ·obtain⟨c,b⟩:=My d
   clear My
   by_cases l:(0<=((2*m)-th))
   ·rw[max_eq_right l] at h8
    by_cases q:(0<=(th-ep-h-0))
    ·rw[max_eq_right q] at BO
     by_cases s:(0<=(th-ep-a))
     ·rw[max_eq_right s] at Gh
      by_cases B:((4*m)<=(((2*m)+a)-h))
      ·rw[max_eq_right B] at lJ
       by_cases wd:(a<=(((2*m)+a)-h))
       ·rw[max_eq_right wd] at lJ
        by_cases w1:((-(zd+R))<=(-(M+T)))
        ·rw[max_eq_right w1] at c
         by_cases w2:((x-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right w2] at b
          clear*-B s l b d BT lJ rR h6 h1
          omega
         ·rw[max_eq_left (le_of_not_ge w2)] at b
          clear*-B s l b d lJ lW h6 h1
          omega
        ·rw[max_eq_left (le_of_not_ge w1)] at c
         by_cases w3:((x-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right w3] at b
          clear*-s b c d BT lJ tV BO qG lW h8 h7 h6 h4 h3 h1 h0
          omega
         ·rw[max_eq_left (le_of_not_ge w3)] at b
          clear*-B s l b d lJ lW h6 h1
          omega
       ·rw[max_eq_left (le_of_not_ge wd)] at lJ
        clear*-wd q l h6 h4
        omega
      ·rw[max_eq_left (le_of_not_ge B)] at lJ
       by_cases we:(a<=(4*m))
       ·rw[max_eq_right we] at lJ
        by_cases w4:((-(zd+R))<=(-(M+T)))
        ·rw[max_eq_right w4] at c
         by_cases w5:((x-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right w5] at b
          clear*-b d e BT lJ sU lO qG rR h9 h8 h7 h6 h2 h1 h0
          omega
         ·rw[max_eq_left (le_of_not_ge w5)] at b
          clear*-b d e lJ sU lO qG lW rR h9 h8 h7 h6 h2 h1 h0
          omega
        ·rw[max_eq_left (le_of_not_ge w4)] at c
         by_cases w6:((x-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right w6] at b
          clear*-b c d e BT lJ tV BO qG lW h8 h7 h6 h5 h3 h1
          omega
         ·rw[max_eq_left (le_of_not_ge w6)] at b
          clear*-b c d e lJ tV BO qG lW rR h8 h7 h6 h3 h1
          omega
       ·rw[max_eq_left (le_of_not_ge we)] at lJ
        clear*-we B q l h6 h0
        omega
     ·rw[max_eq_left (le_of_not_ge s)] at Gh
      by_cases C:((4*m)<=(((2*m)+a)-h))
      ·rw[max_eq_right C] at lJ
       by_cases wf:(a<=(((2*m)+a)-h))
       ·rw[max_eq_right wf] at lJ
        by_cases w7:((-(zd+R))<=(-(M+T)))
        ·rw[max_eq_right w7] at c
         by_cases w8:((x-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right w8] at b
          clear*-b e BT lJ sU lO qG rR h9 h8 h7 h6 h4 h2 h1
          omega
         ·rw[max_eq_left (le_of_not_ge w8)] at b
          clear*-b e lJ sU lO qG lW rR h9 h8 h7 h6 h4 h2 h1
          omega
        ·rw[max_eq_left (le_of_not_ge w7)] at c
         by_cases w9:((x-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right w9] at b
          clear*-b e BT lJ sU lO qG rR h9 h8 h7 h6 h4 h2 h1
          omega
         ·rw[max_eq_left (le_of_not_ge w9)] at b
          clear*-b e lJ sU lO qG lW rR h9 h8 h7 h6 h4 h2 h1
          omega
       ·rw[max_eq_left (le_of_not_ge wf)] at lJ
        clear*-wf q l h6 h4
        omega
      ·rw[max_eq_left (le_of_not_ge C)] at lJ
       by_cases wg:(a<=(4*m))
       ·rw[max_eq_right wg] at lJ
        by_cases xa:((-(zd+R))<=(-(M+T)))
        ·rw[max_eq_right xa] at c
         by_cases xb:((x-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xb] at b
          clear*-C s q b e BT lJ sU lO qG rR h9 h8 h7 h6 h2
          omega
         ·rw[max_eq_left (le_of_not_ge xb)] at b
          clear*-C s b d e lJ sU lO qG lW rR h9 h8 h7 h6 h2
          omega
        ·rw[max_eq_left (le_of_not_ge xa)] at c
         by_cases xc:((x-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xc] at b
          clear*-b c d e BT lJ tV BO qG lW h8 h7 h6 h5 h3 h1
          omega
         ·rw[max_eq_left (le_of_not_ge xc)] at b
          clear*-C s b c d e lJ tV BO qG lW rR h8 h7 h6 h3
          omega
       ·rw[max_eq_left (le_of_not_ge wg)] at lJ
        clear*-wg C s q l h6
        omega
    ·rw[max_eq_left (le_of_not_ge q)] at BO
     by_cases H:(0<=(th-ep-a))
     ·rw[max_eq_right H] at Gh
      by_cases wh:((4*m)<=(((2*m)+a)-h))
      ·rw[max_eq_right wh] at lJ
       clear*-wh H q h4
       omega
      ·rw[max_eq_left (le_of_not_ge wh)] at lJ
       by_cases wi:(a<=(4*m))
       ·rw[max_eq_right wi] at lJ
        by_cases xd:((-(zd+R))<=(-(M+T)))
        ·rw[max_eq_right xd] at c
         by_cases xe:((x-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xe] at b
          clear*-q b d e BT lJ sU lO qG rR h9 h8 h7 h6 h2 h0
          omega
         ·rw[max_eq_left (le_of_not_ge xe)] at b
          clear*-q b d e lJ sU lO qG lW rR h9 h8 h7 h6 h2 h0
          omega
        ·rw[max_eq_left (le_of_not_ge xd)] at c
         by_cases xf:((x-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xf] at b
          clear*-b c d e BT lJ tV BO qG lW h8 h7 h6 h5 h3
          omega
         ·rw[max_eq_left (le_of_not_ge xf)] at b
          clear*-b c d e lJ tV BO qG lW rR h8 h7 h6 h3
          omega
       ·rw[max_eq_left (le_of_not_ge wi)] at lJ
        clear*-wi H l h6 h4
        omega
     ·rw[max_eq_left (le_of_not_ge H)] at Gh
      by_cases D:((4*m)<=(((2*m)+a)-h))
      ·rw[max_eq_right D] at lJ
       by_cases v:(a<=(((2*m)+a)-h))
       ·rw[max_eq_right v] at lJ
        by_cases xg:((-(zd+R))<=(-(M+T)))
        ·rw[max_eq_right xg] at c
         by_cases xh:((x-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xh] at b
          clear*-v q b e BT lJ sU lO qG rR h9 h8 h7 h6 h2
          omega
         ·rw[max_eq_left (le_of_not_ge xh)] at b
          clear*-v q b e lJ sU lO qG lW rR h9 h8 h7 h6 h2
          omega
        ·rw[max_eq_left (le_of_not_ge xg)] at c
         by_cases xi:((x-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xi] at b
          clear*-v q b e BT lJ sU lO qG rR h9 h8 h7 h6 h2
          omega
         ·rw[max_eq_left (le_of_not_ge xi)] at b
          clear*-v q b e lJ sU lO qG lW rR h9 h8 h7 h6 h2
          omega
       ·rw[max_eq_left (le_of_not_ge v)] at lJ
        by_cases xj:((-(zd+R))<=(-(M+T)))
        ·rw[max_eq_right xj] at c
         by_cases xk:((x-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xk] at b
          clear*-v l b BT lJ sU lO qG rR h9 h8 h7 h6 h5 h2
          omega
         ·rw[max_eq_left (le_of_not_ge xk)] at b
          clear*-q b lJ sU lO qG lW rR h9 h8 h7 h6 h5 h4 h2
          omega
        ·rw[max_eq_left (le_of_not_ge xj)] at c
         by_cases xl:((x-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xl] at b
          clear*-v l b e BT lJ sU lO qG rR h9 h8 h7 h6 h2
          omega
         ·rw[max_eq_left (le_of_not_ge xl)] at b
          clear*-q b lJ sU lO qG lW rR h9 h8 h7 h6 h5 h4 h2
          omega
      ·rw[max_eq_left (le_of_not_ge D)] at lJ
       by_cases xm:(a<=(4*m))
       ·rw[max_eq_right xm] at lJ
        by_cases xn:((-(zd+R))<=(-(M+T)))
        ·rw[max_eq_right xn] at c
         by_cases xo:((x-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xo] at b
          clear*-b d e BT lJ sU lO qG rR h9 h8 h7 h6 h2 h1 h0
          omega
         ·rw[max_eq_left (le_of_not_ge xo)] at b
          clear*-H q b d e lJ sU lO qG lW rR h9 h8 h7 h6 h2
          omega
        ·rw[max_eq_left (le_of_not_ge xn)] at c
         by_cases xp:((x-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xp] at b
          clear*-b c d e BT lJ tV BO qG lW h8 h7 h6 h5 h3
          omega
         ·rw[max_eq_left (le_of_not_ge xp)] at b
          clear*-b c d e lJ tV BO qG lW rR h8 h7 h6 h3
          omega
       ·rw[max_eq_left (le_of_not_ge xm)] at lJ
        by_cases xq:((-(zd+R))<=(-(M+T)))
        ·rw[max_eq_right xq] at c
         by_cases xr:((x-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xr] at b
          clear*-D b d BT lJ sU lO qG h9 h8 h7 h6 h5 h2
          omega
         ·rw[max_eq_left (le_of_not_ge xr)] at b
          clear*-D b d lJ sU lO qG lW rR h9 h8 h7 h6 h5 h2
          omega
        ·rw[max_eq_left (le_of_not_ge xq)] at c
         by_cases xs:((x-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xs] at b
          clear*-D b d BT lJ sU lO qG h9 h8 h7 h6 h5 h2
          omega
         ·rw[max_eq_left (le_of_not_ge xs)] at b
          clear*-D b d lJ sU lO qG lW rR h9 h8 h7 h6 h5 h2
          omega
   ·rw[max_eq_left (le_of_not_ge l)] at h8
    by_cases p:(0<=(th-ep-h-0))
    ·rw[max_eq_right p] at BO
     by_cases w:(0<=(th-ep-a))
     ·rw[max_eq_right w] at Gh
      by_cases E:((4*m)<=(((2*m)+a)-h))
      ·rw[max_eq_right E] at lJ
       by_cases I:(a<=(((2*m)+a)-h))
       ·rw[max_eq_right I] at lJ
        by_cases xt:((-(zd+R))<=(-(M+T)))
        ·rw[max_eq_right xt] at c
         by_cases xu:((x-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xu] at b
          clear*-b BT lJ sU lO qG rR h9 h8 h7 h6 h4 h2 h1
          omega
         ·rw[max_eq_left (le_of_not_ge xu)] at b
          clear*-b lJ sU lO qG lW rR h9 h8 h7 h6 h4 h2 h1
          omega
        ·rw[max_eq_left (le_of_not_ge xt)] at c
         by_cases xv:((x-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xv] at b
          clear*-b BT lJ sU lO qG rR h9 h8 h7 h6 h4 h2 h1
          omega
         ·rw[max_eq_left (le_of_not_ge xv)] at b
          clear*-b lJ sU lO qG lW rR h9 h8 h7 h6 h4 h2 h1
          omega
       ·rw[max_eq_left (le_of_not_ge I)] at lJ
        by_cases xw:((-(zd+R))<=(-(M+T)))
        ·rw[max_eq_right xw] at c
         by_cases xx:((x-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xx] at b
          clear*-b BT lJ sU lO qG rR h9 h8 h7 h6 h4 h2 h1
          omega
         ·rw[max_eq_left (le_of_not_ge xx)] at b
          clear*-I b lJ sU lO qG lW rR h9 h8 h7 h6 h4 h2
          omega
        ·rw[max_eq_left (le_of_not_ge xw)] at c
         by_cases xy:((x-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xy] at b
          clear*-I b BT lJ sU lO qG rR h9 h8 h7 h6 h4 h2
          omega
         ·rw[max_eq_left (le_of_not_ge xy)] at b
          clear*-I b lJ sU lO qG lW rR h9 h8 h7 h6 h4 h2
          omega
      ·rw[max_eq_left (le_of_not_ge E)] at lJ
       by_cases xz:(a<=(4*m))
       ·rw[max_eq_right xz] at lJ
        by_cases xA:((-(zd+R))<=(-(M+T)))
        ·rw[max_eq_right xA] at c
         by_cases xB:((x-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xB] at b
          clear*-b d BT lJ sU lO qG h9 h8 h7 h6 h2 h1 h0
          omega
         ·rw[max_eq_left (le_of_not_ge xB)] at b
          clear*-b d lJ sU lO qG lW rR h9 h8 h7 h6 h2 h1 h0
          omega
        ·rw[max_eq_left (le_of_not_ge xA)] at c
         by_cases xC:((x-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xC] at b
          clear*-b c d BT lJ tV BO qG lW h8 h7 h6 h4 h3 h1
          omega
         ·rw[max_eq_left (le_of_not_ge xC)] at b
          clear*-b c d lJ tV BO qG lW rR h8 h7 h6 h3 h1
          omega
       ·rw[max_eq_left (le_of_not_ge xz)] at lJ
        by_cases xD:((-(zd+R))<=(-(M+T)))
        ·rw[max_eq_right xD] at c
         by_cases xE:((x-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xE] at b
          clear*-E b d BT lJ sU lO qG h9 h8 h7 h6 h4 h2
          omega
         ·rw[max_eq_left (le_of_not_ge xE)] at b
          clear*-E b d lJ sU lO qG lW rR h9 h8 h7 h6 h4 h2
          omega
        ·rw[max_eq_left (le_of_not_ge xD)] at c
         by_cases xF:((x-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xF] at b
          clear*-E b c d BT lJ tV BO qG lW h8 h7 h6 h4 h3
          omega
         ·rw[max_eq_left (le_of_not_ge xF)] at b
          clear*-E b c d lJ tV BO qG lW rR h8 h7 h6 h4 h3
          omega
     ·rw[max_eq_left (le_of_not_ge w)] at Gh
      by_cases t:((4*m)<=(((2*m)+a)-h))
      ·rw[max_eq_right t] at lJ
       by_cases G:(a<=(((2*m)+a)-h))
       ·rw[max_eq_right G] at lJ
        by_cases xG:((-(zd+R))<=(-(M+T)))
        ·rw[max_eq_right xG] at c
         by_cases xH:((x-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xH] at b
          clear*-b BT lJ sU lO qG rR h9 h8 h7 h6 h4 h2 h1
          omega
         ·rw[max_eq_left (le_of_not_ge xH)] at b
          clear*-b lJ sU lO qG lW rR h9 h8 h7 h6 h4 h2 h1
          omega
        ·rw[max_eq_left (le_of_not_ge xG)] at c
         by_cases xI:((x-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xI] at b
          clear*-b BT lJ sU lO qG rR h9 h8 h7 h6 h4 h2 h1
          omega
         ·rw[max_eq_left (le_of_not_ge xI)] at b
          clear*-b lJ sU lO qG lW rR h9 h8 h7 h6 h4 h2 h1
          omega
       ·rw[max_eq_left (le_of_not_ge G)] at lJ
        by_cases xJ:((-(zd+R))<=(-(M+T)))
        ·rw[max_eq_right xJ] at c
         by_cases xK:((x-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xK] at b
          clear*-G b BT lJ sU lO qG rR h9 h8 h7 h6 h4 h2
          omega
         ·rw[max_eq_left (le_of_not_ge xK)] at b
          clear*-G b lJ sU lO qG lW rR h9 h8 h7 h6 h4 h2
          omega
        ·rw[max_eq_left (le_of_not_ge xJ)] at c
         by_cases wj:((x-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wj] at b
          clear*-G b BT lJ sU lO qG rR h9 h8 h7 h6 h4 h2
          omega
         ·rw[max_eq_left (le_of_not_ge wj)] at b
          clear*-G b lJ sU lO qG lW rR h9 h8 h7 h6 h4 h2
          omega
      ·rw[max_eq_left (le_of_not_ge t)] at lJ
       by_cases J:(a<=(4*m))
       ·rw[max_eq_right J] at lJ
        by_cases wk:((-(zd+R))<=(-(M+T)))
        ·rw[max_eq_right wk] at c
         by_cases wl:((x-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wl] at b
          clear*-t w p l b d BT lJ sU lO qG h9 h8 h7 h6 h2
          omega
         ·rw[max_eq_left (le_of_not_ge wl)] at b
          clear*-t w l b d lJ sU lO qG lW rR h9 h8 h7 h6 h2
          omega
        ·rw[max_eq_left (le_of_not_ge wk)] at c
         by_cases wm:((x-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wm] at b
          clear*-b c d BT lJ tV BO qG lW h8 h7 h6 h4 h3 h1
          omega
         ·rw[max_eq_left (le_of_not_ge wm)] at b
          clear*-t w l b c d lJ tV BO qG lW rR h8 h7 h6 h3
          omega
       ·rw[max_eq_left (le_of_not_ge J)] at lJ
        by_cases wn:((-(zd+R))<=(-(M+T)))
        ·rw[max_eq_right wn] at c
         by_cases wo:((x-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wo] at b
          clear*-t w p b d BT lJ sU lO qG h9 h8 h7 h6 h2
          omega
         ·rw[max_eq_left (le_of_not_ge wo)] at b
          clear*-J t w p b lJ sU lO qG lW rR h9 h8 h7 h6 h2
          omega
        ·rw[max_eq_left (le_of_not_ge wn)] at c
         by_cases wq:((x-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wq] at b
          clear*-t b c d BT lJ tV BO qG lW h8 h7 h6 h4 h3
          omega
         ·rw[max_eq_left (le_of_not_ge wq)] at b
          clear*-J t w p b c lJ tV BO qG lW rR h8 h7 h6 h3
          omega
    ·rw[max_eq_left (le_of_not_ge p)] at BO
     by_cases r:(0<=(th-ep-a))
     ·rw[max_eq_right r] at Gh
      by_cases N:((4*m)<=(((2*m)+a)-h))
      ·rw[max_eq_right N] at lJ
       clear*-N r p h4
       omega
      ·rw[max_eq_left (le_of_not_ge N)] at lJ
       by_cases wr:(a<=(4*m))
       ·rw[max_eq_right wr] at lJ
        by_cases ws:((-(zd+R))<=(-(M+T)))
        ·rw[max_eq_right ws] at c
         by_cases wt:((x-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wt] at b
          clear*-p l b d BT lJ sU lO qG rR h9 h8 h7 h6 h2 h0
          omega
         ·rw[max_eq_left (le_of_not_ge wt)] at b
          clear*-p l b d lJ sU lO qG lW rR h9 h8 h7 h6 h2 h0
          omega
        ·rw[max_eq_left (le_of_not_ge ws)] at c
         by_cases wu:((x-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wu] at b
          clear*-b c d BT lJ tV BO qG lW h8 h7 h6 h5 h4 h3
          omega
         ·rw[max_eq_left (le_of_not_ge wu)] at b
          clear*-l b c d lJ tV BO qG lW rR h8 h7 h6 h3
          omega
       ·rw[max_eq_left (le_of_not_ge wr)] at lJ
        by_cases wv:((-(zd+R))<=(-(M+T)))
        ·rw[max_eq_right wv] at c
         by_cases ww:((x-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right ww] at b
          clear*-r p b d BT lJ sU lO qG h9 h8 h7 h6 h4 h2
          omega
         ·rw[max_eq_left (le_of_not_ge ww)] at b
          clear*-r p b d lJ sU lO qG lW rR h9 h8 h7 h6 h4 h2
          omega
        ·rw[max_eq_left (le_of_not_ge wv)] at c
         by_cases wx:((x-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wx] at b
          clear*-r b c d BT lJ tV BO qG lW h8 h7 h6 h4 h3
          omega
         ·rw[max_eq_left (le_of_not_ge wx)] at b
          clear*-r b c d lJ tV BO qG lW rR h8 h7 h6 h4 h3
          omega
     ·rw[max_eq_left (le_of_not_ge r)] at Gh
      by_cases y:((4*m)<=(((2*m)+a)-h))
      ·rw[max_eq_right y] at lJ
       by_cases z:(a<=(((2*m)+a)-h))
       ·rw[max_eq_right z] at lJ
        by_cases wy:((-(zd+R))<=(-(M+T)))
        ·rw[max_eq_right wy] at c
         by_cases wz:((x-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wz] at b
          clear*-z p l b BT lJ sU lO qG rR h9 h8 h7 h6 h2
          omega
         ·rw[max_eq_left (le_of_not_ge wz)] at b
          clear*-z p l b lJ sU lO qG lW rR h9 h8 h7 h6 h2
          omega
        ·rw[max_eq_left (le_of_not_ge wy)] at c
         by_cases wA:((x-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wA] at b
          clear*-z p l b BT lJ sU lO qG rR h9 h8 h7 h6 h2
          omega
         ·rw[max_eq_left (le_of_not_ge wA)] at b
          clear*-z p l b lJ sU lO qG lW rR h9 h8 h7 h6 h2
          omega
       ·rw[max_eq_left (le_of_not_ge z)] at lJ
        by_cases wB:((-(zd+R))<=(-(M+T)))
        ·rw[max_eq_right wB] at c
         by_cases wC:((x-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wC] at b
          clear*-p l b BT lJ sU lO qG rR h9 h8 h7 h6 h4 h2
          omega
         ·rw[max_eq_left (le_of_not_ge wC)] at b
          clear*-p l b lJ sU lO qG lW rR h9 h8 h7 h6 h4 h2
          omega
        ·rw[max_eq_left (le_of_not_ge wB)] at c
         by_cases wD:((x-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wD] at b
          clear*-p l b BT lJ sU lO qG rR h9 h8 h7 h6 h4 h2
          omega
         ·rw[max_eq_left (le_of_not_ge wD)] at b
          clear*-p l b lJ sU lO qG lW rR h9 h8 h7 h6 h4 h2
          omega
      ·rw[max_eq_left (le_of_not_ge y)] at lJ
       by_cases O:(a<=(4*m))
       ·rw[max_eq_right O] at lJ
        by_cases wE:((-(zd+R))<=(-(M+T)))
        ·rw[max_eq_right wE] at c
         by_cases wF:((x-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wF] at b
          clear*-O r p l b d BT lJ sU lO qG h9 h8 h7 h6 h2
          omega
         ·rw[max_eq_left (le_of_not_ge wF)] at b
          clear*-r p l b d lJ sU lO qG lW rR h9 h8 h7 h6 h2
          omega
        ·rw[max_eq_left (le_of_not_ge wE)] at c
         by_cases wG:((x-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wG] at b
          clear*-b c d BT lJ tV BO qG lW h8 h7 h6 h5 h4 h3
          omega
         ·rw[max_eq_left (le_of_not_ge wG)] at b
          clear*-l b c d lJ tV BO qG lW rR h8 h7 h6 h3
          omega
       ·rw[max_eq_left (le_of_not_ge O)] at lJ
        by_cases wH:((-(zd+R))<=(-(M+T)))
        ·rw[max_eq_right wH] at c
         by_cases wI:((x-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wI] at b
          clear*-y b d BT lJ sU lO qG h9 h8 h7 h6 h4 h2
          omega
         ·rw[max_eq_left (le_of_not_ge wI)] at b
          clear*-y b d lJ sU lO qG lW rR h9 h8 h7 h6 h4 h2
          omega
        ·rw[max_eq_left (le_of_not_ge wH)] at c
         by_cases wJ:((x-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wJ] at b
          clear*-y b d BT lJ sU lO qG h9 h8 h7 h6 h4 h2
          omega
         ·rw[max_eq_left (le_of_not_ge wJ)] at b
          clear*-y b d lJ sU lO qG lW rR h9 h8 h7 h6 h4 h2
          omega
  ·clear My
   by_cases S:(0<=((2*m)-th))
   ·rw[max_eq_right S] at h8
    clear*-S d sU lO qG rR h9 h8 h7 h6 h5 h2 h1 h0
    omega
   ·rw[max_eq_left (le_of_not_ge S)] at h8
    clear*-d sU lO qG rR h9 h8 h7 h6 h4 h2 h1 h0
    omega
