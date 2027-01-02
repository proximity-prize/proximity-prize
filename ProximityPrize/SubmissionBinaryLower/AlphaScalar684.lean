import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500
namespace ProximityPrize.SubmissionBinaryLower.ubQ
theorem lht (o g a h yy m k Q Di R T th ep pa g1 zz e2 Z F zd:ℤ)
  (h0:(a≥0))
  (h1:(h≥0))
  (h2:((a+h)=((2*o)+yy)))
  (h3:(th=(o+(2*g))))
  (h4:(m≥0))
  (h5:(ep=((m+1)/2)))
  (h6:(k≥((2*ep)-0)))
  (h7:(Di≤((max 0 ((2*m)-th))+0)))
  (h8:((yy=0)∨(yy=1)))
  (h9:((zz=0)∨(zz=1)))
  (rR:(zd≥0))
  (lW:(o=((2*e2)+zz)))
  (qG:(Q=(e2+(2*g1))))
  (DW:(pa=(((max 0 (th-ep-a))+1)/2)))
  (BO:((ep>(th-m))→((th-m-0-a)=(2*R))))
  (Gh:((a+(2*R))≥((min ep (th-m))-0)))
  (Cl:(Q≥((o+g)-a-R-pa)))
  (mD:(g=g1))
  (lO:(F=(max a (max ((4*m)-1) (((2*m)+a)-h)))))
  (sU:((4*T)≥(-(F+1))))
  (tV:((Z>0)→((Z≤(max (-(zd+R)) (-(g1+T))))∧((4*Z)≤(max (F-(4*zd)) (-(zz+(4*T))))))))
  :(((3*Di)+(18*Z))≤((18*k)+(4*a)+(6*e2)+0)):=by
 by_cases e:(ep>(th-m))
 ·have p:=BO e
  clear BO
  by_cases r:(Z>0)
  ·obtain ⟨j,n⟩:=tV r
   clear tV
   by_cases wa:(0≤((2*m)-th))
   ·rw[max_eq_right wa] at h7
    by_cases y:(0≤(th-ep-a))
    ·rw[max_eq_right y] at DW
     by_cases wb:(ep≤(th-m))
     ·rw[min_eq_left wb] at Gh
      clear * - wb e
      lia
     ·rw[min_eq_right (le_of_not_ge wb)] at Gh
      by_cases wc:(((4*m)-1)≤(((2*m)+a)-h))
      ·rw[max_eq_right wc] at lO
       clear * - wc y e h1 h0
       lia
      ·rw[max_eq_left (le_of_not_ge wc)] at lO
       by_cases wd:(a≤((4*m)-1))
       ·rw[max_eq_right wd] at lO
        by_cases wO:((-(zd+R))≤(-(g1+T)))
        ·rw[max_eq_right wO] at j
         clear * - y j p sU lO mD Cl DW qG h7 h6 h5 h3 h0
         lia
        ·rw[max_eq_left (le_of_not_ge wO)] at j
         clear * - y j r mD Cl Gh DW qG rR h8 h7 h6 h5 h3 h2 h1 h0
         lia
       ·rw[max_eq_left (le_of_not_ge wd)] at lO
        clear * - wd y e h0
        lia
    ·rw[max_eq_left (le_of_not_ge y)] at DW
     by_cases we:(ep≤(th-m))
     ·rw[min_eq_left we] at Gh
      clear * - we e
      lia
     ·rw[min_eq_right (le_of_not_ge we)] at Gh
      by_cases B:(((4*m)-1)≤(((2*m)+a)-h))
      ·rw[max_eq_right B] at lO
       by_cases C:(a≤(((2*m)+a)-h))
       ·rw[max_eq_right C] at lO
        by_cases D:((-(zd+R))≤(-(g1+T)))
        ·rw[max_eq_right D] at j
         by_cases wf:((F-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right wf] at n
          clear * - n r p e sU lO mD Cl DW qG lW h9 h8 h7 h6 h5 h3 h2 h1
          lia
         ·rw[max_eq_left (le_of_not_ge wf)] at n
          clear * - D n r p e sU lO mD Cl DW qG rR h7 h6 h5 h3 h1 h0
          lia
        ·rw[max_eq_left (le_of_not_ge D)] at j
         by_cases wg:((F-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right wg] at n
          clear * - n r p e sU lO mD Cl DW qG lW h9 h8 h7 h6 h5 h3 h2 h1
          lia
         ·rw[max_eq_left (le_of_not_ge wg)] at n
          clear * - n r p e lO mD Cl DW qG lW rR h9 h8 h7 h6 h5 h3 h2 h1
          lia
       ·rw[max_eq_left (le_of_not_ge C)] at lO
        clear * - C p e mD Cl DW qG lW h9 h8 h5 h3 h2
        lia
      ·rw[max_eq_left (le_of_not_ge B)] at lO
       by_cases E:(a≤((4*m)-1))
       ·rw[max_eq_right E] at lO
        by_cases wh:((-(zd+R))≤(-(g1+T)))
        ·rw[max_eq_right wh] at j
         clear * - y j p sU lO mD Cl DW qG lW h9 h8 h7 h6 h5 h3 h2 h1
         lia
        ·rw[max_eq_left (le_of_not_ge wh)] at j
         clear * - B j r mD Cl Gh DW qG lW rR h9 h8 h7 h6 h5 h3 h2 h1
         lia
       ·rw[max_eq_left (le_of_not_ge E)] at lO
        clear * - E B p e mD Cl DW qG lW h9 h8 h5 h3 h2
        lia
   ·rw[max_eq_left (le_of_not_ge wa)] at h7
    clear * - wa e h5 h4
    lia
  ·clear tV
   by_cases G:(0≤((2*m)-th))
   ·rw[max_eq_right G] at h7
    by_cases H:(0≤(th-ep-a))
    ·rw[max_eq_right H] at DW
     clear * - H r p e mD Cl DW qG h8 h7 h6 h5 h3 h2 h1 h0
     lia
    ·rw[max_eq_left (le_of_not_ge H)] at DW
     clear * - r p mD Cl DW qG lW h9 h8 h7 h6 h5 h4 h3 h2 h1 h0
     lia
   ·rw[max_eq_left (le_of_not_ge G)] at h7
    clear * - G e h5 h4
    lia
 ·clear BO
  by_cases d:(Z>0)
  ·obtain ⟨c,b⟩:=tV d
   clear tV
   by_cases f:(0≤((2*m)-th))
   ·rw[max_eq_right f] at h7
    by_cases l:(0≤(th-ep-a))
    ·rw[max_eq_right l] at DW
     by_cases I:(ep≤(th-m))
     ·rw[min_eq_left I] at Gh
      by_cases u:(((4*m)-1)≤(((2*m)+a)-h))
      ·rw[max_eq_right u] at lO
       by_cases J:(a≤(((2*m)+a)-h))
       ·rw[max_eq_right J] at lO
        by_cases wi:((-(zd+R))≤(-(g1+T)))
        ·rw[max_eq_right wi] at c
         clear * - u l f c d sU lO mD h8 h5 h3 h2 h1
         lia
        ·rw[max_eq_left (le_of_not_ge wi)] at c
         clear * - l f c d mD Cl Gh DW qG rR h8 h7 h6 h5 h3 h2 h1
         lia
       ·rw[max_eq_left (le_of_not_ge J)] at lO
        by_cases wj:((-(zd+R))≤(-(g1+T)))
        ·rw[max_eq_right wj] at c
         clear * - u l f c d sU lO mD h8 h5 h4 h3 h2
         lia
        ·rw[max_eq_left (le_of_not_ge wj)] at c
         clear * - J u l f c d Gh rR h5
         lia
      ·rw[max_eq_left (le_of_not_ge u)] at lO
       by_cases z:(a≤((4*m)-1))
       ·rw[max_eq_right z] at lO
        by_cases wk:((-(zd+R))≤(-(g1+T)))
        ·rw[max_eq_right wk] at c
         by_cases wl:((F-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right wl] at b
          clear * - b c e sU lO mD lW h7 h6 h5 h4 h3 h0
          lia
         ·rw[max_eq_left (le_of_not_ge wl)] at b
          clear * - b c d e sU lO mD lW rR h9 h7 h6 h5 h3 h0
          lia
        ·rw[max_eq_left (le_of_not_ge wk)] at c
         clear * - u l f c d mD Cl Gh DW qG rR h8 h7 h6 h5 h3 h2
         lia
       ·rw[max_eq_left (le_of_not_ge z)] at lO
        by_cases wm:((-(zd+R))≤(-(g1+T)))
        ·rw[max_eq_right wm] at c
         by_cases wn:((F-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right wn] at b
          clear * - z l f b d sU lO h9 h5
          lia
         ·rw[max_eq_left (le_of_not_ge wn)] at b
          clear * - z l f b d lO rR h5
          lia
        ·rw[max_eq_left (le_of_not_ge wm)] at c
         clear * - z l f c d Gh rR h5
         lia
     ·rw[min_eq_right (le_of_not_ge I)] at Gh
      clear * - I e
      lia
    ·rw[max_eq_left (le_of_not_ge l)] at DW
     by_cases K:(ep≤(th-m))
     ·rw[min_eq_left K] at Gh
      by_cases s:(((4*m)-1)≤(((2*m)+a)-h))
      ·rw[max_eq_right s] at lO
       by_cases v:(a≤(((2*m)+a)-h))
       ·rw[max_eq_right v] at lO
        by_cases L:((-(zd+R))≤(-(g1+T)))
        ·rw[max_eq_right L] at c
         by_cases wo:((F-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right wo] at b
          clear * - b d e sU lO lW h9 h8 h7 h6 h5 h4 h2 h1
          lia
         ·rw[max_eq_left (le_of_not_ge wo)] at b
          clear * - b d e lO lW rR h9 h8 h7 h6 h5 h4 h2 h1
          lia
        ·rw[max_eq_left (le_of_not_ge L)] at c
         by_cases M:((F-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right M] at b
          clear * - M L f b c lO mD Gh lW rR h9 h8 h7 h6 h5 h3 h2 h1
          lia
         ·rw[max_eq_left (le_of_not_ge M)] at b
          clear * - b d e lO lW rR h9 h8 h7 h6 h5 h4 h2 h1
          lia
       ·rw[max_eq_left (le_of_not_ge v)] at lO
        by_cases N:((-(zd+R))≤(-(g1+T)))
        ·rw[max_eq_right N] at c
         by_cases wp:((F-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right wp] at b
          clear * - v b d e sU lO lW h9 h8 h7 h6 h5 h4 h2
          lia
         ·rw[max_eq_left (le_of_not_ge wp)] at b
          clear * - v b d e lO lW rR h9 h8 h7 h6 h5 h4 h2
          lia
        ·rw[max_eq_left (le_of_not_ge N)] at c
         by_cases O:((F-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right O] at b
          clear * - O N v s f b lO mD Gh lW rR h9 h8 h7 h6 h5 h3 h2
          lia
         ·rw[max_eq_left (le_of_not_ge O)] at b
          clear * - v b d e lO lW rR h9 h8 h7 h6 h5 h4 h2
          lia
      ·rw[max_eq_left (le_of_not_ge s)] at lO
       by_cases P:(a≤((4*m)-1))
       ·rw[max_eq_right P] at lO
        by_cases wq:((-(zd+R))≤(-(g1+T)))
        ·rw[max_eq_right wq] at c
         by_cases wr:((F-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right wr] at b
          clear * - b c e sU lO mD lW h7 h6 h5 h4 h3 h0
          lia
         ·rw[max_eq_left (le_of_not_ge wr)] at b
          clear * - l b c d e sU lO mD lW rR h9 h7 h6 h5 h3
          lia
        ·rw[max_eq_left (le_of_not_ge wq)] at c
         clear * - P s c d mD Cl Gh DW qG rR h8 h7 h6 h5 h3 h2
         lia
       ·rw[max_eq_left (le_of_not_ge P)] at lO
        by_cases ws:((-(zd+R))≤(-(g1+T)))
        ·rw[max_eq_right ws] at c
         by_cases wt:((F-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right wt] at b
          clear * - s b d e sU lO lW h9 h8 h7 h6 h5 h4 h2
          lia
         ·rw[max_eq_left (le_of_not_ge wt)] at b
          clear * - s b d e lO lW rR h9 h8 h7 h6 h5 h4 h2
          lia
        ·rw[max_eq_left (le_of_not_ge ws)] at c
         clear * - s c d mD Cl Gh DW qG rR h8 h7 h6 h5 h4 h3 h2
         lia
     ·rw[min_eq_right (le_of_not_ge K)] at Gh
      clear * - K e
      lia
   ·rw[max_eq_left (le_of_not_ge f)] at h7
    by_cases q:(0≤(th-ep-a))
    ·rw[max_eq_right q] at DW
     by_cases S:(ep≤(th-m))
     ·rw[min_eq_left S] at Gh
      by_cases w:(((4*m)-1)≤(((2*m)+a)-h))
      ·rw[max_eq_right w] at lO
       by_cases A:(a≤(((2*m)+a)-h))
       ·rw[max_eq_right A] at lO
        by_cases wu:((-(zd+R))≤(-(g1+T)))
        ·rw[max_eq_right wu] at c
         clear * - q f c d sU lO mD lW h9 h8 h7 h6 h5 h3 h2 h1
         lia
        ·rw[max_eq_left (le_of_not_ge wu)] at c
         by_cases wv:((F-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right wv] at b
          clear * - b d sU lO lW h9 h8 h7 h6 h5 h4 h2 h1
          lia
         ·rw[max_eq_left (le_of_not_ge wv)] at b
          clear * - b d lO lW rR h9 h8 h7 h6 h5 h4 h2 h1
          lia
       ·rw[max_eq_left (le_of_not_ge A)] at lO
        by_cases ww:((-(zd+R))≤(-(g1+T)))
        ·rw[max_eq_right ww] at c
         clear * - w q c d sU lO mD lW h9 h8 h7 h6 h5 h4 h3 h2
         lia
        ·rw[max_eq_left (le_of_not_ge ww)] at c
         by_cases wx:((F-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right wx] at b
          clear * - A b d sU lO lW h9 h8 h7 h6 h5 h4 h2
          lia
         ·rw[max_eq_left (le_of_not_ge wx)] at b
          clear * - A b d lO lW rR h9 h8 h7 h6 h5 h4 h2
          lia
      ·rw[max_eq_left (le_of_not_ge w)] at lO
       by_cases U:(a≤((4*m)-1))
       ·rw[max_eq_right U] at lO
        by_cases wy:((-(zd+R))≤(-(g1+T)))
        ·rw[max_eq_right wy] at c
         by_cases wz:((F-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right wz] at b
          clear * - b c e sU lO mD lW h7 h6 h5 h4 h3 h0
          lia
         ·rw[max_eq_left (le_of_not_ge wz)] at b
          clear * - f b c d sU lO mD lW rR h9 h7 h6 h5 h3 h0
          lia
        ·rw[max_eq_left (le_of_not_ge wy)] at c
         clear * - U w c d Gh lW rR h9 h8 h7 h6 h5 h2
         lia
       ·rw[max_eq_left (le_of_not_ge U)] at lO
        by_cases wA:((-(zd+R))≤(-(g1+T)))
        ·rw[max_eq_right wA] at c
         by_cases wB:((F-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right wB] at b
          clear * - q b c d sU lO mD lW h9 h7 h6 h5 h4 h3
          lia
         ·rw[max_eq_left (le_of_not_ge wB)] at b
          clear * - q b c d sU lO mD lW rR h9 h7 h6 h5 h4 h3
          lia
        ·rw[max_eq_left (le_of_not_ge wA)] at c
         by_cases wC:((F-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right wC] at b
          clear * - w b d sU lO lW h9 h8 h7 h6 h5 h4 h2
          lia
         ·rw[max_eq_left (le_of_not_ge wC)] at b
          clear * - w b d lO lW rR h9 h8 h7 h6 h5 h4 h2
          lia
     ·rw[min_eq_right (le_of_not_ge S)] at Gh
      clear * - S e
      lia
    ·rw[max_eq_left (le_of_not_ge q)] at DW
     by_cases V:(ep≤(th-m))
     ·rw[min_eq_left V] at Gh
      by_cases t:(((4*m)-1)≤(((2*m)+a)-h))
      ·rw[max_eq_right t] at lO
       by_cases x:(a≤(((2*m)+a)-h))
       ·rw[max_eq_right x] at lO
        by_cases wD:((-(zd+R))≤(-(g1+T)))
        ·rw[max_eq_right wD] at c
         by_cases wE:((F-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right wE] at b
          clear * - b d sU lO lW h9 h8 h7 h6 h5 h4 h2 h1
          lia
         ·rw[max_eq_left (le_of_not_ge wE)] at b
          clear * - b d lO lW rR h9 h8 h7 h6 h5 h4 h2 h1
          lia
        ·rw[max_eq_left (le_of_not_ge wD)] at c
         by_cases wF:((F-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right wF] at b
          clear * - b d sU lO lW h9 h8 h7 h6 h5 h4 h2 h1
          lia
         ·rw[max_eq_left (le_of_not_ge wF)] at b
          clear * - b d lO lW rR h9 h8 h7 h6 h5 h4 h2 h1
          lia
       ·rw[max_eq_left (le_of_not_ge x)] at lO
        by_cases wG:((-(zd+R))≤(-(g1+T)))
        ·rw[max_eq_right wG] at c
         by_cases wH:((F-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right wH] at b
          clear * - x b d sU lO lW h9 h8 h7 h6 h5 h4 h2
          lia
         ·rw[max_eq_left (le_of_not_ge wH)] at b
          clear * - x b d lO lW rR h9 h8 h7 h6 h5 h4 h2
          lia
        ·rw[max_eq_left (le_of_not_ge wG)] at c
         by_cases wI:((F-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right wI] at b
          clear * - x b d sU lO lW h9 h8 h7 h6 h5 h4 h2
          lia
         ·rw[max_eq_left (le_of_not_ge wI)] at b
          clear * - x b d lO lW rR h9 h8 h7 h6 h5 h4 h2
          lia
      ·rw[max_eq_left (le_of_not_ge t)] at lO
       by_cases W:(a≤((4*m)-1))
       ·rw[max_eq_right W] at lO
        by_cases wJ:((-(zd+R))≤(-(g1+T)))
        ·rw[max_eq_right wJ] at c
         by_cases wK:((F-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right wK] at b
          clear * - b c e sU lO mD lW h7 h6 h5 h4 h3 h0
          lia
         ·rw[max_eq_left (le_of_not_ge wK)] at b
          clear * - q f b c d sU lO mD lW rR h9 h7 h6 h5 h3
          lia
        ·rw[max_eq_left (le_of_not_ge wJ)] at c
         clear * - W t q f c Gh lW rR h9 h8 h7 h6 h5 h2
         lia
       ·rw[max_eq_left (le_of_not_ge W)] at lO
        by_cases i:((-(zd+R))≤(-(g1+T)))
        ·rw[max_eq_right i] at c
         by_cases wL:((F-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right wL] at b
          clear * - t b d sU lO lW h9 h8 h7 h6 h5 h4 h2
          lia
         ·rw[max_eq_left (le_of_not_ge wL)] at b
          clear * - t b d lO lW rR h9 h8 h7 h6 h5 h4 h2
          lia
        ·rw[max_eq_left (le_of_not_ge i)] at c
         by_cases wM:((F-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right wM] at b
          clear * - i t q b sU lO mD Cl DW qG lW rR h9 h8 h7 h6 h5 h3 h2 h0
          lia
         ·rw[max_eq_left (le_of_not_ge wM)] at b
          clear * - t b d lO lW rR h9 h8 h7 h6 h5 h4 h2
          lia
     ·rw[min_eq_right (le_of_not_ge V)] at Gh
      clear * - V e
      lia
  ·clear tV
   by_cases wN:(0≤((2*m)-th))
   ·rw[max_eq_right wN] at h7
    clear * - d e lW h9 h8 h7 h6 h5 h4 h2 h1 h0
    lia
   ·rw[max_eq_left (le_of_not_ge wN)] at h7
    clear * - d lW h9 h8 h7 h6 h5 h4 h2 h1 h0
    lia
end ubQ
end SubmissionBinaryLower
end ProximityPrize
end

section
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500
namespace ProximityPrize.SubmissionBinaryLower.ubQ
theorem lhq (o g a h yy m k Q Di R T th ep pa g1 zz e2 Z V zd:ℤ)
  (h0:(a≥0))
  (h1:(h≥0))
  (h2:((a+h)=((2*o)+yy)))
  (h3:(th=(o+(2*g))))
  (h4:(m≥0))
  (h5:(ep=((m+1)/2)))
  (h6:(k≥((2*ep)-0)))
  (h7:(Di≤((max 0 ((2*m)-th))+0)))
  (h8:((zz=0)∨(zz=1)))
  (h9:(zd≥0))
  (rR:(o=((2*e2)+zz)))
  (lW:(Q=(e2+(2*g1))))
  (qG:(pa=(((max 0 (th-ep-a))+1)/2)))
  (DW:((ep>(th-m))→((th-m-0-a)=(2*R))))
  (BO:((a+(2*R))≥((min ep (th-m))-0)))
  (Gh:(Q≥((o+g)-a-R-pa)))
  (Cl:(g=g1))
  (mD:(yy=zz))
  (lO:(V=(max a (max (4*m) (((2*m)+a)-h)))))
  (sU:((4*T)≥(-(V+1))))
  (tV:((Z>0)→((Z≤(max (-(zd+R)) (-(g1+T))))∧((4*Z)≤(max (V-(4*zd)) (-(zz+(4*T))))))))
  :(((3*Di)+(18*Z))≤((18*k)+(4*a)+(6*e2)+0)):=by
 by_cases e:(ep>(th-m))
 ·have l:=DW e
  clear DW
  by_cases v:(Z>0)
  ·obtain ⟨f,n⟩:=tV v
   clear tV
   by_cases W:(0≤((2*m)-th))
   ·rw[max_eq_right W] at h7
    by_cases w:(0≤(th-ep-a))
    ·rw[max_eq_right w] at qG
     by_cases i:(ep≤(th-m))
     ·rw[min_eq_left i] at BO
      clear * - i e
      lia
     ·rw[min_eq_right (le_of_not_ge i)] at BO
      by_cases F:((4*m)≤(((2*m)+a)-h))
      ·rw[max_eq_right F] at lO
       clear * - F w e h1 h0
       lia
      ·rw[max_eq_left (le_of_not_ge F)] at lO
       by_cases wa:(a≤(4*m))
       ·rw[max_eq_right wa] at lO
        by_cases wL:((-(zd+R))≤(-(g1+T)))
        ·rw[max_eq_right wL] at f
         clear * - f l sU lO mD Cl Gh qG lW rR h8 h7 h6 h5 h3 h2 h1 h0
         have tB: -m≤ T:=by
          clear * - lO sU
          lia
         have qB:m+ep-1≤2*e2+6*g:=by
          clear * - l Gh qG lW Cl h3
          lia
         by_cases e0:e2=0
         ·by_cases z0:zz=0
          ·have am:a=0:=by
            clear * - rR h2 h1 h0 mD e0 z0
            lia
           have mE:m=2*(g-R):=by
            clear * - l h3 rR e0 z0 am
            lia
           have cB:m+ep≤6*g:=by
            clear * - mE h5 qB e0
            lia
           lia
          ·by_cases am:a=0
           ·have wM:m%2=1:=by
             clear * - l h3 rR h8 e0 z0 am mD h2 h0 h1
             lia
            lia
           ·lia
         ·lia
        ·rw[max_eq_left (le_of_not_ge wL)] at f
         clear * - w f v mD BO rR h9 h8 h7 h6 h5 h2 h1 h0
         lia
       ·rw[max_eq_left (le_of_not_ge wa)] at lO
        clear * - wa w e h0
        lia
    ·rw[max_eq_left (le_of_not_ge w)] at qG
     by_cases wb:(ep≤(th-m))
     ·rw[min_eq_left wb] at BO
      clear * - wb e
      lia
     ·rw[min_eq_right (le_of_not_ge wb)] at BO
      by_cases C:((4*m)≤(((2*m)+a)-h))
      ·rw[max_eq_right C] at lO
       by_cases D:(a≤(((2*m)+a)-h))
       ·rw[max_eq_right D] at lO
        by_cases E:((-(zd+R))≤(-(g1+T)))
        ·rw[max_eq_right E] at f
         by_cases wc:((V-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right wc] at n
          clear * - n f l e sU lO mD Cl Gh qG lW rR h7 h6 h5 h3 h2 h1
          lia
         ·rw[max_eq_left (le_of_not_ge wc)] at n
          clear * - E n f l e sU lO mD Cl Gh qG lW rR h7 h6 h5 h3 h2 h1
          lia
        ·rw[max_eq_left (le_of_not_ge E)] at f
         by_cases wd:((V-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right wd] at n
          clear * - n f v l e sU lO mD Cl Gh qG lW rR h9 h7 h6 h5 h3 h2 h1
          lia
         ·rw[max_eq_left (le_of_not_ge wd)] at n
          clear * - n v l e lO mD Cl Gh qG lW rR h9 h8 h7 h6 h5 h3 h2 h1
          lia
       ·rw[max_eq_left (le_of_not_ge D)] at lO
        clear * - D l e mD Cl Gh qG lW rR h5 h3 h2
        lia
      ·rw[max_eq_left (le_of_not_ge C)] at lO
       by_cases G:(a≤(4*m))
       ·rw[max_eq_right G] at lO
        by_cases we:((-(zd+R))≤(-(g1+T)))
        ·rw[max_eq_right we] at f
         clear * - w f l sU lO mD Cl Gh qG lW rR h7 h6 h5 h3 h2 h1
         lia
        ·rw[max_eq_left (le_of_not_ge we)] at f
         clear * - C f v mD Cl Gh BO qG lW rR h9 h8 h7 h6 h5 h3 h2 h1
         lia
       ·rw[max_eq_left (le_of_not_ge G)] at lO
        clear * - G C l e mD Cl Gh qG lW rR h5 h3 h2
        lia
   ·rw[max_eq_left (le_of_not_ge W)] at h7
    clear * - W e h5 h4
    lia
  ·clear tV
   by_cases H:(0≤((2*m)-th))
   ·rw[max_eq_right H] at h7
    by_cases y:(0≤(th-ep-a))
    ·rw[max_eq_right y] at qG
     clear * - y v e mD rR h8 h7 h6 h5 h2 h1 h0
     lia
    ·rw[max_eq_left (le_of_not_ge y)] at qG
     clear * - y v l e mD Cl Gh qG lW rR h8 h7 h6 h5 h3 h2 h1
     lia
   ·rw[max_eq_left (le_of_not_ge H)] at h7
    clear * - H e h5 h4
    lia
 ·clear DW
  by_cases d:(Z>0)
  ·obtain ⟨c,b⟩:=tV d
   clear tV
   by_cases j:(0≤((2*m)-th))
   ·rw[max_eq_right j] at h7
    by_cases p:(0≤(th-ep-a))
    ·rw[max_eq_right p] at qG
     by_cases I:(ep≤(th-m))
     ·rw[min_eq_left I] at BO
      by_cases z:((4*m)≤(((2*m)+a)-h))
      ·rw[max_eq_right z] at lO
       by_cases J:(a≤(((2*m)+a)-h))
       ·rw[max_eq_right J] at lO
        by_cases wf:((-(zd+R))≤(-(g1+T)))
        ·rw[max_eq_right wf] at c
         clear * - p c d sU lO mD Cl rR h8 h7 h6 h5 h3 h2 h1 h0
         lia
        ·rw[max_eq_left (le_of_not_ge wf)] at c
         clear * - z p j c d BO h9 h5 h1
         lia
       ·rw[max_eq_left (le_of_not_ge J)] at lO
        clear * - J z p j h5 h4
        lia
      ·rw[max_eq_left (le_of_not_ge z)] at lO
       by_cases K:(a≤(4*m))
       ·rw[max_eq_right K] at lO
        by_cases wg:((-(zd+R))≤(-(g1+T)))
        ·rw[max_eq_right wg] at c
         by_cases wh:((V-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right wh] at b
          clear * - b c d e sU lO Cl rR h8 h7 h6 h5 h3 h0
          lia
         ·rw[max_eq_left (le_of_not_ge wh)] at b
          clear * - b c d e sU lO Cl rR h9 h8 h7 h6 h5 h3 h0
          lia
        ·rw[max_eq_left (le_of_not_ge wg)] at c
         clear * - p j c d mD BO rR h9 h8 h7 h6 h5 h2 h1
         lia
       ·rw[max_eq_left (le_of_not_ge K)] at lO
        clear * - K p j h5 h4
        lia
     ·rw[min_eq_right (le_of_not_ge I)] at BO
      clear * - I e
      lia
    ·rw[max_eq_left (le_of_not_ge p)] at qG
     by_cases L:(ep≤(th-m))
     ·rw[min_eq_left L] at BO
      by_cases t:((4*m)≤(((2*m)+a)-h))
      ·rw[max_eq_right t] at lO
       by_cases x:(a≤(((2*m)+a)-h))
       ·rw[max_eq_right x] at lO
        by_cases M:((-(zd+R))≤(-(g1+T)))
        ·rw[max_eq_right M] at c
         by_cases wi:((V-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right wi] at b
          clear * - b d e sU lO mD rR h8 h7 h6 h5 h4 h2 h1
          lia
         ·rw[max_eq_left (le_of_not_ge wi)] at b
          clear * - b d e lO mD rR h9 h8 h7 h6 h5 h4 h2 h1
          lia
        ·rw[max_eq_left (le_of_not_ge M)] at c
         by_cases wj:((V-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right wj] at b
          clear * - M b d sU lO mD Cl Gh BO qG lW rR h9 h7 h6 h5 h4 h3 h2 h1
          lia
         ·rw[max_eq_left (le_of_not_ge wj)] at b
          clear * - b d e lO mD rR h9 h8 h7 h6 h5 h4 h2 h1
          lia
       ·rw[max_eq_left (le_of_not_ge x)] at lO
        by_cases wk:((-(zd+R))≤(-(g1+T)))
        ·rw[max_eq_right wk] at c
         by_cases wl:((V-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right wl] at b
          clear * - x b d e sU lO mD rR h8 h7 h6 h5 h4 h2
          lia
         ·rw[max_eq_left (le_of_not_ge wl)] at b
          clear * - b d e lO mD rR h9 h8 h7 h6 h5 h4 h2 h1
          lia
        ·rw[max_eq_left (le_of_not_ge wk)] at c
         by_cases wm:((V-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right wm] at b
          clear * - x b c d e sU lO mD Cl Gh qG lW rR h9 h7 h6 h5 h4 h3 h2
          lia
         ·rw[max_eq_left (le_of_not_ge wm)] at b
          clear * - x b d e lO mD rR h9 h8 h7 h6 h5 h4 h2
          lia
      ·rw[max_eq_left (le_of_not_ge t)] at lO
       by_cases N:(a≤(4*m))
       ·rw[max_eq_right N] at lO
        by_cases wn:((-(zd+R))≤(-(g1+T)))
        ·rw[max_eq_right wn] at c
         by_cases wo:((V-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right wo] at b
          clear * - p b e sU lO mD rR h7 h6 h5 h4 h2 h1
          lia
         ·rw[max_eq_left (le_of_not_ge wo)] at b
          clear * - p b d e lO mD rR h9 h8 h7 h6 h5 h2 h1
          lia
        ·rw[max_eq_left (le_of_not_ge wn)] at c
         clear * - t j c d mD Cl Gh BO qG lW rR h9 h8 h7 h6 h5 h3 h2
         lia
       ·rw[max_eq_left (le_of_not_ge N)] at lO
        by_cases wp:((-(zd+R))≤(-(g1+T)))
        ·rw[max_eq_right wp] at c
         by_cases wq:((V-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right wq] at b
          clear * - t p b e sU lO mD rR h7 h6 h5 h4 h2
          lia
         ·rw[max_eq_left (le_of_not_ge wq)] at b
          clear * - t b d e lO mD rR h9 h8 h7 h6 h5 h4 h2
          lia
        ·rw[max_eq_left (le_of_not_ge wp)] at c
         clear * - N t j c d mD Cl Gh qG lW rR h9 h8 h7 h6 h5 h3 h2
         lia
     ·rw[min_eq_right (le_of_not_ge L)] at BO
      clear * - L e
      lia
   ·rw[max_eq_left (le_of_not_ge j)] at h7
    by_cases q:(0≤(th-ep-a))
    ·rw[max_eq_right q] at qG
     by_cases O:(ep≤(th-m))
     ·rw[min_eq_left O] at BO
      by_cases r:((4*m)≤(((2*m)+a)-h))
      ·rw[max_eq_right r] at lO
       by_cases A:(a≤(((2*m)+a)-h))
       ·rw[max_eq_right A] at lO
        by_cases wr:((-(zd+R))≤(-(g1+T)))
        ·rw[max_eq_right wr] at c
         clear * - q j c sU lO mD Cl rR h7 h6 h5 h4 h3 h2 h1
         lia
        ·rw[max_eq_left (le_of_not_ge wr)] at c
         by_cases ws:((V-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right ws] at b
          clear * - b d sU lO mD rR h8 h7 h6 h5 h4 h2 h1
          lia
         ·rw[max_eq_left (le_of_not_ge ws)] at b
          clear * - b d lO mD rR h9 h8 h7 h6 h5 h4 h2 h1
          lia
       ·rw[max_eq_left (le_of_not_ge A)] at lO
        by_cases wt:((-(zd+R))≤(-(g1+T)))
        ·rw[max_eq_right wt] at c
         clear * - r q c d sU lO mD Cl rR h8 h7 h6 h5 h4 h3 h2
         lia
        ·rw[max_eq_left (le_of_not_ge wt)] at c
         by_cases wu:((V-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right wu] at b
          clear * - A b d sU lO mD rR h8 h7 h6 h5 h4 h2
          lia
         ·rw[max_eq_left (le_of_not_ge wu)] at b
          clear * - A b d lO mD rR h9 h8 h7 h6 h5 h4 h2
          lia
      ·rw[max_eq_left (le_of_not_ge r)] at lO
       by_cases B:(a≤(4*m))
       ·rw[max_eq_right B] at lO
        by_cases wv:((-(zd+R))≤(-(g1+T)))
        ·rw[max_eq_right wv] at c
         by_cases ww:((V-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right ww] at b
          clear * - j b c d sU lO Cl rR h8 h7 h6 h5 h3 h0
          lia
         ·rw[max_eq_left (le_of_not_ge ww)] at b
          clear * - b lO mD rR h9 h8 h7 h6 h5 h2 h1 h0
          lia
        ·rw[max_eq_left (le_of_not_ge wv)] at c
         clear * - B r c d mD BO rR h9 h8 h7 h6 h5 h2
         lia
       ·rw[max_eq_left (le_of_not_ge B)] at lO
        by_cases wx:((-(zd+R))≤(-(g1+T)))
        ·rw[max_eq_right wx] at c
         by_cases wy:((V-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right wy] at b
          clear * - B r b sU lO mD rR h7 h6 h5 h4 h2
          lia
         ·rw[max_eq_left (le_of_not_ge wy)] at b
          clear * - b d lO mD rR h9 h8 h7 h6 h5 h4 h2 h1
          lia
        ·rw[max_eq_left (le_of_not_ge wx)] at c
         by_cases wz:((V-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right wz] at b
          clear * - r b c d sU lO mD BO rR h9 h7 h6 h5 h4 h2
          lia
         ·rw[max_eq_left (le_of_not_ge wz)] at b
          clear * - r b d lO mD rR h9 h8 h7 h6 h5 h4 h2
          lia
     ·rw[min_eq_right (le_of_not_ge O)] at BO
      clear * - O e
      lia
    ·rw[max_eq_left (le_of_not_ge q)] at qG
     by_cases P:(ep≤(th-m))
     ·rw[min_eq_left P] at BO
      by_cases s:((4*m)≤(((2*m)+a)-h))
      ·rw[max_eq_right s] at lO
       by_cases u:(a≤(((2*m)+a)-h))
       ·rw[max_eq_right u] at lO
        by_cases wA:((-(zd+R))≤(-(g1+T)))
        ·rw[max_eq_right wA] at c
         by_cases wB:((V-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right wB] at b
          clear * - b d sU lO mD rR h8 h7 h6 h5 h4 h2 h1
          lia
         ·rw[max_eq_left (le_of_not_ge wB)] at b
          clear * - b d lO mD rR h9 h8 h7 h6 h5 h4 h2 h1
          lia
        ·rw[max_eq_left (le_of_not_ge wA)] at c
         by_cases wC:((V-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right wC] at b
          clear * - b sU lO mD rR h7 h6 h5 h4 h2 h1 h0
          lia
         ·rw[max_eq_left (le_of_not_ge wC)] at b
          clear * - b d lO mD rR h9 h8 h7 h6 h5 h4 h2 h1
          lia
       ·rw[max_eq_left (le_of_not_ge u)] at lO
        by_cases S:((-(zd+R))≤(-(g1+T)))
        ·rw[max_eq_right S] at c
         by_cases wD:((V-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right wD] at b
          clear * - u b d sU lO mD rR h8 h7 h6 h5 h4 h2
          lia
         ·rw[max_eq_left (le_of_not_ge wD)] at b
          clear * - u b d lO mD rR h9 h8 h7 h6 h5 h4 h2
          lia
        ·rw[max_eq_left (le_of_not_ge S)] at c
         by_cases wE:((V-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right wE] at b
          clear * - S u q b d sU lO mD Cl BO rR h9 h7 h6 h5 h4 h3 h2
          lia
         ·rw[max_eq_left (le_of_not_ge wE)] at b
          clear * - u b d lO mD rR h9 h8 h7 h6 h5 h4 h2
          lia
      ·rw[max_eq_left (le_of_not_ge s)] at lO
       by_cases U:(a≤(4*m))
       ·rw[max_eq_right U] at lO
        by_cases wF:((-(zd+R))≤(-(g1+T)))
        ·rw[max_eq_right wF] at c
         by_cases wG:((V-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right wG] at b
          clear * - q b e sU lO mD rR h7 h6 h5 h4 h2 h1
          lia
         ·rw[max_eq_left (le_of_not_ge wG)] at b
          clear * - q j b c d sU lO Cl rR h9 h8 h7 h6 h5 h3
          lia
        ·rw[max_eq_left (le_of_not_ge wF)] at c
         clear * - U s c d mD BO rR h9 h8 h7 h6 h5 h2
         lia
       ·rw[max_eq_left (le_of_not_ge U)] at lO
        by_cases wH:((-(zd+R))≤(-(g1+T)))
        ·rw[max_eq_right wH] at c
         by_cases wI:((V-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right wI] at b
          clear * - s q j b sU lO mD rR h7 h6 h5 h4 h2
          lia
         ·rw[max_eq_left (le_of_not_ge wI)] at b
          clear * - s b d lO mD rR h9 h8 h7 h6 h5 h4 h2
          lia
        ·rw[max_eq_left (le_of_not_ge wH)] at c
         by_cases wJ:((V-(4*zd))≤(-(zz+(4*T))))
         ·rw[max_eq_right wJ] at b
          clear * - s b c d sU lO mD BO rR h9 h7 h6 h5 h4 h2
          lia
         ·rw[max_eq_left (le_of_not_ge wJ)] at b
          clear * - s b d lO mD rR h9 h8 h7 h6 h5 h4 h2
          lia
     ·rw[min_eq_right (le_of_not_ge P)] at BO
      clear * - P e
      lia
  ·clear tV
   by_cases wK:(0≤((2*m)-th))
   ·rw[max_eq_right wK] at h7
    clear * - d e mD rR h8 h7 h6 h5 h4 h2 h1 h0
    lia
   ·rw[max_eq_left (le_of_not_ge wK)] at h7
    clear * - d mD rR h8 h7 h6 h5 h4 h2 h1 h0
    lia
end ubQ
end SubmissionBinaryLower
end ProximityPrize
end

section
section
namespace ProximityPrize.SubmissionBinaryLower.ujB
section
set_option maxHeartbeats 350000
set_option maxRecDepth 4600
private theorem u7z (x h:ℤ) (c:0≤x) (b:0≤h) :
  (max 0 (x-h)+1)/2≤x:=by
 rcases le_total 0 (x-h) with a | a
 ·rw[max_eq_right a]; omega
 ·rw[max_eq_left a]; omega
private theorem lPh (b c l d a p2 g o k C i e f : ℤ)
  (j : (i=0∧c=0∧a=0)∨(i=0∧c=1∧a=1)∨(i=1∧c=0∧a=1)∨(i=1∧c=1∧a=0))
  (m : g=0∨g=1) (n : k=0∨k=1)
  (u : b+p2≤C) (v : b+o≤C)
  (w : 2*(b+2*p2+g) ≥ 2*(2*l+c)+(2*d+a)-(2*b+c)-i+2*e)
  (x : 2*(b+2*o+k) ≥ 2*(2*l+c)+(2*b+c)+i-(2*d+a)+2*f)
  (r : 4*(2*l+c)+2*(2*b+c)+a > (b+2*p2+g)+6*C+i+(2*d+a))
  (z : -i≤2*b+c) (y : 0≤2*d+a) (A : 0<2*l+c)
  (s : 0≤b+2*p2+g) (p : b≤b+2*p2+g) (q : b≤b+2*o+k)
  (t : 2*d+a≤2*(2*b+c)+1+i)
  (extra : (e=1∧f=1∧0<2*d+a) ∨ (e=0∧f=1∧0<2*d+a∧2*(2*b+c)+i≤2*d+a) ∨
           (e=1∧f=0∧2*d+a=0) ∨ (e=0∧f=0∧2*d+a=0∧2*(2*b+c)+i≤2*d+a) ∨
           (e=0∧f=0∧(2*d+a≤i-c∨2*(2*b+c)+i+c≤2*d+a))) : False := by
 rcases j with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
 rcases m with rfl|rfl <;> rcases n with rfl|rfl <;>
 rcases extra with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_,_⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,_,_⟩|⟨rfl,rfl,h|h⟩ <;> lia

theorem lPg (i o g a h y m k P Q C Di R:ℤ)
  (site:i=0∨i=1)
  (orders : -i≤o∧0≤g∧0≤a ∧ -i≤h ∧
   a+h=2*o+y∧0≤y∧y≤1)
  (plane:let th:=o+2*g
       0 ≤ m∧m≤2*th∧2*((m+1)/2)-2*i≤k ∧
        Di ≤ max 0 (2*m-th)+2*i)
  (payers:0≤P∧o/2≤P∧o/2≤Q ∧
   o/2+(P-o/2)/2≤C∧o/2+(Q-o/2)/2≤C)
  (oddMin:min P Q≤o/2+2*g)
  (OY:let th:=o+2*g
      let e:=(m+1)/2
      th < m → th-m-i-a=2*R ∧
       g-i-R-(max 0 (th-e-h-i)+1)/2≤P ∧
       o+g-a-R-(max 0 (th-e-a)+1)/2≤Q)
  (neg:o = -1 → a=0 → k= -2 → Di=2 → False)
  (pos:i=0 → o=1 → a≤1 → k=0 → Di=0 → False)
  (b:ℤ) (allow:0≤ b∧b≤ i) (one:b=1 → o=1 → k= -2 → Di=2 → 2≤ a) :
  4*Di+2*o+a%2≤4*k+P+6*C+18*i+a-b:=by
 dsimp only at plane OY
 rcases orders with ⟨ho,hg,ha,hh,hah,hy,hy'⟩
 rcases plane with ⟨hm,hm',hk,hl⟩
 rcases payers with ⟨hp,hp',hq,hcp,hcq⟩
 by_cases deep:o+2*g < m
 ·let sig:=m-(o+2*g)
  let x:=o+2*g-(m+1)/2
  let e:=2*((m+1)/2)-m
  obtain ⟨hr,hb,hw⟩:=OY deep
  have hx:0≤x:=by dsimp[x]; clear * - hm hm'; lia
  have he:e=0∨e=1:=by dsimp[e]; clear * - m; lia
  have hB:=u7z x (h+i) hx (by linarith only[hh])
  rw[show x-(h+i)=x-h-i by ring] at hB
  have hA:=u7z x a hx ha
  change g-i-R-(max 0 (x-h-i)+1)/2≤P at hb
  change o+g-a-R-(max 0 (x-a)+1)/2≤Q at hw
  have ht:o+2*g=sig+2*x+e:=by dsimp[x,sig,e]; ring
  have hr':2*R = -sig-i-a:=by dsimp[sig]; linarith only[hr]
  have hP:2*sig+a+e-o-i≤2*P:=by linarith only[hr',ht,hB,hb]
  have hQ:2*sig+o+e+i-a≤2*Q:=by linarith only[hr',ht,hA,hw]
  have hpos:0≤2*m-(o+2*g):=by linarith only[deep,hm]
  rw[max_eq_right hpos] at hl
  have extra:0<a → 0<x → 2*sig+o+e+i-a+2≤2*Q:=by
   intro ap xp
   have hpa:(max 0 (x-a)+1)/2≤x-1:=by clear * - ap xp; lia
   linarith only[hr',ht,hpa,hw]
  have moreP:0<h+i → 0<x → 2*sig+a+e-o-i+2≤2*P:=by
   intro ap xp
   have hpb:(max 0 (x-h-i)+1)/2≤x-1:=by clear * - ap xp; lia
   linarith only[hr',ht,hpb,hb]
  have hs:0<sig:=by clear * - deep sig; unfold sig; lia
  have core:4*sig+2*o+a%2≤P+6*C+i+a+4*e:=by
   have hcq':2*Q+o-3≤4*C:=by
    have h1:o-1≤2*(o/2):=by clear * -; lia
    have h2:Q-o/2-1≤2*((Q-o/2)/2):=by clear * -; lia
    linarith only[hcq,h1,h2]
   have hcapQ:4*C≥2*sig+2*o+e+i-a-3:=by linarith only[hcq',hQ]
   by_contra jR
   have e0:e=0:=by
    rcases he with e0|e1
    · exact e0
    · have ha2 : a % 2 ≤ 1 := by clear * -; lia
      have hi0 : 0 ≤ i := by rcases site with rfl|rfl <;> norm_num
      linarith only [hcapQ, hP, jR, ho, hi0, ha2, e1]
   have os:o%2=sig%2:=Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (by
    rw[show o-sig=2*(x-g) by linarith only[ht,e0]]; exact Int.mul_emod_right 2 _)
   have ap:a%2=(sig+i)%2:=Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (by
    rw[show a-(sig+i)=2*(-R-sig-i) by linarith only[hr']]; exact Int.mul_emod_right 2 _)
   have hpar : (i=0∧o%2=0∧a%2=0)∨(i=0∧o%2=1∧a%2=1)∨(i=1∧o%2=0∧a%2=1)∨(i=1∧o%2=1∧a%2=0) := by
    have ho2:o%2=0∨o%2=1:=by clear * -; lia
    have ha2:a%2=0∨a%2=1:=by clear * -; lia
    have hs2:sig%2=o%2:=os.symm
    rcases site with rfl|rfl
    · rw[add_zero,hs2] at ap; rcases ho2 with h1|h1 <;> [left; (right; left)] <;> exact ⟨rfl,h1,ap.trans h1⟩
    · have hsi:(sig+1)%2=1-o%2:=by
       have : (sig+1)%2=(sig%2+1)%2 := Int.add_emod sig 1 2
       rw[this,hs2]; rcases ho2 with h1|h1 <;> rw[h1] <;> decide
      rw[hsi] at ap
      obtain h1|h1:=ho2
      · right; right; left; exact ⟨rfl,h1,by rw[ap,h1]; decide⟩
      · right; right; right; exact ⟨rfl,h1,by rw[ap,h1]; decide⟩
   have hoq:o=2*(o/2)+o%2:=by clear * -; lia
   have hsig:sig=2*(sig/2)+o%2:=by have h2:sig=2*(sig/2)+sig%2:=(by clear * -; omega); linarith only[h2,os]
   have haq:a=2*(a/2)+a%2:=by clear * -; lia
   have hPe:P=o/2+2*((P-o/2)/2)+(P-o/2)%2:=by have h2:P-o/2=2*((P-o/2)/2)+(P-o/2)%2:=(by clear * -; omega); linarith only[h2]
   have hQe:Q=o/2+2*((Q-o/2)/2)+(Q-o/2)%2:=by have h2:Q-o/2=2*((Q-o/2)/2)+(Q-o/2)%2:=(by clear * -; omega); linarith only[h2]
   have hpr:(P-o/2)%2=0∨(P-o/2)%2=1:=by clear * -; lia
   have hqr:(Q-o/2)%2=0∨(Q-o/2)%2=1:=by clear * -; lia
   have hbad':4*sig+2*o+a%2>P+6*C+i+a:=by linarith only[jR,e0]
   have hab:a≤2*o+1+i:=by linarith only[hah,hy',hh]
   have apply_core (dp dq:ℤ) (hpB:2*P≥2*sig+a-o-i+2*dp) (hqB:2*Q≥2*sig+o+i-a+2*dq)
     (hextra : (dp=1∧dq=1∧0<a) ∨ (dp=0∧dq=1∧0<a∧2*o+i≤a) ∨
               (dp=1∧dq=0∧a=0) ∨ (dp=0∧dq=0∧a=0∧2*o+i≤a) ∨
               (dp=0∧dq=0∧(a≤i-o%2∨2*o+i+o%2≤a))) : False :=
    lPh (o/2) (o%2) (sig/2) (a/2) (a%2) ((P-o/2)/2) ((P-o/2)%2) ((Q-o/2)/2) ((Q-o/2)%2) C i dp dq
     hpar hpr hqr hcp hcq
     (by linarith only[hpB,hoq,hsig,haq,hPe]) (by linarith only[hqB,hoq,hsig,haq,hQe])
     (by linarith only[hbad',hoq,hsig,haq,hPe]) (by linarith only[ho,hoq]) (by linarith only[ha,haq])
     (by linarith only[hs,hsig]) (by linarith only[hp,hPe]) (by linarith only[hp',hPe])
     (by linarith only[hq,hQe]) (by linarith only[hab,hoq,haq])
     (by rw[←hoq,←haq]; exact hextra)
   by_cases xp:0< x
   ·by_cases ha0:0< a
    ·have hQ2:=extra ha0 xp
     by_cases hh0:0< h+i
     ·have hP2:=moreP hh0 xp
      exact apply_core 1 1 (by linarith only[hP2,e0]) (by linarith only[hQ2,e0]) (Or.inl ⟨rfl,rfl,ha0⟩)
     ·have hh1:2*o+i≤a:=by linarith only[hh,hh0,hah,hy]
      exact apply_core 0 1 (by linarith only[hP,e0]) (by linarith only[hQ2,e0]) (Or.inr (Or.inl ⟨rfl,rfl,ha0,hh1⟩))
    ·have ha1:a=0:=by linarith only[ha,ha0]
     by_cases hh0:0< h+i
     ·have hP2:=moreP hh0 xp
      exact apply_core 1 0 (by linarith only[hP2,e0]) (by linarith only[hQ,e0]) (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,ha1⟩)))
     ·have hh1:2*o+i≤a:=by linarith only[hh,hh0,hah,hy]
      exact apply_core 0 0 (by linarith only[hP,e0]) (by linarith only[hQ,e0]) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,ha1,hh1⟩))))
   ·have hx0:x=0:=by linarith only[hx,xp]
    have lim:a≤i-o%2∨2*o+i+o%2≤a:=by
     obtain hpq|hpq:=le_total P Q
     · rw[min_eq_left hpq] at oddMin; left; linarith only[oddMin,ht,hP,e0,hx0,hoq]
     · rw[min_eq_right hpq] at oddMin; right; linarith only[oddMin,ht,hQ,e0,hx0,hoq]
    exact apply_core 0 0 (by linarith only[hP,e0]) (by linarith only[hQ,e0]) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl,lim⟩))))
  dsimp only[sig,e] at core
  linarith only[core,hl,hk,allow.2]
 ·have hc:o/2≤C:=by clear * - hcp hp'; lia
  have ab:a≤2*o+1+i:=by lia
  clear * - hp hp' hc site ho ha neg pos hm hk hl deep ab allow one
  have bound:Di≤k+4*i:=by clear * - hk hl hm deep; lia
  by_contra jR
  have exc:(i=0∧o=1∧a≤1)∨(b=1∧o=1∧a≤1)∨(i=1∧o= -1∧a=0):=by
   clear * - hp hp' hc bound ho ha jR site ab allow
   rcases site with h|h<;>lia
  rcases exc with ⟨i0,oo,aa⟩|⟨b1,oo,aa⟩|⟨i1,oo,aa⟩
  ·apply pos i0 oo aa
   all_goals clear * - i0 oo aa jR ha hm hk hl hp hc deep allow; lia
  ·have kk:k= -2∧Di=2:=by clear * - oo aa jR ha hm hk hl hp hc deep b1 allow site;lia
   have:=one b1 oo kk.1 kk.2
   lia
  ·apply neg oo aa
   all_goals clear * - i1 oo aa jR ha hm hk hl hp hc deep allow; lia
end
section
set_option maxHeartbeats 900000
set_option maxRecDepth 4600
end
end ujB
end SubmissionBinaryLower
end ProximityPrize
end
end

section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
set_option maxHeartbeats 1800000
structure asK (o g a h y m k Q Di R T θ g₁ z d₂ Z piBound zd i e:ℤ):Prop where
 site:(e=0∧i=0)∨(e=1∧i=0)∨(e=1∧i=1)
 parity37:0 < m→a+e-i < m→(a+e-i-m)%2=0
 leading:0≤a
 middle: -i≤h
 factor:a+h=2*o+y
 wronskian:θ=o+2*g
 plane:0≤m
 plane_upper:m≤2*θ
 determinant:2*((m+1)/2)-2*i≤k
 OU:Di≤max 0 (2*m-θ)+2*i
 source:y=0∨y=1
 second_source:z=0∨z=1
 denominator:0≤zd
 second_factor:o=2*d₂+z
 second_wronskian:Q=d₂+2*g₁
 polar:θ-m<(m+1)/2→θ-m-i-a=2*R
 polar_lower:min ((m+1)/2) (θ-m)-i≤a+2*R
 leading_odd:o+g-a-R-(max 0 (θ-(m+1)/2-a)+1)/2≤Q
 quartic:piBound=max (a+3*i) (max (4*m+4*i-e) (2*m+a+2*i-h))
 GW: -(piBound+1)≤4*T
 second_companion:0<Z →
  Z≤max (-(zd+R)) (-(g₁+T))∧4*Z≤max (piBound-4*zd) (-z-4*T)
end ubQ
end SubmissionBinaryLower
end ProximityPrize
end
