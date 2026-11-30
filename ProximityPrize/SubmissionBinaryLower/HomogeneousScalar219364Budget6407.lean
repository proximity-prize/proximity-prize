import ProximityPrize.SubmissionBinaryLower.HomogeneousShearFast6407
import ProximityPrize.SubmissionBinaryLower.HomogeneousScalarTicket6407
import ProximityPrize.SubmissionBinaryLower.B6401IntSmallCerts
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407HomogeneousScalar

open B6407HomogeneousShear B6401QuotInterp B6401ContactKerD
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

private theorem join (f : ℕ→ℕ) (a b u v : ℕ)
    (left : (∑ i∈Finset.range a,f i)=u)
    (right : (∑ i∈Finset.range b,f (a+i))=v) :
    (∑ i∈Finset.range (a+b),f i)=u+v := by
  rw [Finset.sum_range_add,left,right]

private def sourceSlice (k : ℕ) : ℕ :=
  ∑ r∈Finset.range 2,fastParityShear 1048575 129679164155 5084 71294 219364 k r

private theorem source0 : (∑ i∈Finset.range 32,sourceSlice (0+i))=105270612526833840 := by
  decide +kernel
private theorem source1 : (∑ i∈Finset.range 32,sourceSlice (32+i))=105232332794109104 := by
  decide +kernel
private theorem source2 : (∑ i∈Finset.range 32,sourceSlice (64+i))=105194049467324592 := by
  decide +kernel
private theorem source3 : (∑ i∈Finset.range 32,sourceSlice (96+i))=105155762546480304 := by
  decide +kernel
private theorem source4 : (∑ i∈Finset.range 32,sourceSlice (128+i))=105117472031576240 := by
  decide +kernel
private theorem source5 : (∑ i∈Finset.range 32,sourceSlice (160+i))=105079177922612400 := by
  decide +kernel
private theorem source6 : (∑ i∈Finset.range 32,sourceSlice (192+i))=105040880219588784 := by
  decide +kernel
private theorem source7 : (∑ i∈Finset.range 32,sourceSlice (224+i))=105002578922505392 := by
  decide +kernel
private theorem source8 : (∑ i∈Finset.range 32,sourceSlice (256+i))=104964274031362224 := by
  decide +kernel
private theorem source9 : (∑ i∈Finset.range 32,sourceSlice (288+i))=104925965546159280 := by
  decide +kernel
private theorem source10 : (∑ i∈Finset.range 32,sourceSlice (320+i))=104887653466896560 := by
  decide +kernel
private theorem source11 : (∑ i∈Finset.range 32,sourceSlice (352+i))=104849337793574064 := by
  decide +kernel
private theorem source12 : (∑ i∈Finset.range 32,sourceSlice (384+i))=104811018526191792 := by
  decide +kernel
private theorem source13 : (∑ i∈Finset.range 32,sourceSlice (416+i))=104772695664749744 := by
  decide +kernel
private theorem source14 : (∑ i∈Finset.range 32,sourceSlice (448+i))=104734369209247920 := by
  decide +kernel
private theorem source15 : (∑ i∈Finset.range 32,sourceSlice (480+i))=104696039159686320 := by
  decide +kernel
private theorem source16 : (∑ i∈Finset.range 32,sourceSlice (512+i))=104657705516064944 := by
  decide +kernel
private theorem source17 : (∑ i∈Finset.range 32,sourceSlice (544+i))=104619368278383792 := by
  decide +kernel
private theorem source18 : (∑ i∈Finset.range 32,sourceSlice (576+i))=104581027446642864 := by
  decide +kernel
private theorem source19 : (∑ i∈Finset.range 32,sourceSlice (608+i))=104542683020842160 := by
  decide +kernel
private theorem source20 : (∑ i∈Finset.range 32,sourceSlice (640+i))=104504335000981680 := by
  decide +kernel
private theorem source21 : (∑ i∈Finset.range 32,sourceSlice (672+i))=104465983387061424 := by
  decide +kernel
private theorem source22 : (∑ i∈Finset.range 32,sourceSlice (704+i))=104427628179081392 := by
  decide +kernel
private theorem source23 : (∑ i∈Finset.range 32,sourceSlice (736+i))=104389269377041584 := by
  decide +kernel
private theorem source24 : (∑ i∈Finset.range 32,sourceSlice (768+i))=104350906980942000 := by
  decide +kernel
private theorem source25 : (∑ i∈Finset.range 32,sourceSlice (800+i))=104312540990782640 := by
  decide +kernel
private theorem source26 : (∑ i∈Finset.range 32,sourceSlice (832+i))=104274171406563504 := by
  decide +kernel
private theorem source27 : (∑ i∈Finset.range 32,sourceSlice (864+i))=104235798228284592 := by
  decide +kernel
private theorem source28 : (∑ i∈Finset.range 32,sourceSlice (896+i))=104197421455945904 := by
  decide +kernel
private theorem source29 : (∑ i∈Finset.range 32,sourceSlice (928+i))=104159041089547440 := by
  decide +kernel
private theorem source30 : (∑ i∈Finset.range 32,sourceSlice (960+i))=104120657129089200 := by
  decide +kernel
private theorem source31 : (∑ i∈Finset.range 32,sourceSlice (992+i))=104082269574571184 := by
  decide +kernel
private theorem source32 : (∑ i∈Finset.range 32,sourceSlice (1024+i))=104043878425993392 := by
  decide +kernel
private theorem source33 : (∑ i∈Finset.range 32,sourceSlice (1056+i))=104005483683355824 := by
  decide +kernel
private theorem source34 : (∑ i∈Finset.range 32,sourceSlice (1088+i))=103967085346658480 := by
  decide +kernel
private theorem source35 : (∑ i∈Finset.range 32,sourceSlice (1120+i))=103928683415901360 := by
  decide +kernel
private theorem source36 : (∑ i∈Finset.range 32,sourceSlice (1152+i))=103890277891084464 := by
  decide +kernel
private theorem source37 : (∑ i∈Finset.range 32,sourceSlice (1184+i))=103851868772207792 := by
  decide +kernel
private theorem source38 : (∑ i∈Finset.range 32,sourceSlice (1216+i))=103813456059271344 := by
  decide +kernel
private theorem source39 : (∑ i∈Finset.range 32,sourceSlice (1248+i))=103775039752275120 := by
  decide +kernel
private theorem source40 : (∑ i∈Finset.range 32,sourceSlice (1280+i))=103736619851219120 := by
  decide +kernel
private theorem source41 : (∑ i∈Finset.range 32,sourceSlice (1312+i))=103698196356103344 := by
  decide +kernel
private theorem source42 : (∑ i∈Finset.range 32,sourceSlice (1344+i))=103659769266927792 := by
  decide +kernel
private theorem source43 : (∑ i∈Finset.range 32,sourceSlice (1376+i))=103621338583692464 := by
  decide +kernel
private theorem source44 : (∑ i∈Finset.range 32,sourceSlice (1408+i))=103582904306397360 := by
  decide +kernel
private theorem source45 : (∑ i∈Finset.range 32,sourceSlice (1440+i))=103544466435042480 := by
  decide +kernel
private theorem source46 : (∑ i∈Finset.range 32,sourceSlice (1472+i))=103506024969627824 := by
  decide +kernel
private theorem source47 : (∑ i∈Finset.range 32,sourceSlice (1504+i))=103467579910153392 := by
  decide +kernel
private theorem source48 : (∑ i∈Finset.range 32,sourceSlice (1536+i))=103429131256619184 := by
  decide +kernel
private theorem source49 : (∑ i∈Finset.range 32,sourceSlice (1568+i))=103390679009025200 := by
  decide +kernel
private theorem source50 : (∑ i∈Finset.range 32,sourceSlice (1600+i))=103352223167371440 := by
  decide +kernel
private theorem source51 : (∑ i∈Finset.range 32,sourceSlice (1632+i))=103313763731657904 := by
  decide +kernel
private theorem source52 : (∑ i∈Finset.range 32,sourceSlice (1664+i))=103275300701884592 := by
  decide +kernel
private theorem source53 : (∑ i∈Finset.range 32,sourceSlice (1696+i))=103236834078051504 := by
  decide +kernel
private theorem source54 : (∑ i∈Finset.range 32,sourceSlice (1728+i))=103198363860158640 := by
  decide +kernel
private theorem source55 : (∑ i∈Finset.range 32,sourceSlice (1760+i))=103159890048206000 := by
  decide +kernel
private theorem source56 : (∑ i∈Finset.range 32,sourceSlice (1792+i))=103121412642193584 := by
  decide +kernel
private theorem source57 : (∑ i∈Finset.range 32,sourceSlice (1824+i))=103082931642121392 := by
  decide +kernel
private theorem source58 : (∑ i∈Finset.range 32,sourceSlice (1856+i))=103044447047989424 := by
  decide +kernel
private theorem source59 : (∑ i∈Finset.range 32,sourceSlice (1888+i))=103005958859797680 := by
  decide +kernel
private theorem source60 : (∑ i∈Finset.range 32,sourceSlice (1920+i))=102967467077546160 := by
  decide +kernel
private theorem source61 : (∑ i∈Finset.range 32,sourceSlice (1952+i))=102928971701234864 := by
  decide +kernel
private theorem source62 : (∑ i∈Finset.range 32,sourceSlice (1984+i))=102890472730863792 := by
  decide +kernel
private theorem source63 : (∑ i∈Finset.range 32,sourceSlice (2016+i))=102851970166432944 := by
  decide +kernel
private theorem source64 : (∑ i∈Finset.range 32,sourceSlice (2048+i))=102813464007942320 := by
  decide +kernel
private theorem source65 : (∑ i∈Finset.range 32,sourceSlice (2080+i))=102774954255391920 := by
  decide +kernel
private theorem source66 : (∑ i∈Finset.range 32,sourceSlice (2112+i))=102736440908781744 := by
  decide +kernel
private theorem source67 : (∑ i∈Finset.range 32,sourceSlice (2144+i))=102697923968111792 := by
  decide +kernel
private theorem source68 : (∑ i∈Finset.range 32,sourceSlice (2176+i))=102659403433382064 := by
  decide +kernel
private theorem source69 : (∑ i∈Finset.range 32,sourceSlice (2208+i))=102620879304592560 := by
  decide +kernel
private theorem source70 : (∑ i∈Finset.range 32,sourceSlice (2240+i))=102582351581743280 := by
  decide +kernel
private theorem source71 : (∑ i∈Finset.range 32,sourceSlice (2272+i))=102543820264834224 := by
  decide +kernel
private theorem source72 : (∑ i∈Finset.range 32,sourceSlice (2304+i))=102505285353865392 := by
  decide +kernel
private theorem source73 : (∑ i∈Finset.range 32,sourceSlice (2336+i))=102466746848836784 := by
  decide +kernel
private theorem source74 : (∑ i∈Finset.range 32,sourceSlice (2368+i))=102428204749748400 := by
  decide +kernel
private theorem source75 : (∑ i∈Finset.range 32,sourceSlice (2400+i))=102389659056600240 := by
  decide +kernel
private theorem source76 : (∑ i∈Finset.range 32,sourceSlice (2432+i))=102351109769392304 := by
  decide +kernel
private theorem source77 : (∑ i∈Finset.range 32,sourceSlice (2464+i))=102312556888124592 := by
  decide +kernel
private theorem source78 : (∑ i∈Finset.range 32,sourceSlice (2496+i))=102274000412797104 := by
  decide +kernel
private theorem source79 : (∑ i∈Finset.range 32,sourceSlice (2528+i))=102235440343409840 := by
  decide +kernel
private theorem source80 : (∑ i∈Finset.range 32,sourceSlice (2560+i))=102196876679962800 := by
  decide +kernel
private theorem source81 : (∑ i∈Finset.range 32,sourceSlice (2592+i))=102158309422455984 := by
  decide +kernel
private theorem source82 : (∑ i∈Finset.range 32,sourceSlice (2624+i))=102119738570889392 := by
  decide +kernel
private theorem source83 : (∑ i∈Finset.range 32,sourceSlice (2656+i))=102081164125263024 := by
  decide +kernel
private theorem source84 : (∑ i∈Finset.range 32,sourceSlice (2688+i))=102042586085576880 := by
  decide +kernel
private theorem source85 : (∑ i∈Finset.range 32,sourceSlice (2720+i))=102004004451830960 := by
  decide +kernel
private theorem source86 : (∑ i∈Finset.range 32,sourceSlice (2752+i))=101965419224025264 := by
  decide +kernel
private theorem source87 : (∑ i∈Finset.range 32,sourceSlice (2784+i))=101926830402159792 := by
  decide +kernel
private theorem source88 : (∑ i∈Finset.range 32,sourceSlice (2816+i))=101888237986234544 := by
  decide +kernel
private theorem source89 : (∑ i∈Finset.range 32,sourceSlice (2848+i))=101849641976249520 := by
  decide +kernel
private theorem source90 : (∑ i∈Finset.range 32,sourceSlice (2880+i))=101811042372204720 := by
  decide +kernel
private theorem source91 : (∑ i∈Finset.range 32,sourceSlice (2912+i))=101772439174100144 := by
  decide +kernel
private theorem source92 : (∑ i∈Finset.range 32,sourceSlice (2944+i))=101733832381935792 := by
  decide +kernel
private theorem source93 : (∑ i∈Finset.range 32,sourceSlice (2976+i))=101695221995711664 := by
  decide +kernel
private theorem source94 : (∑ i∈Finset.range 32,sourceSlice (3008+i))=101656608015427760 := by
  decide +kernel
private theorem source95 : (∑ i∈Finset.range 32,sourceSlice (3040+i))=101617990441084080 := by
  decide +kernel
private theorem source96 : (∑ i∈Finset.range 32,sourceSlice (3072+i))=101579369272680624 := by
  decide +kernel
private theorem source97 : (∑ i∈Finset.range 32,sourceSlice (3104+i))=101540744510217392 := by
  decide +kernel
private theorem source98 : (∑ i∈Finset.range 32,sourceSlice (3136+i))=101502116153694384 := by
  decide +kernel
private theorem source99 : (∑ i∈Finset.range 32,sourceSlice (3168+i))=101463484203111600 := by
  decide +kernel
private theorem source100 : (∑ i∈Finset.range 32,sourceSlice (3200+i))=101424848658469040 := by
  decide +kernel
private theorem source101 : (∑ i∈Finset.range 32,sourceSlice (3232+i))=101386209519766704 := by
  decide +kernel
private theorem source102 : (∑ i∈Finset.range 32,sourceSlice (3264+i))=101347566787004592 := by
  decide +kernel
private theorem source103 : (∑ i∈Finset.range 32,sourceSlice (3296+i))=101308920460182704 := by
  decide +kernel
private theorem source104 : (∑ i∈Finset.range 32,sourceSlice (3328+i))=101270270539301040 := by
  decide +kernel
private theorem source105 : (∑ i∈Finset.range 32,sourceSlice (3360+i))=101231617024359600 := by
  decide +kernel
private theorem source106 : (∑ i∈Finset.range 32,sourceSlice (3392+i))=101192959915358384 := by
  decide +kernel
private theorem source107 : (∑ i∈Finset.range 32,sourceSlice (3424+i))=101154299212297392 := by
  decide +kernel
private theorem source108 : (∑ i∈Finset.range 32,sourceSlice (3456+i))=101115634915176624 := by
  decide +kernel
private theorem source109 : (∑ i∈Finset.range 32,sourceSlice (3488+i))=101076967023996080 := by
  decide +kernel
private theorem source110 : (∑ i∈Finset.range 32,sourceSlice (3520+i))=101038295538755760 := by
  decide +kernel
private theorem source111 : (∑ i∈Finset.range 32,sourceSlice (3552+i))=100999620459455664 := by
  decide +kernel
private theorem source112 : (∑ i∈Finset.range 32,sourceSlice (3584+i))=100960941786095792 := by
  decide +kernel
private theorem source113 : (∑ i∈Finset.range 32,sourceSlice (3616+i))=100922259518676144 := by
  decide +kernel
private theorem source114 : (∑ i∈Finset.range 32,sourceSlice (3648+i))=100883573657196720 := by
  decide +kernel
private theorem source115 : (∑ i∈Finset.range 32,sourceSlice (3680+i))=100844884201657520 := by
  decide +kernel
private theorem source116 : (∑ i∈Finset.range 32,sourceSlice (3712+i))=100806191152058544 := by
  decide +kernel
private theorem source117 : (∑ i∈Finset.range 32,sourceSlice (3744+i))=100767494508399792 := by
  decide +kernel
private theorem source118 : (∑ i∈Finset.range 32,sourceSlice (3776+i))=100728794270681264 := by
  decide +kernel
private theorem source119 : (∑ i∈Finset.range 32,sourceSlice (3808+i))=100690090438902960 := by
  decide +kernel
private theorem source120 : (∑ i∈Finset.range 32,sourceSlice (3840+i))=100651383013064880 := by
  decide +kernel
private theorem source121 : (∑ i∈Finset.range 32,sourceSlice (3872+i))=100612671993167024 := by
  decide +kernel
private theorem source122 : (∑ i∈Finset.range 32,sourceSlice (3904+i))=100573957379209392 := by
  decide +kernel
private theorem source123 : (∑ i∈Finset.range 32,sourceSlice (3936+i))=100535239171191984 := by
  decide +kernel
private theorem source124 : (∑ i∈Finset.range 32,sourceSlice (3968+i))=100496517369114800 := by
  decide +kernel
private theorem source125 : (∑ i∈Finset.range 32,sourceSlice (4000+i))=100457791972977840 := by
  decide +kernel
private theorem source126 : (∑ i∈Finset.range 32,sourceSlice (4032+i))=100419062982781104 := by
  decide +kernel
private theorem source127 : (∑ i∈Finset.range 32,sourceSlice (4064+i))=100380330398524592 := by
  decide +kernel
private theorem source128 : (∑ i∈Finset.range 32,sourceSlice (4096+i))=100341594220208304 := by
  decide +kernel
private theorem source129 : (∑ i∈Finset.range 32,sourceSlice (4128+i))=100302854447832240 := by
  decide +kernel
private theorem source130 : (∑ i∈Finset.range 32,sourceSlice (4160+i))=100264111081396400 := by
  decide +kernel
private theorem source131 : (∑ i∈Finset.range 32,sourceSlice (4192+i))=100225364120900784 := by
  decide +kernel
private theorem source132 : (∑ i∈Finset.range 32,sourceSlice (4224+i))=100186613566345392 := by
  decide +kernel
private theorem source133 : (∑ i∈Finset.range 32,sourceSlice (4256+i))=100147859417730224 := by
  decide +kernel
private theorem source134 : (∑ i∈Finset.range 32,sourceSlice (4288+i))=100109101675055280 := by
  decide +kernel
private theorem source135 : (∑ i∈Finset.range 32,sourceSlice (4320+i))=100070340338320560 := by
  decide +kernel
private theorem source136 : (∑ i∈Finset.range 32,sourceSlice (4352+i))=100031575407526064 := by
  decide +kernel
private theorem source137 : (∑ i∈Finset.range 32,sourceSlice (4384+i))=99992806882671792 := by
  decide +kernel
private theorem source138 : (∑ i∈Finset.range 32,sourceSlice (4416+i))=99954034763757744 := by
  decide +kernel
private theorem source139 : (∑ i∈Finset.range 32,sourceSlice (4448+i))=99915259050783920 := by
  decide +kernel
private theorem source140 : (∑ i∈Finset.range 32,sourceSlice (4480+i))=99876479743750320 := by
  decide +kernel
private theorem source141 : (∑ i∈Finset.range 32,sourceSlice (4512+i))=99837696842656944 := by
  decide +kernel
private theorem source142 : (∑ i∈Finset.range 32,sourceSlice (4544+i))=99798910347503792 := by
  decide +kernel
private theorem source143 : (∑ i∈Finset.range 32,sourceSlice (4576+i))=99760120258290864 := by
  decide +kernel
private theorem source144 : (∑ i∈Finset.range 32,sourceSlice (4608+i))=99721326575018160 := by
  decide +kernel
private theorem source145 : (∑ i∈Finset.range 32,sourceSlice (4640+i))=99682529297685680 := by
  decide +kernel
private theorem source146 : (∑ i∈Finset.range 32,sourceSlice (4672+i))=99643728426293424 := by
  decide +kernel
private theorem source147 : (∑ i∈Finset.range 32,sourceSlice (4704+i))=99604923960841392 := by
  decide +kernel
private theorem source148 : (∑ i∈Finset.range 32,sourceSlice (4736+i))=99566115901329584 := by
  decide +kernel
private theorem source149 : (∑ i∈Finset.range 32,sourceSlice (4768+i))=99527304247758000 := by
  decide +kernel
private theorem source150 : (∑ i∈Finset.range 32,sourceSlice (4800+i))=99488489000126640 := by
  decide +kernel
private theorem source151 : (∑ i∈Finset.range 32,sourceSlice (4832+i))=99449670158435504 := by
  decide +kernel
private theorem source152 : (∑ i∈Finset.range 32,sourceSlice (4864+i))=99410847722684592 := by
  decide +kernel
private theorem source153 : (∑ i∈Finset.range 32,sourceSlice (4896+i))=99372021692873904 := by
  decide +kernel
private theorem source154 : (∑ i∈Finset.range 32,sourceSlice (4928+i))=99333192069003440 := by
  decide +kernel
private theorem source155 : (∑ i∈Finset.range 32,sourceSlice (4960+i))=99294358851073200 := by
  decide +kernel
private theorem source156 : (∑ i∈Finset.range 32,sourceSlice (4992+i))=99255522039083184 := by
  decide +kernel
private theorem source157 : (∑ i∈Finset.range 32,sourceSlice (5024+i))=99216681633033392 := by
  decide +kernel
private theorem source158 : (∑ i∈Finset.range 29,sourceSlice (5056+i))=88332170551046446 := by
  decide +kernel

private theorem source_count : fastShearCount 1048575 129679164155 5084 71294 219364=16243987414389002702 := by
  have p0 : (∑ i∈Finset.range 32,sourceSlice i)=105270612526833840 := by simpa only [Nat.zero_add] using source0
  have p1 : (∑ i∈Finset.range 64,sourceSlice i)=210502945320942944 := join sourceSlice 32 32 105270612526833840 105232332794109104 p0 source1
  have p2 : (∑ i∈Finset.range 96,sourceSlice i)=315696994788267536 := join sourceSlice 64 32 210502945320942944 105194049467324592 p1 source2
  have p3 : (∑ i∈Finset.range 128,sourceSlice i)=420852757334747840 := join sourceSlice 96 32 315696994788267536 105155762546480304 p2 source3
  have p4 : (∑ i∈Finset.range 160,sourceSlice i)=525970229366324080 := join sourceSlice 128 32 420852757334747840 105117472031576240 p3 source4
  have p5 : (∑ i∈Finset.range 192,sourceSlice i)=631049407288936480 := join sourceSlice 160 32 525970229366324080 105079177922612400 p4 source5
  have p6 : (∑ i∈Finset.range 224,sourceSlice i)=736090287508525264 := join sourceSlice 192 32 631049407288936480 105040880219588784 p5 source6
  have p7 : (∑ i∈Finset.range 256,sourceSlice i)=841092866431030656 := join sourceSlice 224 32 736090287508525264 105002578922505392 p6 source7
  have p8 : (∑ i∈Finset.range 288,sourceSlice i)=946057140462392880 := join sourceSlice 256 32 841092866431030656 104964274031362224 p7 source8
  have p9 : (∑ i∈Finset.range 320,sourceSlice i)=1050983106008552160 := join sourceSlice 288 32 946057140462392880 104925965546159280 p8 source9
  have p10 : (∑ i∈Finset.range 352,sourceSlice i)=1155870759475448720 := join sourceSlice 320 32 1050983106008552160 104887653466896560 p9 source10
  have p11 : (∑ i∈Finset.range 384,sourceSlice i)=1260720097269022784 := join sourceSlice 352 32 1155870759475448720 104849337793574064 p10 source11
  have p12 : (∑ i∈Finset.range 416,sourceSlice i)=1365531115795214576 := join sourceSlice 384 32 1260720097269022784 104811018526191792 p11 source12
  have p13 : (∑ i∈Finset.range 448,sourceSlice i)=1470303811459964320 := join sourceSlice 416 32 1365531115795214576 104772695664749744 p12 source13
  have p14 : (∑ i∈Finset.range 480,sourceSlice i)=1575038180669212240 := join sourceSlice 448 32 1470303811459964320 104734369209247920 p13 source14
  have p15 : (∑ i∈Finset.range 512,sourceSlice i)=1679734219828898560 := join sourceSlice 480 32 1575038180669212240 104696039159686320 p14 source15
  have p16 : (∑ i∈Finset.range 544,sourceSlice i)=1784391925344963504 := join sourceSlice 512 32 1679734219828898560 104657705516064944 p15 source16
  have p17 : (∑ i∈Finset.range 576,sourceSlice i)=1889011293623347296 := join sourceSlice 544 32 1784391925344963504 104619368278383792 p16 source17
  have p18 : (∑ i∈Finset.range 608,sourceSlice i)=1993592321069990160 := join sourceSlice 576 32 1889011293623347296 104581027446642864 p17 source18
  have p19 : (∑ i∈Finset.range 640,sourceSlice i)=2098135004090832320 := join sourceSlice 608 32 1993592321069990160 104542683020842160 p18 source19
  have p20 : (∑ i∈Finset.range 672,sourceSlice i)=2202639339091814000 := join sourceSlice 640 32 2098135004090832320 104504335000981680 p19 source20
  have p21 : (∑ i∈Finset.range 704,sourceSlice i)=2307105322478875424 := join sourceSlice 672 32 2202639339091814000 104465983387061424 p20 source21
  have p22 : (∑ i∈Finset.range 736,sourceSlice i)=2411532950657956816 := join sourceSlice 704 32 2307105322478875424 104427628179081392 p21 source22
  have p23 : (∑ i∈Finset.range 768,sourceSlice i)=2515922220034998400 := join sourceSlice 736 32 2411532950657956816 104389269377041584 p22 source23
  have p24 : (∑ i∈Finset.range 800,sourceSlice i)=2620273127015940400 := join sourceSlice 768 32 2515922220034998400 104350906980942000 p23 source24
  have p25 : (∑ i∈Finset.range 832,sourceSlice i)=2724585668006723040 := join sourceSlice 800 32 2620273127015940400 104312540990782640 p24 source25
  have p26 : (∑ i∈Finset.range 864,sourceSlice i)=2828859839413286544 := join sourceSlice 832 32 2724585668006723040 104274171406563504 p25 source26
  have p27 : (∑ i∈Finset.range 896,sourceSlice i)=2933095637641571136 := join sourceSlice 864 32 2828859839413286544 104235798228284592 p26 source27
  have p28 : (∑ i∈Finset.range 928,sourceSlice i)=3037293059097517040 := join sourceSlice 896 32 2933095637641571136 104197421455945904 p27 source28
  have p29 : (∑ i∈Finset.range 960,sourceSlice i)=3141452100187064480 := join sourceSlice 928 32 3037293059097517040 104159041089547440 p28 source29
  have p30 : (∑ i∈Finset.range 992,sourceSlice i)=3245572757316153680 := join sourceSlice 960 32 3141452100187064480 104120657129089200 p29 source30
  have p31 : (∑ i∈Finset.range 1024,sourceSlice i)=3349655026890724864 := join sourceSlice 992 32 3245572757316153680 104082269574571184 p30 source31
  have p32 : (∑ i∈Finset.range 1056,sourceSlice i)=3453698905316718256 := join sourceSlice 1024 32 3349655026890724864 104043878425993392 p31 source32
  have p33 : (∑ i∈Finset.range 1088,sourceSlice i)=3557704389000074080 := join sourceSlice 1056 32 3453698905316718256 104005483683355824 p32 source33
  have p34 : (∑ i∈Finset.range 1120,sourceSlice i)=3661671474346732560 := join sourceSlice 1088 32 3557704389000074080 103967085346658480 p33 source34
  have p35 : (∑ i∈Finset.range 1152,sourceSlice i)=3765600157762633920 := join sourceSlice 1120 32 3661671474346732560 103928683415901360 p34 source35
  have p36 : (∑ i∈Finset.range 1184,sourceSlice i)=3869490435653718384 := join sourceSlice 1152 32 3765600157762633920 103890277891084464 p35 source36
  have p37 : (∑ i∈Finset.range 1216,sourceSlice i)=3973342304425926176 := join sourceSlice 1184 32 3869490435653718384 103851868772207792 p36 source37
  have p38 : (∑ i∈Finset.range 1248,sourceSlice i)=4077155760485197520 := join sourceSlice 1216 32 3973342304425926176 103813456059271344 p37 source38
  have p39 : (∑ i∈Finset.range 1280,sourceSlice i)=4180930800237472640 := join sourceSlice 1248 32 4077155760485197520 103775039752275120 p38 source39
  have p40 : (∑ i∈Finset.range 1312,sourceSlice i)=4284667420088691760 := join sourceSlice 1280 32 4180930800237472640 103736619851219120 p39 source40
  have p41 : (∑ i∈Finset.range 1344,sourceSlice i)=4388365616444795104 := join sourceSlice 1312 32 4284667420088691760 103698196356103344 p40 source41
  have p42 : (∑ i∈Finset.range 1376,sourceSlice i)=4492025385711722896 := join sourceSlice 1344 32 4388365616444795104 103659769266927792 p41 source42
  have p43 : (∑ i∈Finset.range 1408,sourceSlice i)=4595646724295415360 := join sourceSlice 1376 32 4492025385711722896 103621338583692464 p42 source43
  have p44 : (∑ i∈Finset.range 1440,sourceSlice i)=4699229628601812720 := join sourceSlice 1408 32 4595646724295415360 103582904306397360 p43 source44
  have p45 : (∑ i∈Finset.range 1472,sourceSlice i)=4802774095036855200 := join sourceSlice 1440 32 4699229628601812720 103544466435042480 p44 source45
  have p46 : (∑ i∈Finset.range 1504,sourceSlice i)=4906280120006483024 := join sourceSlice 1472 32 4802774095036855200 103506024969627824 p45 source46
  have p47 : (∑ i∈Finset.range 1536,sourceSlice i)=5009747699916636416 := join sourceSlice 1504 32 4906280120006483024 103467579910153392 p46 source47
  have p48 : (∑ i∈Finset.range 1568,sourceSlice i)=5113176831173255600 := join sourceSlice 1536 32 5009747699916636416 103429131256619184 p47 source48
  have p49 : (∑ i∈Finset.range 1600,sourceSlice i)=5216567510182280800 := join sourceSlice 1568 32 5113176831173255600 103390679009025200 p48 source49
  have p50 : (∑ i∈Finset.range 1632,sourceSlice i)=5319919733349652240 := join sourceSlice 1600 32 5216567510182280800 103352223167371440 p49 source50
  have p51 : (∑ i∈Finset.range 1664,sourceSlice i)=5423233497081310144 := join sourceSlice 1632 32 5319919733349652240 103313763731657904 p50 source51
  have p52 : (∑ i∈Finset.range 1696,sourceSlice i)=5526508797783194736 := join sourceSlice 1664 32 5423233497081310144 103275300701884592 p51 source52
  have p53 : (∑ i∈Finset.range 1728,sourceSlice i)=5629745631861246240 := join sourceSlice 1696 32 5526508797783194736 103236834078051504 p52 source53
  have p54 : (∑ i∈Finset.range 1760,sourceSlice i)=5732943995721404880 := join sourceSlice 1728 32 5629745631861246240 103198363860158640 p53 source54
  have p55 : (∑ i∈Finset.range 1792,sourceSlice i)=5836103885769610880 := join sourceSlice 1760 32 5732943995721404880 103159890048206000 p54 source55
  have p56 : (∑ i∈Finset.range 1824,sourceSlice i)=5939225298411804464 := join sourceSlice 1792 32 5836103885769610880 103121412642193584 p55 source56
  have p57 : (∑ i∈Finset.range 1856,sourceSlice i)=6042308230053925856 := join sourceSlice 1824 32 5939225298411804464 103082931642121392 p56 source57
  have p58 : (∑ i∈Finset.range 1888,sourceSlice i)=6145352677101915280 := join sourceSlice 1856 32 6042308230053925856 103044447047989424 p57 source58
  have p59 : (∑ i∈Finset.range 1920,sourceSlice i)=6248358635961712960 := join sourceSlice 1888 32 6145352677101915280 103005958859797680 p58 source59
  have p60 : (∑ i∈Finset.range 1952,sourceSlice i)=6351326103039259120 := join sourceSlice 1920 32 6248358635961712960 102967467077546160 p59 source60
  have p61 : (∑ i∈Finset.range 1984,sourceSlice i)=6454255074740493984 := join sourceSlice 1952 32 6351326103039259120 102928971701234864 p60 source61
  have p62 : (∑ i∈Finset.range 2016,sourceSlice i)=6557145547471357776 := join sourceSlice 1984 32 6454255074740493984 102890472730863792 p61 source62
  have p63 : (∑ i∈Finset.range 2048,sourceSlice i)=6659997517637790720 := join sourceSlice 2016 32 6557145547471357776 102851970166432944 p62 source63
  have p64 : (∑ i∈Finset.range 2080,sourceSlice i)=6762810981645733040 := join sourceSlice 2048 32 6659997517637790720 102813464007942320 p63 source64
  have p65 : (∑ i∈Finset.range 2112,sourceSlice i)=6865585935901124960 := join sourceSlice 2080 32 6762810981645733040 102774954255391920 p64 source65
  have p66 : (∑ i∈Finset.range 2144,sourceSlice i)=6968322376809906704 := join sourceSlice 2112 32 6865585935901124960 102736440908781744 p65 source66
  have p67 : (∑ i∈Finset.range 2176,sourceSlice i)=7071020300778018496 := join sourceSlice 2144 32 6968322376809906704 102697923968111792 p66 source67
  have p68 : (∑ i∈Finset.range 2208,sourceSlice i)=7173679704211400560 := join sourceSlice 2176 32 7071020300778018496 102659403433382064 p67 source68
  have p69 : (∑ i∈Finset.range 2240,sourceSlice i)=7276300583515993120 := join sourceSlice 2208 32 7173679704211400560 102620879304592560 p68 source69
  have p70 : (∑ i∈Finset.range 2272,sourceSlice i)=7378882935097736400 := join sourceSlice 2240 32 7276300583515993120 102582351581743280 p69 source70
  have p71 : (∑ i∈Finset.range 2304,sourceSlice i)=7481426755362570624 := join sourceSlice 2272 32 7378882935097736400 102543820264834224 p70 source71
  have p72 : (∑ i∈Finset.range 2336,sourceSlice i)=7583932040716436016 := join sourceSlice 2304 32 7481426755362570624 102505285353865392 p71 source72
  have p73 : (∑ i∈Finset.range 2368,sourceSlice i)=7686398787565272800 := join sourceSlice 2336 32 7583932040716436016 102466746848836784 p72 source73
  have p74 : (∑ i∈Finset.range 2400,sourceSlice i)=7788826992315021200 := join sourceSlice 2368 32 7686398787565272800 102428204749748400 p73 source74
  have p75 : (∑ i∈Finset.range 2432,sourceSlice i)=7891216651371621440 := join sourceSlice 2400 32 7788826992315021200 102389659056600240 p74 source75
  have p76 : (∑ i∈Finset.range 2464,sourceSlice i)=7993567761141013744 := join sourceSlice 2432 32 7891216651371621440 102351109769392304 p75 source76
  have p77 : (∑ i∈Finset.range 2496,sourceSlice i)=8095880318029138336 := join sourceSlice 2464 32 7993567761141013744 102312556888124592 p76 source77
  have p78 : (∑ i∈Finset.range 2528,sourceSlice i)=8198154318441935440 := join sourceSlice 2496 32 8095880318029138336 102274000412797104 p77 source78
  have p79 : (∑ i∈Finset.range 2560,sourceSlice i)=8300389758785345280 := join sourceSlice 2528 32 8198154318441935440 102235440343409840 p78 source79
  have p80 : (∑ i∈Finset.range 2592,sourceSlice i)=8402586635465308080 := join sourceSlice 2560 32 8300389758785345280 102196876679962800 p79 source80
  have p81 : (∑ i∈Finset.range 2624,sourceSlice i)=8504744944887764064 := join sourceSlice 2592 32 8402586635465308080 102158309422455984 p80 source81
  have p82 : (∑ i∈Finset.range 2656,sourceSlice i)=8606864683458653456 := join sourceSlice 2624 32 8504744944887764064 102119738570889392 p81 source82
  have p83 : (∑ i∈Finset.range 2688,sourceSlice i)=8708945847583916480 := join sourceSlice 2656 32 8606864683458653456 102081164125263024 p82 source83
  have p84 : (∑ i∈Finset.range 2720,sourceSlice i)=8810988433669493360 := join sourceSlice 2688 32 8708945847583916480 102042586085576880 p83 source84
  have p85 : (∑ i∈Finset.range 2752,sourceSlice i)=8912992438121324320 := join sourceSlice 2720 32 8810988433669493360 102004004451830960 p84 source85
  have p86 : (∑ i∈Finset.range 2784,sourceSlice i)=9014957857345349584 := join sourceSlice 2752 32 8912992438121324320 101965419224025264 p85 source86
  have p87 : (∑ i∈Finset.range 2816,sourceSlice i)=9116884687747509376 := join sourceSlice 2784 32 9014957857345349584 101926830402159792 p86 source87
  have p88 : (∑ i∈Finset.range 2848,sourceSlice i)=9218772925733743920 := join sourceSlice 2816 32 9116884687747509376 101888237986234544 p87 source88
  have p89 : (∑ i∈Finset.range 2880,sourceSlice i)=9320622567709993440 := join sourceSlice 2848 32 9218772925733743920 101849641976249520 p88 source89
  have p90 : (∑ i∈Finset.range 2912,sourceSlice i)=9422433610082198160 := join sourceSlice 2880 32 9320622567709993440 101811042372204720 p89 source90
  have p91 : (∑ i∈Finset.range 2944,sourceSlice i)=9524206049256298304 := join sourceSlice 2912 32 9422433610082198160 101772439174100144 p90 source91
  have p92 : (∑ i∈Finset.range 2976,sourceSlice i)=9625939881638234096 := join sourceSlice 2944 32 9524206049256298304 101733832381935792 p91 source92
  have p93 : (∑ i∈Finset.range 3008,sourceSlice i)=9727635103633945760 := join sourceSlice 2976 32 9625939881638234096 101695221995711664 p92 source93
  have p94 : (∑ i∈Finset.range 3040,sourceSlice i)=9829291711649373520 := join sourceSlice 3008 32 9727635103633945760 101656608015427760 p93 source94
  have p95 : (∑ i∈Finset.range 3072,sourceSlice i)=9930909702090457600 := join sourceSlice 3040 32 9829291711649373520 101617990441084080 p94 source95
  have p96 : (∑ i∈Finset.range 3104,sourceSlice i)=10032489071363138224 := join sourceSlice 3072 32 9930909702090457600 101579369272680624 p95 source96
  have p97 : (∑ i∈Finset.range 3136,sourceSlice i)=10134029815873355616 := join sourceSlice 3104 32 10032489071363138224 101540744510217392 p96 source97
  have p98 : (∑ i∈Finset.range 3168,sourceSlice i)=10235531932027050000 := join sourceSlice 3136 32 10134029815873355616 101502116153694384 p97 source98
  have p99 : (∑ i∈Finset.range 3200,sourceSlice i)=10336995416230161600 := join sourceSlice 3168 32 10235531932027050000 101463484203111600 p98 source99
  have p100 : (∑ i∈Finset.range 3232,sourceSlice i)=10438420264888630640 := join sourceSlice 3200 32 10336995416230161600 101424848658469040 p99 source100
  have p101 : (∑ i∈Finset.range 3264,sourceSlice i)=10539806474408397344 := join sourceSlice 3232 32 10438420264888630640 101386209519766704 p100 source101
  have p102 : (∑ i∈Finset.range 3296,sourceSlice i)=10641154041195401936 := join sourceSlice 3264 32 10539806474408397344 101347566787004592 p101 source102
  have p103 : (∑ i∈Finset.range 3328,sourceSlice i)=10742462961655584640 := join sourceSlice 3296 32 10641154041195401936 101308920460182704 p102 source103
  have p104 : (∑ i∈Finset.range 3360,sourceSlice i)=10843733232194885680 := join sourceSlice 3328 32 10742462961655584640 101270270539301040 p103 source104
  have p105 : (∑ i∈Finset.range 3392,sourceSlice i)=10944964849219245280 := join sourceSlice 3360 32 10843733232194885680 101231617024359600 p104 source105
  have p106 : (∑ i∈Finset.range 3424,sourceSlice i)=11046157809134603664 := join sourceSlice 3392 32 10944964849219245280 101192959915358384 p105 source106
  have p107 : (∑ i∈Finset.range 3456,sourceSlice i)=11147312108346901056 := join sourceSlice 3424 32 11046157809134603664 101154299212297392 p106 source107
  have p108 : (∑ i∈Finset.range 3488,sourceSlice i)=11248427743262077680 := join sourceSlice 3456 32 11147312108346901056 101115634915176624 p107 source108
  have p109 : (∑ i∈Finset.range 3520,sourceSlice i)=11349504710286073760 := join sourceSlice 3488 32 11248427743262077680 101076967023996080 p108 source109
  have p110 : (∑ i∈Finset.range 3552,sourceSlice i)=11450543005824829520 := join sourceSlice 3520 32 11349504710286073760 101038295538755760 p109 source110
  have p111 : (∑ i∈Finset.range 3584,sourceSlice i)=11551542626284285184 := join sourceSlice 3552 32 11450543005824829520 100999620459455664 p110 source111
  have p112 : (∑ i∈Finset.range 3616,sourceSlice i)=11652503568070380976 := join sourceSlice 3584 32 11551542626284285184 100960941786095792 p111 source112
  have p113 : (∑ i∈Finset.range 3648,sourceSlice i)=11753425827589057120 := join sourceSlice 3616 32 11652503568070380976 100922259518676144 p112 source113
  have p114 : (∑ i∈Finset.range 3680,sourceSlice i)=11854309401246253840 := join sourceSlice 3648 32 11753425827589057120 100883573657196720 p113 source114
  have p115 : (∑ i∈Finset.range 3712,sourceSlice i)=11955154285447911360 := join sourceSlice 3680 32 11854309401246253840 100844884201657520 p114 source115
  have p116 : (∑ i∈Finset.range 3744,sourceSlice i)=12055960476599969904 := join sourceSlice 3712 32 11955154285447911360 100806191152058544 p115 source116
  have p117 : (∑ i∈Finset.range 3776,sourceSlice i)=12156727971108369696 := join sourceSlice 3744 32 12055960476599969904 100767494508399792 p116 source117
  have p118 : (∑ i∈Finset.range 3808,sourceSlice i)=12257456765379050960 := join sourceSlice 3776 32 12156727971108369696 100728794270681264 p117 source118
  have p119 : (∑ i∈Finset.range 3840,sourceSlice i)=12358146855817953920 := join sourceSlice 3808 32 12257456765379050960 100690090438902960 p118 source119
  have p120 : (∑ i∈Finset.range 3872,sourceSlice i)=12458798238831018800 := join sourceSlice 3840 32 12358146855817953920 100651383013064880 p119 source120
  have p121 : (∑ i∈Finset.range 3904,sourceSlice i)=12559410910824185824 := join sourceSlice 3872 32 12458798238831018800 100612671993167024 p120 source121
  have p122 : (∑ i∈Finset.range 3936,sourceSlice i)=12659984868203395216 := join sourceSlice 3904 32 12559410910824185824 100573957379209392 p121 source122
  have p123 : (∑ i∈Finset.range 3968,sourceSlice i)=12760520107374587200 := join sourceSlice 3936 32 12659984868203395216 100535239171191984 p122 source123
  have p124 : (∑ i∈Finset.range 4000,sourceSlice i)=12861016624743702000 := join sourceSlice 3968 32 12760520107374587200 100496517369114800 p123 source124
  have p125 : (∑ i∈Finset.range 4032,sourceSlice i)=12961474416716679840 := join sourceSlice 4000 32 12861016624743702000 100457791972977840 p124 source125
  have p126 : (∑ i∈Finset.range 4064,sourceSlice i)=13061893479699460944 := join sourceSlice 4032 32 12961474416716679840 100419062982781104 p125 source126
  have p127 : (∑ i∈Finset.range 4096,sourceSlice i)=13162273810097985536 := join sourceSlice 4064 32 13061893479699460944 100380330398524592 p126 source127
  have p128 : (∑ i∈Finset.range 4128,sourceSlice i)=13262615404318193840 := join sourceSlice 4096 32 13162273810097985536 100341594220208304 p127 source128
  have p129 : (∑ i∈Finset.range 4160,sourceSlice i)=13362918258766026080 := join sourceSlice 4128 32 13262615404318193840 100302854447832240 p128 source129
  have p130 : (∑ i∈Finset.range 4192,sourceSlice i)=13463182369847422480 := join sourceSlice 4160 32 13362918258766026080 100264111081396400 p129 source130
  have p131 : (∑ i∈Finset.range 4224,sourceSlice i)=13563407733968323264 := join sourceSlice 4192 32 13463182369847422480 100225364120900784 p130 source131
  have p132 : (∑ i∈Finset.range 4256,sourceSlice i)=13663594347534668656 := join sourceSlice 4224 32 13563407733968323264 100186613566345392 p131 source132
  have p133 : (∑ i∈Finset.range 4288,sourceSlice i)=13763742206952398880 := join sourceSlice 4256 32 13663594347534668656 100147859417730224 p132 source133
  have p134 : (∑ i∈Finset.range 4320,sourceSlice i)=13863851308627454160 := join sourceSlice 4288 32 13763742206952398880 100109101675055280 p133 source134
  have p135 : (∑ i∈Finset.range 4352,sourceSlice i)=13963921648965774720 := join sourceSlice 4320 32 13863851308627454160 100070340338320560 p134 source135
  have p136 : (∑ i∈Finset.range 4384,sourceSlice i)=14063953224373300784 := join sourceSlice 4352 32 13963921648965774720 100031575407526064 p135 source136
  have p137 : (∑ i∈Finset.range 4416,sourceSlice i)=14163946031255972576 := join sourceSlice 4384 32 14063953224373300784 99992806882671792 p136 source137
  have p138 : (∑ i∈Finset.range 4448,sourceSlice i)=14263900066019730320 := join sourceSlice 4416 32 14163946031255972576 99954034763757744 p137 source138
  have p139 : (∑ i∈Finset.range 4480,sourceSlice i)=14363815325070514240 := join sourceSlice 4448 32 14263900066019730320 99915259050783920 p138 source139
  have p140 : (∑ i∈Finset.range 4512,sourceSlice i)=14463691804814264560 := join sourceSlice 4480 32 14363815325070514240 99876479743750320 p139 source140
  have p141 : (∑ i∈Finset.range 4544,sourceSlice i)=14563529501656921504 := join sourceSlice 4512 32 14463691804814264560 99837696842656944 p140 source141
  have p142 : (∑ i∈Finset.range 4576,sourceSlice i)=14663328412004425296 := join sourceSlice 4544 32 14563529501656921504 99798910347503792 p141 source142
  have p143 : (∑ i∈Finset.range 4608,sourceSlice i)=14763088532262716160 := join sourceSlice 4576 32 14663328412004425296 99760120258290864 p142 source143
  have p144 : (∑ i∈Finset.range 4640,sourceSlice i)=14862809858837734320 := join sourceSlice 4608 32 14763088532262716160 99721326575018160 p143 source144
  have p145 : (∑ i∈Finset.range 4672,sourceSlice i)=14962492388135420000 := join sourceSlice 4640 32 14862809858837734320 99682529297685680 p144 source145
  have p146 : (∑ i∈Finset.range 4704,sourceSlice i)=15062136116561713424 := join sourceSlice 4672 32 14962492388135420000 99643728426293424 p145 source146
  have p147 : (∑ i∈Finset.range 4736,sourceSlice i)=15161741040522554816 := join sourceSlice 4704 32 15062136116561713424 99604923960841392 p146 source147
  have p148 : (∑ i∈Finset.range 4768,sourceSlice i)=15261307156423884400 := join sourceSlice 4736 32 15161741040522554816 99566115901329584 p147 source148
  have p149 : (∑ i∈Finset.range 4800,sourceSlice i)=15360834460671642400 := join sourceSlice 4768 32 15261307156423884400 99527304247758000 p148 source149
  have p150 : (∑ i∈Finset.range 4832,sourceSlice i)=15460322949671769040 := join sourceSlice 4800 32 15360834460671642400 99488489000126640 p149 source150
  have p151 : (∑ i∈Finset.range 4864,sourceSlice i)=15559772619830204544 := join sourceSlice 4832 32 15460322949671769040 99449670158435504 p150 source151
  have p152 : (∑ i∈Finset.range 4896,sourceSlice i)=15659183467552889136 := join sourceSlice 4864 32 15559772619830204544 99410847722684592 p151 source152
  have p153 : (∑ i∈Finset.range 4928,sourceSlice i)=15758555489245763040 := join sourceSlice 4896 32 15659183467552889136 99372021692873904 p152 source153
  have p154 : (∑ i∈Finset.range 4960,sourceSlice i)=15857888681314766480 := join sourceSlice 4928 32 15758555489245763040 99333192069003440 p153 source154
  have p155 : (∑ i∈Finset.range 4992,sourceSlice i)=15957183040165839680 := join sourceSlice 4960 32 15857888681314766480 99294358851073200 p154 source155
  have p156 : (∑ i∈Finset.range 5024,sourceSlice i)=16056438562204922864 := join sourceSlice 4992 32 15957183040165839680 99255522039083184 p155 source156
  have p157 : (∑ i∈Finset.range 5056,sourceSlice i)=16155655243837956256 := join sourceSlice 5024 32 16056438562204922864 99216681633033392 p156 source157
  have p158 : (∑ i∈Finset.range 5085,sourceSlice i)=16243987414389002702 := join sourceSlice 5056 29 16155655243837956256 88332170551046446 p157 source158
  exact p158

private def cofactorSlice (k : ℕ) : ℕ :=
  ∑ r∈Finset.range 2,fastParityShear 1048575 129673654155 5083 71290 219364 k r

private theorem cofactor0 : (∑ i∈Finset.range 32,cofactorSlice (0+i))=105260813440077232 := by
  decide +kernel
private theorem cofactor1 : (∑ i∈Finset.range 32,cofactorSlice (32+i))=105222535854832048 := by
  decide +kernel
private theorem cofactor2 : (∑ i∈Finset.range 32,cofactorSlice (64+i))=105184254675527088 := by
  decide +kernel
private theorem cofactor3 : (∑ i∈Finset.range 32,cofactorSlice (96+i))=105145969902162352 := by
  decide +kernel
private theorem cofactor4 : (∑ i∈Finset.range 32,cofactorSlice (128+i))=105107681534737840 := by
  decide +kernel
private theorem cofactor5 : (∑ i∈Finset.range 32,cofactorSlice (160+i))=105069389573253552 := by
  decide +kernel
private theorem cofactor6 : (∑ i∈Finset.range 32,cofactorSlice (192+i))=105031094017709488 := by
  decide +kernel
private theorem cofactor7 : (∑ i∈Finset.range 32,cofactorSlice (224+i))=104992794868105648 := by
  decide +kernel
private theorem cofactor8 : (∑ i∈Finset.range 32,cofactorSlice (256+i))=104954492124442032 := by
  decide +kernel
private theorem cofactor9 : (∑ i∈Finset.range 32,cofactorSlice (288+i))=104916185786718640 := by
  decide +kernel
private theorem cofactor10 : (∑ i∈Finset.range 32,cofactorSlice (320+i))=104877875854935472 := by
  decide +kernel
private theorem cofactor11 : (∑ i∈Finset.range 32,cofactorSlice (352+i))=104839562329092528 := by
  decide +kernel
private theorem cofactor12 : (∑ i∈Finset.range 32,cofactorSlice (384+i))=104801245209189808 := by
  decide +kernel
private theorem cofactor13 : (∑ i∈Finset.range 32,cofactorSlice (416+i))=104762924495227312 := by
  decide +kernel
private theorem cofactor14 : (∑ i∈Finset.range 32,cofactorSlice (448+i))=104724600187205040 := by
  decide +kernel
private theorem cofactor15 : (∑ i∈Finset.range 32,cofactorSlice (480+i))=104686272285122992 := by
  decide +kernel
private theorem cofactor16 : (∑ i∈Finset.range 32,cofactorSlice (512+i))=104647940788981168 := by
  decide +kernel
private theorem cofactor17 : (∑ i∈Finset.range 32,cofactorSlice (544+i))=104609605698779568 := by
  decide +kernel
private theorem cofactor18 : (∑ i∈Finset.range 32,cofactorSlice (576+i))=104571267014518192 := by
  decide +kernel
private theorem cofactor19 : (∑ i∈Finset.range 32,cofactorSlice (608+i))=104532924736197040 := by
  decide +kernel
private theorem cofactor20 : (∑ i∈Finset.range 32,cofactorSlice (640+i))=104494578863816112 := by
  decide +kernel
private theorem cofactor21 : (∑ i∈Finset.range 32,cofactorSlice (672+i))=104456229397375408 := by
  decide +kernel
private theorem cofactor22 : (∑ i∈Finset.range 32,cofactorSlice (704+i))=104417876336874928 := by
  decide +kernel
private theorem cofactor23 : (∑ i∈Finset.range 32,cofactorSlice (736+i))=104379519682314672 := by
  decide +kernel
private theorem cofactor24 : (∑ i∈Finset.range 32,cofactorSlice (768+i))=104341159433694640 := by
  decide +kernel
private theorem cofactor25 : (∑ i∈Finset.range 32,cofactorSlice (800+i))=104302795591014832 := by
  decide +kernel
private theorem cofactor26 : (∑ i∈Finset.range 32,cofactorSlice (832+i))=104264428154275248 := by
  decide +kernel
private theorem cofactor27 : (∑ i∈Finset.range 32,cofactorSlice (864+i))=104226057123475888 := by
  decide +kernel
private theorem cofactor28 : (∑ i∈Finset.range 32,cofactorSlice (896+i))=104187682498616752 := by
  decide +kernel
private theorem cofactor29 : (∑ i∈Finset.range 32,cofactorSlice (928+i))=104149304279697840 := by
  decide +kernel
private theorem cofactor30 : (∑ i∈Finset.range 32,cofactorSlice (960+i))=104110922466719152 := by
  decide +kernel
private theorem cofactor31 : (∑ i∈Finset.range 32,cofactorSlice (992+i))=104072537059680688 := by
  decide +kernel
private theorem cofactor32 : (∑ i∈Finset.range 32,cofactorSlice (1024+i))=104034148058582448 := by
  decide +kernel
private theorem cofactor33 : (∑ i∈Finset.range 32,cofactorSlice (1056+i))=103995755463424432 := by
  decide +kernel
private theorem cofactor34 : (∑ i∈Finset.range 32,cofactorSlice (1088+i))=103957359274206640 := by
  decide +kernel
private theorem cofactor35 : (∑ i∈Finset.range 32,cofactorSlice (1120+i))=103918959490929072 := by
  decide +kernel
private theorem cofactor36 : (∑ i∈Finset.range 32,cofactorSlice (1152+i))=103880556113591728 := by
  decide +kernel
private theorem cofactor37 : (∑ i∈Finset.range 32,cofactorSlice (1184+i))=103842149142194608 := by
  decide +kernel
private theorem cofactor38 : (∑ i∈Finset.range 32,cofactorSlice (1216+i))=103803738576737712 := by
  decide +kernel
private theorem cofactor39 : (∑ i∈Finset.range 32,cofactorSlice (1248+i))=103765324417221040 := by
  decide +kernel
private theorem cofactor40 : (∑ i∈Finset.range 32,cofactorSlice (1280+i))=103726906663644592 := by
  decide +kernel
private theorem cofactor41 : (∑ i∈Finset.range 32,cofactorSlice (1312+i))=103688485316008368 := by
  decide +kernel
private theorem cofactor42 : (∑ i∈Finset.range 32,cofactorSlice (1344+i))=103650060374312368 := by
  decide +kernel
private theorem cofactor43 : (∑ i∈Finset.range 32,cofactorSlice (1376+i))=103611631838556592 := by
  decide +kernel
private theorem cofactor44 : (∑ i∈Finset.range 32,cofactorSlice (1408+i))=103573199708741040 := by
  decide +kernel
private theorem cofactor45 : (∑ i∈Finset.range 32,cofactorSlice (1440+i))=103534763984865712 := by
  decide +kernel
private theorem cofactor46 : (∑ i∈Finset.range 32,cofactorSlice (1472+i))=103496324666930608 := by
  decide +kernel
private theorem cofactor47 : (∑ i∈Finset.range 32,cofactorSlice (1504+i))=103457881754935728 := by
  decide +kernel
private theorem cofactor48 : (∑ i∈Finset.range 32,cofactorSlice (1536+i))=103419435248881072 := by
  decide +kernel
private theorem cofactor49 : (∑ i∈Finset.range 32,cofactorSlice (1568+i))=103380985148766640 := by
  decide +kernel
private theorem cofactor50 : (∑ i∈Finset.range 32,cofactorSlice (1600+i))=103342531454592432 := by
  decide +kernel
private theorem cofactor51 : (∑ i∈Finset.range 32,cofactorSlice (1632+i))=103304074166358448 := by
  decide +kernel
private theorem cofactor52 : (∑ i∈Finset.range 32,cofactorSlice (1664+i))=103265613284064688 := by
  decide +kernel
private theorem cofactor53 : (∑ i∈Finset.range 32,cofactorSlice (1696+i))=103227148807711152 := by
  decide +kernel
private theorem cofactor54 : (∑ i∈Finset.range 32,cofactorSlice (1728+i))=103188680737297840 := by
  decide +kernel
private theorem cofactor55 : (∑ i∈Finset.range 32,cofactorSlice (1760+i))=103150209072824752 := by
  decide +kernel
private theorem cofactor56 : (∑ i∈Finset.range 32,cofactorSlice (1792+i))=103111733814291888 := by
  decide +kernel
private theorem cofactor57 : (∑ i∈Finset.range 32,cofactorSlice (1824+i))=103073254961699248 := by
  decide +kernel
private theorem cofactor58 : (∑ i∈Finset.range 32,cofactorSlice (1856+i))=103034772515046832 := by
  decide +kernel
private theorem cofactor59 : (∑ i∈Finset.range 32,cofactorSlice (1888+i))=102996286474334640 := by
  decide +kernel
private theorem cofactor60 : (∑ i∈Finset.range 32,cofactorSlice (1920+i))=102957796839562672 := by
  decide +kernel
private theorem cofactor61 : (∑ i∈Finset.range 32,cofactorSlice (1952+i))=102919303610730928 := by
  decide +kernel
private theorem cofactor62 : (∑ i∈Finset.range 32,cofactorSlice (1984+i))=102880806787839408 := by
  decide +kernel
private theorem cofactor63 : (∑ i∈Finset.range 32,cofactorSlice (2016+i))=102842306370888112 := by
  decide +kernel
private theorem cofactor64 : (∑ i∈Finset.range 32,cofactorSlice (2048+i))=102803802359877040 := by
  decide +kernel
private theorem cofactor65 : (∑ i∈Finset.range 32,cofactorSlice (2080+i))=102765294754806192 := by
  decide +kernel
private theorem cofactor66 : (∑ i∈Finset.range 32,cofactorSlice (2112+i))=102726783555675568 := by
  decide +kernel
private theorem cofactor67 : (∑ i∈Finset.range 32,cofactorSlice (2144+i))=102688268762485168 := by
  decide +kernel
private theorem cofactor68 : (∑ i∈Finset.range 32,cofactorSlice (2176+i))=102649750375234992 := by
  decide +kernel
private theorem cofactor69 : (∑ i∈Finset.range 32,cofactorSlice (2208+i))=102611228393925040 := by
  decide +kernel
private theorem cofactor70 : (∑ i∈Finset.range 32,cofactorSlice (2240+i))=102572702818555312 := by
  decide +kernel
private theorem cofactor71 : (∑ i∈Finset.range 32,cofactorSlice (2272+i))=102534173649125808 := by
  decide +kernel
private theorem cofactor72 : (∑ i∈Finset.range 32,cofactorSlice (2304+i))=102495640885636528 := by
  decide +kernel
private theorem cofactor73 : (∑ i∈Finset.range 32,cofactorSlice (2336+i))=102457104528087472 := by
  decide +kernel
private theorem cofactor74 : (∑ i∈Finset.range 32,cofactorSlice (2368+i))=102418564576478640 := by
  decide +kernel
private theorem cofactor75 : (∑ i∈Finset.range 32,cofactorSlice (2400+i))=102380021030810032 := by
  decide +kernel
private theorem cofactor76 : (∑ i∈Finset.range 32,cofactorSlice (2432+i))=102341473891081648 := by
  decide +kernel
private theorem cofactor77 : (∑ i∈Finset.range 32,cofactorSlice (2464+i))=102302923157293488 := by
  decide +kernel
private theorem cofactor78 : (∑ i∈Finset.range 32,cofactorSlice (2496+i))=102264368829445552 := by
  decide +kernel
private theorem cofactor79 : (∑ i∈Finset.range 32,cofactorSlice (2528+i))=102225810907537840 := by
  decide +kernel
private theorem cofactor80 : (∑ i∈Finset.range 32,cofactorSlice (2560+i))=102187249391570352 := by
  decide +kernel
private theorem cofactor81 : (∑ i∈Finset.range 32,cofactorSlice (2592+i))=102148684281543088 := by
  decide +kernel
private theorem cofactor82 : (∑ i∈Finset.range 32,cofactorSlice (2624+i))=102110115577456048 := by
  decide +kernel
private theorem cofactor83 : (∑ i∈Finset.range 32,cofactorSlice (2656+i))=102071543279309232 := by
  decide +kernel
private theorem cofactor84 : (∑ i∈Finset.range 32,cofactorSlice (2688+i))=102032967387102640 := by
  decide +kernel
private theorem cofactor85 : (∑ i∈Finset.range 32,cofactorSlice (2720+i))=101994387900836272 := by
  decide +kernel
private theorem cofactor86 : (∑ i∈Finset.range 32,cofactorSlice (2752+i))=101955804820510128 := by
  decide +kernel
private theorem cofactor87 : (∑ i∈Finset.range 32,cofactorSlice (2784+i))=101917218146124208 := by
  decide +kernel
private theorem cofactor88 : (∑ i∈Finset.range 32,cofactorSlice (2816+i))=101878627877678512 := by
  decide +kernel
private theorem cofactor89 : (∑ i∈Finset.range 32,cofactorSlice (2848+i))=101840034015173040 := by
  decide +kernel
private theorem cofactor90 : (∑ i∈Finset.range 32,cofactorSlice (2880+i))=101801436558607792 := by
  decide +kernel
private theorem cofactor91 : (∑ i∈Finset.range 32,cofactorSlice (2912+i))=101762835507982768 := by
  decide +kernel
private theorem cofactor92 : (∑ i∈Finset.range 32,cofactorSlice (2944+i))=101724230863297968 := by
  decide +kernel
private theorem cofactor93 : (∑ i∈Finset.range 32,cofactorSlice (2976+i))=101685622624553392 := by
  decide +kernel
private theorem cofactor94 : (∑ i∈Finset.range 32,cofactorSlice (3008+i))=101647010791749040 := by
  decide +kernel
private theorem cofactor95 : (∑ i∈Finset.range 32,cofactorSlice (3040+i))=101608395364884912 := by
  decide +kernel
private theorem cofactor96 : (∑ i∈Finset.range 32,cofactorSlice (3072+i))=101569776343961008 := by
  decide +kernel
private theorem cofactor97 : (∑ i∈Finset.range 32,cofactorSlice (3104+i))=101531153728977328 := by
  decide +kernel
private theorem cofactor98 : (∑ i∈Finset.range 32,cofactorSlice (3136+i))=101492527519933872 := by
  decide +kernel
private theorem cofactor99 : (∑ i∈Finset.range 32,cofactorSlice (3168+i))=101453897716830640 := by
  decide +kernel
private theorem cofactor100 : (∑ i∈Finset.range 32,cofactorSlice (3200+i))=101415264319667632 := by
  decide +kernel
private theorem cofactor101 : (∑ i∈Finset.range 32,cofactorSlice (3232+i))=101376627328444848 := by
  decide +kernel
private theorem cofactor102 : (∑ i∈Finset.range 32,cofactorSlice (3264+i))=101337986743162288 := by
  decide +kernel
private theorem cofactor103 : (∑ i∈Finset.range 32,cofactorSlice (3296+i))=101299342563819952 := by
  decide +kernel
private theorem cofactor104 : (∑ i∈Finset.range 32,cofactorSlice (3328+i))=101260694790417840 := by
  decide +kernel
private theorem cofactor105 : (∑ i∈Finset.range 32,cofactorSlice (3360+i))=101222043422955952 := by
  decide +kernel
private theorem cofactor106 : (∑ i∈Finset.range 32,cofactorSlice (3392+i))=101183388461434288 := by
  decide +kernel
private theorem cofactor107 : (∑ i∈Finset.range 32,cofactorSlice (3424+i))=101144729905852848 := by
  decide +kernel
private theorem cofactor108 : (∑ i∈Finset.range 32,cofactorSlice (3456+i))=101106067756211632 := by
  decide +kernel
private theorem cofactor109 : (∑ i∈Finset.range 32,cofactorSlice (3488+i))=101067402012510640 := by
  decide +kernel
private theorem cofactor110 : (∑ i∈Finset.range 32,cofactorSlice (3520+i))=101028732674749872 := by
  decide +kernel
private theorem cofactor111 : (∑ i∈Finset.range 32,cofactorSlice (3552+i))=100990059742929328 := by
  decide +kernel
private theorem cofactor112 : (∑ i∈Finset.range 32,cofactorSlice (3584+i))=100951383217049008 := by
  decide +kernel
private theorem cofactor113 : (∑ i∈Finset.range 32,cofactorSlice (3616+i))=100912703097108912 := by
  decide +kernel
private theorem cofactor114 : (∑ i∈Finset.range 32,cofactorSlice (3648+i))=100874019383109040 := by
  decide +kernel
private theorem cofactor115 : (∑ i∈Finset.range 32,cofactorSlice (3680+i))=100835332075049392 := by
  decide +kernel
private theorem cofactor116 : (∑ i∈Finset.range 32,cofactorSlice (3712+i))=100796641172929968 := by
  decide +kernel
private theorem cofactor117 : (∑ i∈Finset.range 32,cofactorSlice (3744+i))=100757946676750768 := by
  decide +kernel
private theorem cofactor118 : (∑ i∈Finset.range 32,cofactorSlice (3776+i))=100719248586511792 := by
  decide +kernel
private theorem cofactor119 : (∑ i∈Finset.range 32,cofactorSlice (3808+i))=100680546902213040 := by
  decide +kernel
private theorem cofactor120 : (∑ i∈Finset.range 32,cofactorSlice (3840+i))=100641841623854512 := by
  decide +kernel
private theorem cofactor121 : (∑ i∈Finset.range 32,cofactorSlice (3872+i))=100603132751436208 := by
  decide +kernel
private theorem cofactor122 : (∑ i∈Finset.range 32,cofactorSlice (3904+i))=100564420284958128 := by
  decide +kernel
private theorem cofactor123 : (∑ i∈Finset.range 32,cofactorSlice (3936+i))=100525704224420272 := by
  decide +kernel
private theorem cofactor124 : (∑ i∈Finset.range 32,cofactorSlice (3968+i))=100486984569822640 := by
  decide +kernel
private theorem cofactor125 : (∑ i∈Finset.range 32,cofactorSlice (4000+i))=100448261321165232 := by
  decide +kernel
private theorem cofactor126 : (∑ i∈Finset.range 32,cofactorSlice (4032+i))=100409534478448048 := by
  decide +kernel
private theorem cofactor127 : (∑ i∈Finset.range 32,cofactorSlice (4064+i))=100370804041671088 := by
  decide +kernel
private theorem cofactor128 : (∑ i∈Finset.range 32,cofactorSlice (4096+i))=100332070010834352 := by
  decide +kernel
private theorem cofactor129 : (∑ i∈Finset.range 32,cofactorSlice (4128+i))=100293332385937840 := by
  decide +kernel
private theorem cofactor130 : (∑ i∈Finset.range 32,cofactorSlice (4160+i))=100254591166981552 := by
  decide +kernel
private theorem cofactor131 : (∑ i∈Finset.range 32,cofactorSlice (4192+i))=100215846353965488 := by
  decide +kernel
private theorem cofactor132 : (∑ i∈Finset.range 32,cofactorSlice (4224+i))=100177097946889648 := by
  decide +kernel
private theorem cofactor133 : (∑ i∈Finset.range 32,cofactorSlice (4256+i))=100138345945754032 := by
  decide +kernel
private theorem cofactor134 : (∑ i∈Finset.range 32,cofactorSlice (4288+i))=100099590350558640 := by
  decide +kernel
private theorem cofactor135 : (∑ i∈Finset.range 32,cofactorSlice (4320+i))=100060831161303472 := by
  decide +kernel
private theorem cofactor136 : (∑ i∈Finset.range 32,cofactorSlice (4352+i))=100022068377988528 := by
  decide +kernel
private theorem cofactor137 : (∑ i∈Finset.range 32,cofactorSlice (4384+i))=99983302000613808 := by
  decide +kernel
private theorem cofactor138 : (∑ i∈Finset.range 32,cofactorSlice (4416+i))=99944532029179312 := by
  decide +kernel
private theorem cofactor139 : (∑ i∈Finset.range 32,cofactorSlice (4448+i))=99905758463685040 := by
  decide +kernel
private theorem cofactor140 : (∑ i∈Finset.range 32,cofactorSlice (4480+i))=99866981304130992 := by
  decide +kernel
private theorem cofactor141 : (∑ i∈Finset.range 32,cofactorSlice (4512+i))=99828200550517168 := by
  decide +kernel
private theorem cofactor142 : (∑ i∈Finset.range 32,cofactorSlice (4544+i))=99789416202843568 := by
  decide +kernel
private theorem cofactor143 : (∑ i∈Finset.range 32,cofactorSlice (4576+i))=99750628261110192 := by
  decide +kernel
private theorem cofactor144 : (∑ i∈Finset.range 32,cofactorSlice (4608+i))=99711836725317040 := by
  decide +kernel
private theorem cofactor145 : (∑ i∈Finset.range 32,cofactorSlice (4640+i))=99673041595464112 := by
  decide +kernel
private theorem cofactor146 : (∑ i∈Finset.range 32,cofactorSlice (4672+i))=99634242871551408 := by
  decide +kernel
private theorem cofactor147 : (∑ i∈Finset.range 32,cofactorSlice (4704+i))=99595440553578928 := by
  decide +kernel
private theorem cofactor148 : (∑ i∈Finset.range 32,cofactorSlice (4736+i))=99556634641546672 := by
  decide +kernel
private theorem cofactor149 : (∑ i∈Finset.range 32,cofactorSlice (4768+i))=99517825135454640 := by
  decide +kernel
private theorem cofactor150 : (∑ i∈Finset.range 32,cofactorSlice (4800+i))=99479012035302832 := by
  decide +kernel
private theorem cofactor151 : (∑ i∈Finset.range 32,cofactorSlice (4832+i))=99440195341091248 := by
  decide +kernel
private theorem cofactor152 : (∑ i∈Finset.range 32,cofactorSlice (4864+i))=99401375052819888 := by
  decide +kernel
private theorem cofactor153 : (∑ i∈Finset.range 32,cofactorSlice (4896+i))=99362551170488752 := by
  decide +kernel
private theorem cofactor154 : (∑ i∈Finset.range 32,cofactorSlice (4928+i))=99323723694097840 := by
  decide +kernel
private theorem cofactor155 : (∑ i∈Finset.range 32,cofactorSlice (4960+i))=99284892623647152 := by
  decide +kernel
private theorem cofactor156 : (∑ i∈Finset.range 32,cofactorSlice (4992+i))=99246057959136688 := by
  decide +kernel
private theorem cofactor157 : (∑ i∈Finset.range 32,cofactorSlice (5024+i))=99207219700566448 := by
  decide +kernel
private theorem cofactor158 : (∑ i∈Finset.range 28,cofactorSlice (5056+i))=85225188719624926 := by
  decide +kernel

private theorem cofactor_count : fastShearCount 1048575 129673654155 5083 71290 219364=16239358812038920574 := by
  have p0 : (∑ i∈Finset.range 32,cofactorSlice i)=105260813440077232 := by simpa only [Nat.zero_add] using cofactor0
  have p1 : (∑ i∈Finset.range 64,cofactorSlice i)=210483349294909280 := join cofactorSlice 32 32 105260813440077232 105222535854832048 p0 cofactor1
  have p2 : (∑ i∈Finset.range 96,cofactorSlice i)=315667603970436368 := join cofactorSlice 64 32 210483349294909280 105184254675527088 p1 cofactor2
  have p3 : (∑ i∈Finset.range 128,cofactorSlice i)=420813573872598720 := join cofactorSlice 96 32 315667603970436368 105145969902162352 p2 cofactor3
  have p4 : (∑ i∈Finset.range 160,cofactorSlice i)=525921255407336560 := join cofactorSlice 128 32 420813573872598720 105107681534737840 p3 cofactor4
  have p5 : (∑ i∈Finset.range 192,cofactorSlice i)=630990644980590112 := join cofactorSlice 160 32 525921255407336560 105069389573253552 p4 cofactor5
  have p6 : (∑ i∈Finset.range 224,cofactorSlice i)=736021738998299600 := join cofactorSlice 192 32 630990644980590112 105031094017709488 p5 cofactor6
  have p7 : (∑ i∈Finset.range 256,cofactorSlice i)=841014533866405248 := join cofactorSlice 224 32 736021738998299600 104992794868105648 p6 cofactor7
  have p8 : (∑ i∈Finset.range 288,cofactorSlice i)=945969025990847280 := join cofactorSlice 256 32 841014533866405248 104954492124442032 p7 cofactor8
  have p9 : (∑ i∈Finset.range 320,cofactorSlice i)=1050885211777565920 := join cofactorSlice 288 32 945969025990847280 104916185786718640 p8 cofactor9
  have p10 : (∑ i∈Finset.range 352,cofactorSlice i)=1155763087632501392 := join cofactorSlice 320 32 1050885211777565920 104877875854935472 p9 cofactor10
  have p11 : (∑ i∈Finset.range 384,cofactorSlice i)=1260602649961593920 := join cofactorSlice 352 32 1155763087632501392 104839562329092528 p10 cofactor11
  have p12 : (∑ i∈Finset.range 416,cofactorSlice i)=1365403895170783728 := join cofactorSlice 384 32 1260602649961593920 104801245209189808 p11 cofactor12
  have p13 : (∑ i∈Finset.range 448,cofactorSlice i)=1470166819666011040 := join cofactorSlice 416 32 1365403895170783728 104762924495227312 p12 cofactor13
  have p14 : (∑ i∈Finset.range 480,cofactorSlice i)=1574891419853216080 := join cofactorSlice 448 32 1470166819666011040 104724600187205040 p13 cofactor14
  have p15 : (∑ i∈Finset.range 512,cofactorSlice i)=1679577692138339072 := join cofactorSlice 480 32 1574891419853216080 104686272285122992 p14 cofactor15
  have p16 : (∑ i∈Finset.range 544,cofactorSlice i)=1784225632927320240 := join cofactorSlice 512 32 1679577692138339072 104647940788981168 p15 cofactor16
  have p17 : (∑ i∈Finset.range 576,cofactorSlice i)=1888835238626099808 := join cofactorSlice 544 32 1784225632927320240 104609605698779568 p16 cofactor17
  have p18 : (∑ i∈Finset.range 608,cofactorSlice i)=1993406505640618000 := join cofactorSlice 576 32 1888835238626099808 104571267014518192 p17 cofactor18
  have p19 : (∑ i∈Finset.range 640,cofactorSlice i)=2097939430376815040 := join cofactorSlice 608 32 1993406505640618000 104532924736197040 p18 cofactor19
  have p20 : (∑ i∈Finset.range 672,cofactorSlice i)=2202434009240631152 := join cofactorSlice 640 32 2097939430376815040 104494578863816112 p19 cofactor20
  have p21 : (∑ i∈Finset.range 704,cofactorSlice i)=2306890238638006560 := join cofactorSlice 672 32 2202434009240631152 104456229397375408 p20 cofactor21
  have p22 : (∑ i∈Finset.range 736,cofactorSlice i)=2411308114974881488 := join cofactorSlice 704 32 2306890238638006560 104417876336874928 p21 cofactor22
  have p23 : (∑ i∈Finset.range 768,cofactorSlice i)=2515687634657196160 := join cofactorSlice 736 32 2411308114974881488 104379519682314672 p22 cofactor23
  have p24 : (∑ i∈Finset.range 800,cofactorSlice i)=2620028794090890800 := join cofactorSlice 768 32 2515687634657196160 104341159433694640 p23 cofactor24
  have p25 : (∑ i∈Finset.range 832,cofactorSlice i)=2724331589681905632 := join cofactorSlice 800 32 2620028794090890800 104302795591014832 p24 cofactor25
  have p26 : (∑ i∈Finset.range 864,cofactorSlice i)=2828596017836180880 := join cofactorSlice 832 32 2724331589681905632 104264428154275248 p25 cofactor26
  have p27 : (∑ i∈Finset.range 896,cofactorSlice i)=2932822074959656768 := join cofactorSlice 864 32 2828596017836180880 104226057123475888 p26 cofactor27
  have p28 : (∑ i∈Finset.range 928,cofactorSlice i)=3037009757458273520 := join cofactorSlice 896 32 2932822074959656768 104187682498616752 p27 cofactor28
  have p29 : (∑ i∈Finset.range 960,cofactorSlice i)=3141159061737971360 := join cofactorSlice 928 32 3037009757458273520 104149304279697840 p28 cofactor29
  have p30 : (∑ i∈Finset.range 992,cofactorSlice i)=3245269984204690512 := join cofactorSlice 960 32 3141159061737971360 104110922466719152 p29 cofactor30
  have p31 : (∑ i∈Finset.range 1024,cofactorSlice i)=3349342521264371200 := join cofactorSlice 992 32 3245269984204690512 104072537059680688 p30 cofactor31
  have p32 : (∑ i∈Finset.range 1056,cofactorSlice i)=3453376669322953648 := join cofactorSlice 1024 32 3349342521264371200 104034148058582448 p31 cofactor32
  have p33 : (∑ i∈Finset.range 1088,cofactorSlice i)=3557372424786378080 := join cofactorSlice 1056 32 3453376669322953648 103995755463424432 p32 cofactor33
  have p34 : (∑ i∈Finset.range 1120,cofactorSlice i)=3661329784060584720 := join cofactorSlice 1088 32 3557372424786378080 103957359274206640 p33 cofactor34
  have p35 : (∑ i∈Finset.range 1152,cofactorSlice i)=3765248743551513792 := join cofactorSlice 1120 32 3661329784060584720 103918959490929072 p34 cofactor35
  have p36 : (∑ i∈Finset.range 1184,cofactorSlice i)=3869129299665105520 := join cofactorSlice 1152 32 3765248743551513792 103880556113591728 p35 cofactor36
  have p37 : (∑ i∈Finset.range 1216,cofactorSlice i)=3972971448807300128 := join cofactorSlice 1184 32 3869129299665105520 103842149142194608 p36 cofactor37
  have p38 : (∑ i∈Finset.range 1248,cofactorSlice i)=4076775187384037840 := join cofactorSlice 1216 32 3972971448807300128 103803738576737712 p37 cofactor38
  have p39 : (∑ i∈Finset.range 1280,cofactorSlice i)=4180540511801258880 := join cofactorSlice 1248 32 4076775187384037840 103765324417221040 p38 cofactor39
  have p40 : (∑ i∈Finset.range 1312,cofactorSlice i)=4284267418464903472 := join cofactorSlice 1280 32 4180540511801258880 103726906663644592 p39 cofactor40
  have p41 : (∑ i∈Finset.range 1344,cofactorSlice i)=4387955903780911840 := join cofactorSlice 1312 32 4284267418464903472 103688485316008368 p40 cofactor41
  have p42 : (∑ i∈Finset.range 1376,cofactorSlice i)=4491605964155224208 := join cofactorSlice 1344 32 4387955903780911840 103650060374312368 p41 cofactor42
  have p43 : (∑ i∈Finset.range 1408,cofactorSlice i)=4595217595993780800 := join cofactorSlice 1376 32 4491605964155224208 103611631838556592 p42 cofactor43
  have p44 : (∑ i∈Finset.range 1440,cofactorSlice i)=4698790795702521840 := join cofactorSlice 1408 32 4595217595993780800 103573199708741040 p43 cofactor44
  have p45 : (∑ i∈Finset.range 1472,cofactorSlice i)=4802325559687387552 := join cofactorSlice 1440 32 4698790795702521840 103534763984865712 p44 cofactor45
  have p46 : (∑ i∈Finset.range 1504,cofactorSlice i)=4905821884354318160 := join cofactorSlice 1472 32 4802325559687387552 103496324666930608 p45 cofactor46
  have p47 : (∑ i∈Finset.range 1536,cofactorSlice i)=5009279766109253888 := join cofactorSlice 1504 32 4905821884354318160 103457881754935728 p46 cofactor47
  have p48 : (∑ i∈Finset.range 1568,cofactorSlice i)=5112699201358134960 := join cofactorSlice 1536 32 5009279766109253888 103419435248881072 p47 cofactor48
  have p49 : (∑ i∈Finset.range 1600,cofactorSlice i)=5216080186506901600 := join cofactorSlice 1568 32 5112699201358134960 103380985148766640 p48 cofactor49
  have p50 : (∑ i∈Finset.range 1632,cofactorSlice i)=5319422717961494032 := join cofactorSlice 1600 32 5216080186506901600 103342531454592432 p49 cofactor50
  have p51 : (∑ i∈Finset.range 1664,cofactorSlice i)=5422726792127852480 := join cofactorSlice 1632 32 5319422717961494032 103304074166358448 p50 cofactor51
  have p52 : (∑ i∈Finset.range 1696,cofactorSlice i)=5525992405411917168 := join cofactorSlice 1664 32 5422726792127852480 103265613284064688 p51 cofactor52
  have p53 : (∑ i∈Finset.range 1728,cofactorSlice i)=5629219554219628320 := join cofactorSlice 1696 32 5525992405411917168 103227148807711152 p52 cofactor53
  have p54 : (∑ i∈Finset.range 1760,cofactorSlice i)=5732408234956926160 := join cofactorSlice 1728 32 5629219554219628320 103188680737297840 p53 cofactor54
  have p55 : (∑ i∈Finset.range 1792,cofactorSlice i)=5835558444029750912 := join cofactorSlice 1760 32 5732408234956926160 103150209072824752 p54 cofactor55
  have p56 : (∑ i∈Finset.range 1824,cofactorSlice i)=5938670177844042800 := join cofactorSlice 1792 32 5835558444029750912 103111733814291888 p55 cofactor56
  have p57 : (∑ i∈Finset.range 1856,cofactorSlice i)=6041743432805742048 := join cofactorSlice 1824 32 5938670177844042800 103073254961699248 p56 cofactor57
  have p58 : (∑ i∈Finset.range 1888,cofactorSlice i)=6144778205320788880 := join cofactorSlice 1856 32 6041743432805742048 103034772515046832 p57 cofactor58
  have p59 : (∑ i∈Finset.range 1920,cofactorSlice i)=6247774491795123520 := join cofactorSlice 1888 32 6144778205320788880 102996286474334640 p58 cofactor59
  have p60 : (∑ i∈Finset.range 1952,cofactorSlice i)=6350732288634686192 := join cofactorSlice 1920 32 6247774491795123520 102957796839562672 p59 cofactor60
  have p61 : (∑ i∈Finset.range 1984,cofactorSlice i)=6453651592245417120 := join cofactorSlice 1952 32 6350732288634686192 102919303610730928 p60 cofactor61
  have p62 : (∑ i∈Finset.range 2016,cofactorSlice i)=6556532399033256528 := join cofactorSlice 1984 32 6453651592245417120 102880806787839408 p61 cofactor62
  have p63 : (∑ i∈Finset.range 2048,cofactorSlice i)=6659374705404144640 := join cofactorSlice 2016 32 6556532399033256528 102842306370888112 p62 cofactor63
  have p64 : (∑ i∈Finset.range 2080,cofactorSlice i)=6762178507764021680 := join cofactorSlice 2048 32 6659374705404144640 102803802359877040 p63 cofactor64
  have p65 : (∑ i∈Finset.range 2112,cofactorSlice i)=6864943802518827872 := join cofactorSlice 2080 32 6762178507764021680 102765294754806192 p64 cofactor65
  have p66 : (∑ i∈Finset.range 2144,cofactorSlice i)=6967670586074503440 := join cofactorSlice 2112 32 6864943802518827872 102726783555675568 p65 cofactor66
  have p67 : (∑ i∈Finset.range 2176,cofactorSlice i)=7070358854836988608 := join cofactorSlice 2144 32 6967670586074503440 102688268762485168 p66 cofactor67
  have p68 : (∑ i∈Finset.range 2208,cofactorSlice i)=7173008605212223600 := join cofactorSlice 2176 32 7070358854836988608 102649750375234992 p67 cofactor68
  have p69 : (∑ i∈Finset.range 2240,cofactorSlice i)=7275619833606148640 := join cofactorSlice 2208 32 7173008605212223600 102611228393925040 p68 cofactor69
  have p70 : (∑ i∈Finset.range 2272,cofactorSlice i)=7378192536424703952 := join cofactorSlice 2240 32 7275619833606148640 102572702818555312 p69 cofactor70
  have p71 : (∑ i∈Finset.range 2304,cofactorSlice i)=7480726710073829760 := join cofactorSlice 2272 32 7378192536424703952 102534173649125808 p70 cofactor71
  have p72 : (∑ i∈Finset.range 2336,cofactorSlice i)=7583222350959466288 := join cofactorSlice 2304 32 7480726710073829760 102495640885636528 p71 cofactor72
  have p73 : (∑ i∈Finset.range 2368,cofactorSlice i)=7685679455487553760 := join cofactorSlice 2336 32 7583222350959466288 102457104528087472 p72 cofactor73
  have p74 : (∑ i∈Finset.range 2400,cofactorSlice i)=7788098020064032400 := join cofactorSlice 2368 32 7685679455487553760 102418564576478640 p73 cofactor74
  have p75 : (∑ i∈Finset.range 2432,cofactorSlice i)=7890478041094842432 := join cofactorSlice 2400 32 7788098020064032400 102380021030810032 p74 cofactor75
  have p76 : (∑ i∈Finset.range 2464,cofactorSlice i)=7992819514985924080 := join cofactorSlice 2432 32 7890478041094842432 102341473891081648 p75 cofactor76
  have p77 : (∑ i∈Finset.range 2496,cofactorSlice i)=8095122438143217568 := join cofactorSlice 2464 32 7992819514985924080 102302923157293488 p76 cofactor77
  have p78 : (∑ i∈Finset.range 2528,cofactorSlice i)=8197386806972663120 := join cofactorSlice 2496 32 8095122438143217568 102264368829445552 p77 cofactor78
  have p79 : (∑ i∈Finset.range 2560,cofactorSlice i)=8299612617880200960 := join cofactorSlice 2528 32 8197386806972663120 102225810907537840 p78 cofactor79
  have p80 : (∑ i∈Finset.range 2592,cofactorSlice i)=8401799867271771312 := join cofactorSlice 2560 32 8299612617880200960 102187249391570352 p79 cofactor80
  have p81 : (∑ i∈Finset.range 2624,cofactorSlice i)=8503948551553314400 := join cofactorSlice 2592 32 8401799867271771312 102148684281543088 p80 cofactor81
  have p82 : (∑ i∈Finset.range 2656,cofactorSlice i)=8606058667130770448 := join cofactorSlice 2624 32 8503948551553314400 102110115577456048 p81 cofactor82
  have p83 : (∑ i∈Finset.range 2688,cofactorSlice i)=8708130210410079680 := join cofactorSlice 2656 32 8606058667130770448 102071543279309232 p82 cofactor83
  have p84 : (∑ i∈Finset.range 2720,cofactorSlice i)=8810163177797182320 := join cofactorSlice 2688 32 8708130210410079680 102032967387102640 p83 cofactor84
  have p85 : (∑ i∈Finset.range 2752,cofactorSlice i)=8912157565698018592 := join cofactorSlice 2720 32 8810163177797182320 101994387900836272 p84 cofactor85
  have p86 : (∑ i∈Finset.range 2784,cofactorSlice i)=9014113370518528720 := join cofactorSlice 2752 32 8912157565698018592 101955804820510128 p85 cofactor86
  have p87 : (∑ i∈Finset.range 2816,cofactorSlice i)=9116030588664652928 := join cofactorSlice 2784 32 9014113370518528720 101917218146124208 p86 cofactor87
  have p88 : (∑ i∈Finset.range 2848,cofactorSlice i)=9217909216542331440 := join cofactorSlice 2816 32 9116030588664652928 101878627877678512 p87 cofactor88
  have p89 : (∑ i∈Finset.range 2880,cofactorSlice i)=9319749250557504480 := join cofactorSlice 2848 32 9217909216542331440 101840034015173040 p88 cofactor89
  have p90 : (∑ i∈Finset.range 2912,cofactorSlice i)=9421550687116112272 := join cofactorSlice 2880 32 9319749250557504480 101801436558607792 p89 cofactor90
  have p91 : (∑ i∈Finset.range 2944,cofactorSlice i)=9523313522624095040 := join cofactorSlice 2912 32 9421550687116112272 101762835507982768 p90 cofactor91
  have p92 : (∑ i∈Finset.range 2976,cofactorSlice i)=9625037753487393008 := join cofactorSlice 2944 32 9523313522624095040 101724230863297968 p91 cofactor92
  have p93 : (∑ i∈Finset.range 3008,cofactorSlice i)=9726723376111946400 := join cofactorSlice 2976 32 9625037753487393008 101685622624553392 p92 cofactor93
  have p94 : (∑ i∈Finset.range 3040,cofactorSlice i)=9828370386903695440 := join cofactorSlice 3008 32 9726723376111946400 101647010791749040 p93 cofactor94
  have p95 : (∑ i∈Finset.range 3072,cofactorSlice i)=9929978782268580352 := join cofactorSlice 3040 32 9828370386903695440 101608395364884912 p94 cofactor95
  have p96 : (∑ i∈Finset.range 3104,cofactorSlice i)=10031548558612541360 := join cofactorSlice 3072 32 9929978782268580352 101569776343961008 p95 cofactor96
  have p97 : (∑ i∈Finset.range 3136,cofactorSlice i)=10133079712341518688 := join cofactorSlice 3104 32 10031548558612541360 101531153728977328 p96 cofactor97
  have p98 : (∑ i∈Finset.range 3168,cofactorSlice i)=10234572239861452560 := join cofactorSlice 3136 32 10133079712341518688 101492527519933872 p97 cofactor98
  have p99 : (∑ i∈Finset.range 3200,cofactorSlice i)=10336026137578283200 := join cofactorSlice 3168 32 10234572239861452560 101453897716830640 p98 cofactor99
  have p100 : (∑ i∈Finset.range 3232,cofactorSlice i)=10437441401897950832 := join cofactorSlice 3200 32 10336026137578283200 101415264319667632 p99 cofactor100
  have p101 : (∑ i∈Finset.range 3264,cofactorSlice i)=10538818029226395680 := join cofactorSlice 3232 32 10437441401897950832 101376627328444848 p100 cofactor101
  have p102 : (∑ i∈Finset.range 3296,cofactorSlice i)=10640156015969557968 := join cofactorSlice 3264 32 10538818029226395680 101337986743162288 p101 cofactor102
  have p103 : (∑ i∈Finset.range 3328,cofactorSlice i)=10741455358533377920 := join cofactorSlice 3296 32 10640156015969557968 101299342563819952 p102 cofactor103
  have p104 : (∑ i∈Finset.range 3360,cofactorSlice i)=10842716053323795760 := join cofactorSlice 3328 32 10741455358533377920 101260694790417840 p103 cofactor104
  have p105 : (∑ i∈Finset.range 3392,cofactorSlice i)=10943938096746751712 := join cofactorSlice 3360 32 10842716053323795760 101222043422955952 p104 cofactor105
  have p106 : (∑ i∈Finset.range 3424,cofactorSlice i)=11045121485208186000 := join cofactorSlice 3392 32 10943938096746751712 101183388461434288 p105 cofactor106
  have p107 : (∑ i∈Finset.range 3456,cofactorSlice i)=11146266215114038848 := join cofactorSlice 3424 32 11045121485208186000 101144729905852848 p106 cofactor107
  have p108 : (∑ i∈Finset.range 3488,cofactorSlice i)=11247372282870250480 := join cofactorSlice 3456 32 11146266215114038848 101106067756211632 p107 cofactor108
  have p109 : (∑ i∈Finset.range 3520,cofactorSlice i)=11348439684882761120 := join cofactorSlice 3488 32 11247372282870250480 101067402012510640 p108 cofactor109
  have p110 : (∑ i∈Finset.range 3552,cofactorSlice i)=11449468417557510992 := join cofactorSlice 3520 32 11348439684882761120 101028732674749872 p109 cofactor110
  have p111 : (∑ i∈Finset.range 3584,cofactorSlice i)=11550458477300440320 := join cofactorSlice 3552 32 11449468417557510992 100990059742929328 p110 cofactor111
  have p112 : (∑ i∈Finset.range 3616,cofactorSlice i)=11651409860517489328 := join cofactorSlice 3584 32 11550458477300440320 100951383217049008 p111 cofactor112
  have p113 : (∑ i∈Finset.range 3648,cofactorSlice i)=11752322563614598240 := join cofactorSlice 3616 32 11651409860517489328 100912703097108912 p112 cofactor113
  have p114 : (∑ i∈Finset.range 3680,cofactorSlice i)=11853196582997707280 := join cofactorSlice 3648 32 11752322563614598240 100874019383109040 p113 cofactor114
  have p115 : (∑ i∈Finset.range 3712,cofactorSlice i)=11954031915072756672 := join cofactorSlice 3680 32 11853196582997707280 100835332075049392 p114 cofactor115
  have p116 : (∑ i∈Finset.range 3744,cofactorSlice i)=12054828556245686640 := join cofactorSlice 3712 32 11954031915072756672 100796641172929968 p115 cofactor116
  have p117 : (∑ i∈Finset.range 3776,cofactorSlice i)=12155586502922437408 := join cofactorSlice 3744 32 12054828556245686640 100757946676750768 p116 cofactor117
  have p118 : (∑ i∈Finset.range 3808,cofactorSlice i)=12256305751508949200 := join cofactorSlice 3776 32 12155586502922437408 100719248586511792 p117 cofactor118
  have p119 : (∑ i∈Finset.range 3840,cofactorSlice i)=12356986298411162240 := join cofactorSlice 3808 32 12256305751508949200 100680546902213040 p118 cofactor119
  have p120 : (∑ i∈Finset.range 3872,cofactorSlice i)=12457628140035016752 := join cofactorSlice 3840 32 12356986298411162240 100641841623854512 p119 cofactor120
  have p121 : (∑ i∈Finset.range 3904,cofactorSlice i)=12558231272786452960 := join cofactorSlice 3872 32 12457628140035016752 100603132751436208 p120 cofactor121
  have p122 : (∑ i∈Finset.range 3936,cofactorSlice i)=12658795693071411088 := join cofactorSlice 3904 32 12558231272786452960 100564420284958128 p121 cofactor122
  have p123 : (∑ i∈Finset.range 3968,cofactorSlice i)=12759321397295831360 := join cofactorSlice 3936 32 12658795693071411088 100525704224420272 p122 cofactor123
  have p124 : (∑ i∈Finset.range 4000,cofactorSlice i)=12859808381865654000 := join cofactorSlice 3968 32 12759321397295831360 100486984569822640 p123 cofactor124
  have p125 : (∑ i∈Finset.range 4032,cofactorSlice i)=12960256643186819232 := join cofactorSlice 4000 32 12859808381865654000 100448261321165232 p124 cofactor125
  have p126 : (∑ i∈Finset.range 4064,cofactorSlice i)=13060666177665267280 := join cofactorSlice 4032 32 12960256643186819232 100409534478448048 p125 cofactor126
  have p127 : (∑ i∈Finset.range 4096,cofactorSlice i)=13161036981706938368 := join cofactorSlice 4064 32 13060666177665267280 100370804041671088 p126 cofactor127
  have p128 : (∑ i∈Finset.range 4128,cofactorSlice i)=13261369051717772720 := join cofactorSlice 4096 32 13161036981706938368 100332070010834352 p127 cofactor128
  have p129 : (∑ i∈Finset.range 4160,cofactorSlice i)=13361662384103710560 := join cofactorSlice 4128 32 13261369051717772720 100293332385937840 p128 cofactor129
  have p130 : (∑ i∈Finset.range 4192,cofactorSlice i)=13461916975270692112 := join cofactorSlice 4160 32 13361662384103710560 100254591166981552 p129 cofactor130
  have p131 : (∑ i∈Finset.range 4224,cofactorSlice i)=13562132821624657600 := join cofactorSlice 4192 32 13461916975270692112 100215846353965488 p130 cofactor131
  have p132 : (∑ i∈Finset.range 4256,cofactorSlice i)=13662309919571547248 := join cofactorSlice 4224 32 13562132821624657600 100177097946889648 p131 cofactor132
  have p133 : (∑ i∈Finset.range 4288,cofactorSlice i)=13762448265517301280 := join cofactorSlice 4256 32 13662309919571547248 100138345945754032 p132 cofactor133
  have p134 : (∑ i∈Finset.range 4320,cofactorSlice i)=13862547855867859920 := join cofactorSlice 4288 32 13762448265517301280 100099590350558640 p133 cofactor134
  have p135 : (∑ i∈Finset.range 4352,cofactorSlice i)=13962608687029163392 := join cofactorSlice 4320 32 13862547855867859920 100060831161303472 p134 cofactor135
  have p136 : (∑ i∈Finset.range 4384,cofactorSlice i)=14062630755407151920 := join cofactorSlice 4352 32 13962608687029163392 100022068377988528 p135 cofactor136
  have p137 : (∑ i∈Finset.range 4416,cofactorSlice i)=14162614057407765728 := join cofactorSlice 4384 32 14062630755407151920 99983302000613808 p136 cofactor137
  have p138 : (∑ i∈Finset.range 4448,cofactorSlice i)=14262558589436945040 := join cofactorSlice 4416 32 14162614057407765728 99944532029179312 p137 cofactor138
  have p139 : (∑ i∈Finset.range 4480,cofactorSlice i)=14362464347900630080 := join cofactorSlice 4448 32 14262558589436945040 99905758463685040 p138 cofactor139
  have p140 : (∑ i∈Finset.range 4512,cofactorSlice i)=14462331329204761072 := join cofactorSlice 4480 32 14362464347900630080 99866981304130992 p139 cofactor140
  have p141 : (∑ i∈Finset.range 4544,cofactorSlice i)=14562159529755278240 := join cofactorSlice 4512 32 14462331329204761072 99828200550517168 p140 cofactor141
  have p142 : (∑ i∈Finset.range 4576,cofactorSlice i)=14661948945958121808 := join cofactorSlice 4544 32 14562159529755278240 99789416202843568 p141 cofactor142
  have p143 : (∑ i∈Finset.range 4608,cofactorSlice i)=14761699574219232000 := join cofactorSlice 4576 32 14661948945958121808 99750628261110192 p142 cofactor143
  have p144 : (∑ i∈Finset.range 4640,cofactorSlice i)=14861411410944549040 := join cofactorSlice 4608 32 14761699574219232000 99711836725317040 p143 cofactor144
  have p145 : (∑ i∈Finset.range 4672,cofactorSlice i)=14961084452540013152 := join cofactorSlice 4640 32 14861411410944549040 99673041595464112 p144 cofactor145
  have p146 : (∑ i∈Finset.range 4704,cofactorSlice i)=15060718695411564560 := join cofactorSlice 4672 32 14961084452540013152 99634242871551408 p145 cofactor146
  have p147 : (∑ i∈Finset.range 4736,cofactorSlice i)=15160314135965143488 := join cofactorSlice 4704 32 15060718695411564560 99595440553578928 p146 cofactor147
  have p148 : (∑ i∈Finset.range 4768,cofactorSlice i)=15259870770606690160 := join cofactorSlice 4736 32 15160314135965143488 99556634641546672 p147 cofactor148
  have p149 : (∑ i∈Finset.range 4800,cofactorSlice i)=15359388595742144800 := join cofactorSlice 4768 32 15259870770606690160 99517825135454640 p148 cofactor149
  have p150 : (∑ i∈Finset.range 4832,cofactorSlice i)=15458867607777447632 := join cofactorSlice 4800 32 15359388595742144800 99479012035302832 p149 cofactor150
  have p151 : (∑ i∈Finset.range 4864,cofactorSlice i)=15558307803118538880 := join cofactorSlice 4832 32 15458867607777447632 99440195341091248 p150 cofactor151
  have p152 : (∑ i∈Finset.range 4896,cofactorSlice i)=15657709178171358768 := join cofactorSlice 4864 32 15558307803118538880 99401375052819888 p151 cofactor152
  have p153 : (∑ i∈Finset.range 4928,cofactorSlice i)=15757071729341847520 := join cofactorSlice 4896 32 15657709178171358768 99362551170488752 p152 cofactor153
  have p154 : (∑ i∈Finset.range 4960,cofactorSlice i)=15856395453035945360 := join cofactorSlice 4928 32 15757071729341847520 99323723694097840 p153 cofactor154
  have p155 : (∑ i∈Finset.range 4992,cofactorSlice i)=15955680345659592512 := join cofactorSlice 4960 32 15856395453035945360 99284892623647152 p154 cofactor155
  have p156 : (∑ i∈Finset.range 5024,cofactorSlice i)=16054926403618729200 := join cofactorSlice 4992 32 15955680345659592512 99246057959136688 p155 cofactor156
  have p157 : (∑ i∈Finset.range 5056,cofactorSlice i)=16154133623319295648 := join cofactorSlice 5024 32 16054926403618729200 99207219700566448 p156 cofactor157
  have p158 : (∑ i∈Finset.range 5084,cofactorSlice i)=16239358812038920574 := join cofactorSlice 5056 28 16154133623319295648 85225188719624926 p157 cofactor158
  exact p158


attribute [local irreducible] shearCount rankKerD

theorem wide_endpoint : WideTicket 219364 := by
  unfold WideTicket NumericTicket
  rw [show 129679164155-5510000=129673654155 by decide,
    show 5084-1=5083 by decide,show 71294-4=71290 by decide,show 38176-2=38174 by decide]
  rw [fastShearCount_eq _ _ _ _ _ (by decide),fastShearCount_eq _ _ _ _ _ (by decide),
    source_count,cofactor_count,←B6401IntSmallCerts.rankKerDFast_eq,←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

theorem wide_budget (t : ℕ) (ht : t≤219364) : WideTicket t := by
  have step := shearCount_pair_anti 1048575 129679164155 5510000 5084 71294 t 219364 ht
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h := wide_endpoint
  unfold WideTicket NumericTicket at h ⊢
  omega

end ProximityPrize.SubmissionBinaryLower.B6407HomogeneousScalar
