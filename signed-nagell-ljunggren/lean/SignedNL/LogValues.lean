import SignedNL.LogCertificate

/-! Rational enclosures for all arguments used by the two profiles.
The literals in the certificates are checked by kernel reduction and
the inequalities are consequences of the logarithmic series. -/
namespace SignedNL.LogCertificate
open Real
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

private theorem log2scaled :
    (2:ℝ)*34657359027990 ≤ 100000000000000*log 2 ∧
    100000000000000*log 2 ≤ 2*(34657359027990+17) := by
  have T := interval (p:=1) (q:=3) (b:=34657359027990) (by decide) (by decide)
    (by decide +kernel)
  norm_num at T ⊢
  exact T

theorem log_2 : 69314718054/100000000000 ≤ log (2) ∧ log (2) ≤ 69314718057/100000000000 := by
  have T := scaled (p:=1) (q:=3) (b:=34657359027990) (0) (2) (by norm_num)
    (by decide) (by decide) (by decide +kernel) (by norm_num)
  norm_num at T ⊢
  constructor <;> linarith only [T.1,T.2,log2scaled.1,log2scaled.2]

theorem log_3 : 109861228865/100000000000 ≤ log (3) ∧ log (3) ≤ 109861228868/100000000000 := by
  have T := scaled (p:=1) (q:=5) (b:=20273255405403) (1) (3) (by norm_num)
    (by decide) (by decide) (by decide +kernel) (by norm_num)
  norm_num at T ⊢
  constructor <;> linarith only [T.1,T.2,log2scaled.1,log2scaled.2]

theorem log_5_462 : -452612697866/100000000000 ≤ log (5/462) ∧ log (5/462) ≤ -452612697863/100000000000 := by
  have T := scaled (p:=89) (q:=551) (b:=16295164263594) (-7) (5/462) (by norm_num)
    (by decide) (by decide) (by decide +kernel) (by norm_num)
  norm_num at T ⊢
  constructor <;> linarith only [T.1,T.2,log2scaled.1,log2scaled.2]

theorem log_5_22 : -148160454094/100000000000 ≤ log (5/22) ∧ log (5/22) ≤ -148160454091/100000000000 := by
  have T := scaled (p:=9) (q:=31) (b:=29891850037775) (-3) (5/22) (by norm_num)
    (by decide) (by decide) (by decide +kernel) (by norm_num)
  norm_num at T ⊢
  constructor <;> linarith only [T.1,T.2,log2scaled.1,log2scaled.2]

theorem log_5_21 : -143508452530/100000000000 ≤ log (5/21) ∧ log (5/21) ≤ -143508452527/100000000000 := by
  have T := scaled (p:=19) (q:=61) (b:=32217850819518) (-3) (5/21) (by norm_num)
    (by decide) (by decide) (by decide +kernel) (by norm_num)
  norm_num at T ⊢
  constructor <;> linarith only [T.1,T.2,log2scaled.1,log2scaled.2]

theorem log_1_4 : -138629436113/100000000000 ≤ log (1/4) ∧ log (1/4) ≤ -138629436110/100000000000 := by
  have T := scaled (p:=0) (q:=1) (b:=0) (-2) (1/4) (by norm_num)
    (by decide) (by decide) (by decide +kernel) (by norm_num)
  norm_num at T ⊢
  constructor <;> linarith only [T.1,T.2,log2scaled.1,log2scaled.2]

theorem log_20_63 : -114740245285/100000000000 ≤ log (20/63) ∧ log (20/63) ≤ -114740245282/100000000000 := by
  have T := scaled (p:=17) (q:=143) (b:=11944595414114) (-2) (20/63) (by norm_num)
    (by decide) (by decide) (by decide +kernel) (by norm_num)
  norm_num at T ⊢
  constructor <;> linarith only [T.1,T.2,log2scaled.1,log2scaled.2]

theorem log_65_198 : -111387976081/100000000000 ≤ log (65/198) ∧ log (65/198) ≤ -111387976078/100000000000 := by
  have T := scaled (p:=31) (q:=229) (b:=13620730016047) (-2) (65/198) (by norm_num)
    (by decide) (by decide) (by decide +kernel) (by norm_num)
  norm_num at T ⊢
  constructor <;> linarith only [T.1,T.2,log2scaled.1,log2scaled.2]

theorem log_4_9 : -81093021623/100000000000 ≤ log (4/9) ∧ log (4/9) ≤ -81093021620/100000000000 := by
  have T := scaled (p:=7) (q:=25) (b:=28768207245173) (-2) (4/9) (by norm_num)
    (by decide) (by decide) (by decide +kernel) (by norm_num)
  norm_num at T ⊢
  constructor <;> linarith only [T.1,T.2,log2scaled.1,log2scaled.2]

theorem log_5_11 : -78845736038/100000000000 ≤ log (5/11) ∧ log (5/11) ≤ -78845736035/100000000000 := by
  have T := scaled (p:=9) (q:=31) (b:=29891850037775) (-2) (5/11) (by norm_num)
    (by decide) (by decide) (by decide +kernel) (by norm_num)
  norm_num at T ⊢
  constructor <;> linarith only [T.1,T.2,log2scaled.1,log2scaled.2]

theorem log_215_462 : -76492686297/100000000000 ≤ log (215/462) ∧ log (215/462) ≤ -76492686294/100000000000 := by
  have T := scaled (p:=199) (q:=661) (b:=31068374908284) (-2) (215/462) (by norm_num)
    (by decide) (by decide) (by decide +kernel) (by norm_num)
  norm_num at T ⊢
  constructor <;> linarith only [T.1,T.2,log2scaled.1,log2scaled.2]

theorem log_10_21 : -74193734474/100000000000 ≤ log (10/21) ∧ log (10/21) ≤ -74193734471/100000000000 := by
  have T := scaled (p:=19) (q:=61) (b:=32217850819518) (-2) (10/21) (by norm_num)
    (by decide) (by decide) (by decide +kernel) (by norm_num)
  norm_num at T ⊢
  constructor <;> linarith only [T.1,T.2,log2scaled.1,log2scaled.2]

theorem log_1_2 : -69314718057/100000000000 ≤ log (1/2) ∧ log (1/2) ≤ -69314718054/100000000000 := by
  have T := scaled (p:=0) (q:=1) (b:=0) (-1) (1/2) (by norm_num)
    (by decide) (by decide) (by decide +kernel) (by norm_num)
  norm_num at T ⊢
  constructor <;> linarith only [T.1,T.2,log2scaled.1,log2scaled.2]

theorem log_5_9 : -58778666492/100000000000 ≤ log (5/9) ∧ log (5/9) ≤ -58778666489/100000000000 := by
  have T := scaled (p:=1) (q:=19) (b:=5268025782888) (-1) (5/9) (by norm_num)
    (by decide) (by decide) (by decide +kernel) (by norm_num)
  norm_num at T ⊢
  constructor <;> linarith only [T.1,T.2,log2scaled.1,log2scaled.2]

theorem log_3_4 : -28768207247/100000000000 ≤ log (3/4) ∧ log (3/4) ≤ -28768207244/100000000000 := by
  have T := scaled (p:=1) (q:=5) (b:=20273255405403) (-1) (3/4) (by norm_num)
    (by decide) (by decide) (by decide +kernel) (by norm_num)
  norm_num at T ⊢
  constructor <;> linarith only [T.1,T.2,log2scaled.1,log2scaled.2]

theorem log_16_21 : -27193371550/100000000000 ≤ log (16/21) ∧ log (16/21) ≤ -27193371547/100000000000 := by
  have T := scaled (p:=11) (q:=53) (b:=21060673253810) (-1) (16/21) (by norm_num)
    (by decide) (by decide) (by decide +kernel) (by norm_num)
  norm_num at T ⊢
  constructor <;> linarith only [T.1,T.2,log2scaled.1,log2scaled.2]

theorem log_17_22 : -25782910932/100000000000 ≤ log (17/22) ∧ log (17/22) ≤ -25782910929/100000000000 := by
  have T := scaled (p:=3) (q:=14) (b:=21765903562888) (-1) (17/22) (by norm_num)
    (by decide) (by decide) (by decide +kernel) (by norm_num)
  norm_num at T ⊢
  constructor <;> linarith only [T.1,T.2,log2scaled.1,log2scaled.2]

theorem log_155_198 : -24484191379/100000000000 ≤ log (155/198) ∧ log (155/198) ≤ -24484191376/100000000000 := by
  have T := scaled (p:=28) (q:=127) (b:=22415263339228) (-1) (155/198) (by norm_num)
    (by decide) (by decide) (by decide +kernel) (by norm_num)
  norm_num at T ⊢
  constructor <;> linarith only [T.1,T.2,log2scaled.1,log2scaled.2]

theorem log_50_63 : -23111172098/100000000000 ≤ log (50/63) ∧ log (50/63) ≤ -23111172095/100000000000 := by
  have T := scaled (p:=37) (q:=163) (b:=23101772979823) (-1) (50/63) (by norm_num)
    (by decide) (by decide) (by decide +kernel) (by norm_num)
  norm_num at T ⊢
  constructor <;> linarith only [T.1,T.2,log2scaled.1,log2scaled.2]

theorem log_513_500 : 2566774673/100000000000 ≤ log (513/500) ∧ log (513/500) ≤ 2566774676/100000000000 := by
  have T := scaled (p:=13) (q:=1013) (b:=1283387337426) (0) (513/500) (by norm_num)
    (by decide) (by decide) (by decide +kernel) (by norm_num)
  norm_num at T ⊢
  constructor <;> linarith only [T.1,T.2,log2scaled.1,log2scaled.2]

theorem log_26_25 : 3922071314/100000000000 ≤ log (26/25) ∧ log (26/25) ≤ 3922071317/100000000000 := by
  have T := scaled (p:=1) (q:=51) (b:=1961035657661) (0) (26/25) (by norm_num)
    (by decide) (by decide) (by decide +kernel) (by norm_num)
  norm_num at T ⊢
  constructor <;> linarith only [T.1,T.2,log2scaled.1,log2scaled.2]

theorem log_22_21 : 4652001562/100000000000 ≤ log (22/21) ∧ log (22/21) ≤ 4652001565/100000000000 := by
  have T := scaled (p:=1) (q:=43) (b:=2326000781742) (0) (22/21) (by norm_num)
    (by decide) (by decide) (by decide +kernel) (by norm_num)
  norm_num at T ⊢
  constructor <;> linarith only [T.1,T.2,log2scaled.1,log2scaled.2]

theorem log_21_20 : 4879016415/100000000000 ≤ log (21/20) ∧ log (21/20) ≤ 4879016418/100000000000 := by
  have T := scaled (p:=1) (q:=41) (b:=2439508208469) (0) (21/20) (by norm_num)
    (by decide) (by decide) (by decide +kernel) (by norm_num)
  norm_num at T ⊢
  constructor <;> linarith only [T.1,T.2,log2scaled.1,log2scaled.2]

theorem log_441_400 : 9758032832/100000000000 ≤ log (441/400) ∧ log (441/400) ≤ 9758032835/100000000000 := by
  have T := scaled (p:=41) (q:=841) (b:=4879016416941) (0) (441/400) (by norm_num)
    (by decide) (by decide) (by decide +kernel) (by norm_num)
  norm_num at T ⊢
  constructor <;> linarith only [T.1,T.2,log2scaled.1,log2scaled.2]

theorem log_553_500 : 10074990309/100000000000 ≤ log (553/500) ∧ log (553/500) ≤ 10074990312/100000000000 := by
  have T := scaled (p:=53) (q:=1053) (b:=5037495155005) (0) (553/500) (by norm_num)
    (by decide) (by decide) (by decide +kernel) (by norm_num)
  norm_num at T ⊢
  constructor <;> linarith only [T.1,T.2,log2scaled.1,log2scaled.2]

theorem log_10_9 : 10536051564/100000000000 ≤ log (10/9) ∧ log (10/9) ≤ 10536051567/100000000000 := by
  have T := scaled (p:=1) (q:=19) (b:=5268025782888) (0) (10/9) (by norm_num)
    (by decide) (by decide) (by decide +kernel) (by norm_num)
  norm_num at T ⊢
  constructor <;> linarith only [T.1,T.2,log2scaled.1,log2scaled.2]

theorem log_800_711 : 11793929785/100000000000 ≤ log (800/711) ∧ log (800/711) ≤ 11793929788/100000000000 := by
  have T := scaled (p:=89) (q:=1511) (b:=5896964893232) (0) (800/711) (by norm_num)
    (by decide) (by decide) (by decide +kernel) (by norm_num)
  norm_num at T ⊢
  constructor <;> linarith only [T.1,T.2,log2scaled.1,log2scaled.2]

theorem log_1197_1000 : 17981842656/100000000000 ≤ log (1197/1000) ∧ log (1197/1000) ≤ 17981842659/100000000000 := by
  have T := scaled (p:=197) (q:=2197) (b:=8990921328789) (0) (1197/1000) (by norm_num)
    (by decide) (by decide) (by decide +kernel) (by norm_num)
  norm_num at T ⊢
  constructor <;> linarith only [T.1,T.2,log2scaled.1,log2scaled.2]

theorem log_2000_1659 : 18693216934/100000000000 ≤ log (2000/1659) ∧ log (2000/1659) ≤ 18693216937/100000000000 := by
  have T := scaled (p:=341) (q:=3659) (b:=9346608467578) (0) (2000/1659) (by norm_num)
    (by decide) (by decide) (by decide +kernel) (by norm_num)
  norm_num at T ⊢
  constructor <;> linarith only [T.1,T.2,log2scaled.1,log2scaled.2]

theorem log_27_22 : 20479441263/100000000000 ≤ log (27/22) ∧ log (27/22) ≤ 20479441266/100000000000 := by
  have T := scaled (p:=5) (q:=49) (b:=10239720632298) (0) (27/22) (by norm_num)
    (by decide) (by decide) (by decide +kernel) (by norm_num)
  norm_num at T ⊢
  constructor <;> linarith only [T.1,T.2,log2scaled.1,log2scaled.2]

theorem log_26_21 : 21357410028/100000000000 ≤ log (26/21) ∧ log (26/21) ≤ 21357410031/100000000000 := by
  have T := scaled (p:=5) (q:=47) (b:=10678705014900) (0) (26/21) (by norm_num)
    (by decide) (by decide) (by decide +kernel) (by norm_num)
  norm_num at T ⊢
  constructor <;> linarith only [T.1,T.2,log2scaled.1,log2scaled.2]

theorem log_5_4 : 22314355130/100000000000 ≤ log (5/4) ∧ log (5/4) ≤ 22314355133/100000000000 := by
  have T := scaled (p:=1) (q:=9) (b:=11157177565707) (0) (5/4) (by norm_num)
    (by decide) (by decide) (by decide +kernel) (by norm_num)
  norm_num at T ⊢
  constructor <;> linarith only [T.1,T.2,log2scaled.1,log2scaled.2]

theorem log_34_25 : 30748469973/100000000000 ≤ log (34/25) ∧ log (34/25) ≤ 30748469976/100000000000 := by
  have T := scaled (p:=9) (q:=59) (b:=15374234987393) (0) (34/25) (by norm_num)
    (by decide) (by decide) (by decide +kernel) (by norm_num)
  norm_num at T ⊢
  constructor <;> linarith only [T.1,T.2,log2scaled.1,log2scaled.2]

theorem log_553_400 : 32389345440/100000000000 ≤ log (553/400) ∧ log (553/400) ≤ 32389345443/100000000000 := by
  have T := scaled (p:=153) (q:=953) (b:=16194672720715) (0) (553/400) (by norm_num)
    (by decide) (by decide) (by decide +kernel) (by norm_num)
  norm_num at T ⊢
  constructor <;> linarith only [T.1,T.2,log2scaled.1,log2scaled.2]

theorem log_11613_8000 : 37268361857/100000000000 ≤ log (11613/8000) ∧ log (11613/8000) ≤ 37268361860/100000000000 := by
  have T := scaled (p:=3613) (q:=19613) (b:=18634180929185) (0) (11613/8000) (by norm_num)
    (by decide) (by decide) (by decide +kernel) (by norm_num)
  norm_num at T ⊢
  constructor <;> linarith only [T.1,T.2,log2scaled.1,log2scaled.2]

theorem log_25_17 : 38566248080/100000000000 ≤ log (25/17) ∧ log (25/17) ≤ 38566248083/100000000000 := by
  have T := scaled (p:=4) (q:=21) (b:=19283124040595) (0) (25/17) (by norm_num)
    (by decide) (by decide) (by decide +kernel) (by norm_num)
  norm_num at T ⊢
  constructor <;> linarith only [T.1,T.2,log2scaled.1,log2scaled.2]

theorem log_40_27 : 39304258809/100000000000 ≤ log (40/27) ∧ log (40/27) ≤ 39304258812/100000000000 := by
  have T := scaled (p:=13) (q:=67) (b:=19652129405474) (0) (40/27) (by norm_num)
    (by decide) (by decide) (by decide +kernel) (by norm_num)
  norm_num at T ⊢
  constructor <;> linarith only [T.1,T.2,log2scaled.1,log2scaled.2]

theorem log_14_9 : 44183275226/100000000000 ≤ log (14/9) ∧ log (14/9) ≤ 44183275229/100000000000 := by
  have T := scaled (p:=5) (q:=23) (b:=22091637613947) (0) (14/9) (by norm_num)
    (by decide) (by decide) (by decide +kernel) (by norm_num)
  norm_num at T ⊢
  constructor <;> linarith only [T.1,T.2,log2scaled.1,log2scaled.2]

theorem log_100_63 : 46203545958/100000000000 ≤ log (100/63) ∧ log (100/63) ≤ 46203545961/100000000000 := by
  have T := scaled (p:=37) (q:=163) (b:=23101772979823) (0) (100/63) (by norm_num)
    (by decide) (by decide) (by decide +kernel) (by norm_num)
  norm_num at T ⊢
  constructor <;> linarith only [T.1,T.2,log2scaled.1,log2scaled.2]

theorem log_100_57 : 56211891814/100000000000 ≤ log (100/57) ∧ log (100/57) ≤ 56211891817/100000000000 := by
  have T := scaled (p:=43) (q:=157) (b:=28105945907671) (0) (100/57) (by norm_num)
    (by decide) (by decide) (by decide +kernel) (by norm_num)
  norm_num at T ⊢
  constructor <;> linarith only [T.1,T.2,log2scaled.1,log2scaled.2]

theorem log_9_5 : 58778666489/100000000000 ≤ log (9/5) ∧ log (9/5) ≤ 58778666492/100000000000 := by
  have T := scaled (p:=2) (q:=7) (b:=29389333245100) (0) (9/5) (by norm_num)
    (by decide) (by decide) (by decide +kernel) (by norm_num)
  norm_num at T ⊢
  constructor <;> linarith only [T.1,T.2,log2scaled.1,log2scaled.2]

theorem log_25_13 : 65392646739/100000000000 ≤ log (25/13) ∧ log (25/13) ≤ 65392646742/100000000000 := by
  have T := scaled (p:=6) (q:=19) (b:=32696323370329) (0) (25/13) (by norm_num)
    (by decide) (by decide) (by decide +kernel) (by norm_num)
  norm_num at T ⊢
  constructor <;> linarith only [T.1,T.2,log2scaled.1,log2scaled.2]

end SignedNL.LogCertificate
