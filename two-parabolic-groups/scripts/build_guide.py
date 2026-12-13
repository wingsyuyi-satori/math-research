"""Build the Chinese reading guide with ReportLab and local Windows fonts.

Run scripts/build_paper.py first. LU_FONT_DIR may point to an equivalent
local folder containing the listed fonts. The fonts are never downloaded.
"""

from functools import lru_cache
import os
from pathlib import Path
import re

from reportlab.lib.colors import HexColor
from reportlab.lib.pagesizes import A4
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen import canvas


ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "output" / "pdf" / "lu-extensions-zh.pdf"
OUT.parent.mkdir(parents=True, exist_ok=True)
FONT = Path(os.getenv("LU_FONT_DIR", "C:/Windows/Fonts"))
for key, path in {
    "CN": "Deng.ttf", "CNB": "Dengb.ttf", "Roman": "times.ttf",
    "It": "timesi.ttf", "Sans": "arial.ttf", "Heavy": "arialbd.ttf",
    "Mono": "consola.ttf", "Symbolic": "seguisym.ttf",
}.items():
    pdfmetrics.registerFont(TTFont("Lu"+key, str(FONT / path)))

aux = (ROOT / "tmp/pdfs/main.aux").read_text(encoding="utf-8")
labels = {key: (n, page) for key, n, page in
          re.findall(r"\\newlabel\{([^}]+)\}\{\{([^}]+)\}\{(\d+)\}", aux)}


def loc(key):
    n, p = labels[key]
    return f"{n}  /  第 {p} 页"


W, H = A4
L, R = 48, W-48
CW = R-L
INK, TEXT, SLATE = "#102F45", "#173346", "#476378"
JADE, SOFT, LINE = "#006B65", "#EDF6F4", "#BFD4D6"
WARM, TAN = "#91411E", "#FBF1E6"
C = canvas.Canvas(str(OUT), pagesize=A4, invariant=1, pageCompression=1)
C.setTitle("双抛物生成群的关系与算术性 | 中文导读")
C.setSubject("Lyndon–Ullman 定理、矩阵成员资格与 Lean 复核")
C.setAuthor("wingsyuyi-satori")
C.setCreator("ReportLab · wingsyuyi-satori · OpenAI Codex assisted")
C.setKeywords("Lyndon-Ullman, two-parabolic groups, arithmeticity, Lean 4")


@lru_cache(maxsize=None)
def face(char, preferred):
    for key in (preferred, "Symbolic", "Roman", "CN"):
        name = "Lu"+key
        if pdfmetrics.getFont(name).face.charToGlyph.get(ord(char), 0):
            return name
    raise ValueError("Missing glyph " + repr(char))


def segments(s, f):
    font = None
    start = 0
    for at, ch in enumerate(s):
        nxt = face(ch, f)
        if nxt != font:
            if font is not None:
                yield font, s[start:at]
            font, start = nxt, at
    if s:
        yield font, s[start:]


def width(s, f, size):
    return sum(pdfmetrics.stringWidth(part, name, size) for name, part in segments(s, f))


def put(x, y, s, f="CN", size=12, color=TEXT, align="left", limit=None):
    length = width(s, f, size)
    if limit and length > limit+.1:
        raise ValueError((s, round(length, 1), round(limit, 1)))
    if align == "right":
        x -= length
    elif align == "center":
        x -= length/2
    if x < L-.1 or x+length > R+.1 or y > H-17:
        raise ValueError(("Outside page", s, x, length, y))
    C.setFillColor(HexColor(color))
    for name, part in segments(s, f):
        C.setFont(name, size)
        C.drawString(x, H-y, part)
        x += pdfmetrics.stringWidth(part, name, size)


def line(y, x=L, end=R, color=LINE, weight=.75):
    C.setStrokeColor(HexColor(color))
    C.setLineWidth(weight)
    C.line(x, H-y, end, H-y)


def box(x, y, w, h, color):
    C.setFillColor(HexColor(color))
    C.rect(x, H-y-h, w, h, fill=1, stroke=0)


def para(y, s, x=L, w=CW, size=12.2, color=TEXT, leading=21, maxlines=3):
    tokens = re.findall(r"[A-Za-z0-9_./'=-]+|.", s)
    rows, current = [], ""
    for token in tokens:
        if current and width(current+token, "CN", size) > w:
            if token in "，、。？！；）》”】,.)" or current[-1] in "（《“【":
                rows.append(current[:-1].rstrip())
                current = current[-1]+token
            else:
                rows.append(current.rstrip())
                current = token.lstrip()
        else:
            current += token
    if current:
        rows.append(current)
    if len(rows) > maxlines:
        raise ValueError(("Too many lines", rows))
    for n, row in enumerate(rows):
        put(x, y+leading*n, row, "CN", size, color, limit=w)
    return y+len(rows)*leading


def formula(y, s, size=18.5, color=INK):
    put(W/2, y, s, "Roman", size, color, "center", CW-16)


def title(y, s, ref=None):
    put(L, y, s, "CNB", 16.5, INK)
    if ref:
        put(R, y, loc(ref), "CN", 10.6, JADE, "right")


def page(n, heading, topic):
    C.bookmarkPage(f"p{n}")
    C.addOutlineEntry(heading, f"p{n}", 0, False)
    put(L, 39, "TWO-PARABOLIC GROUPS", "Heavy", 9.4, JADE)
    put(R, 39, f"研究导读    /    {topic}", "CNB", 10.3, SLATE, "right")
    line(52, weight=1.1, color=JADE)
    put(L, 99, heading, "CNB", 26.3 if n > 1 else 29.5, INK)
    line(788)
    put(L, 808, "wingsyuyi-satori", "Heavy", 9.6, SLATE)
    put(L+92, 808, "预印本 1.0.0    /    2026 年 12 月 13 日", "CN", 9.6, SLATE)
    put(R, 808, f"{n:02d}   /   08", "Heavy", 10.5, JADE, "right")


def link(x, y, s, url, f="CNB", size=11.5):
    put(x, y, s, f, size, JADE)
    C.linkURL(url, (x, H-y-3, x+width(s, f, size), H-y+size), relative=0, thickness=0)


def matrix(cx, cy, values, dx=18, size=17):
    C.setStrokeColor(HexColor(INK))
    C.setLineWidth(1)
    for side in (-1, 1):
        xx = cx + side * (dx*2+2)
        C.line(xx, H-cy-23, xx, H-cy+23)
        for yy in (H-cy-23, H-cy+23):
            C.line(xx, yy, xx-side*5, yy)
    for i, v in enumerate(values):
        put(cx+(-dx if i % 2 == 0 else dx), cy+(-6 if i < 2 else 17),
            v, "Roman", size, INK, "center", dx*2-2)


def note(y, heading, s, h=86, warm=False):
    fg, bg = (WARM, TAN) if warm else (JADE, SOFT)
    box(L, y, CW, h, bg)
    box(L, y, 3.5, h, fg)
    put(L+16, y+23, heading, "CNB", 12.6, fg)
    para(y+45, s, L+16, CW-32, size=11.7, leading=18.8, maxlines=2)


page(1, "双抛物生成群的关系与算术性", "总览")
put(L, 130, "从 Lyndon–Ullman 定理到指定的分数平移", "CN", 16.1, JADE)
put(L, 160, "wingsyuyi-satori    ·    OpenAI Codex 辅助推导、形式化与复核", "CN", 11.4, SLATE)
box(L, 188, CW, 97, SOFT)
put(83, 242, "A(q)  =", "Roman", 18, INK)
matrix(177, 235, ("1", "0", "q", "1"), 16, 17)
put(244, 242, "B  =", "Roman", 18, INK)
matrix(325, 235, ("1", "1", "0", "1"), 16, 17)
put(388, 242, "Γ(q) = ⟨A(q), B⟩", "Roman", 18, INK)
put(L, 306, "记 A(x) 为 L(x)，把 B 的右上角 1 换成 x 后记为 U(x)。", "CN", 11.1, SLATE)
title(344, "这次把问题推进到了哪里")
para(372, "当 q 为有理数且 0 < |q| < 4 时，原定理保证存在非平凡关系。这里把它放进一般的矩阵判据，再问能否找到一个指定的群元素。")
para(428, "写 q = s/t 为最简分数，t > 1。只要出现一次非整数的上三角平移，就能得到 U(1/t) 和所有分母只含 t 的素因子的平移。这个提升步骤已用 Lean 验证。")
line(493)
title(527, "按问题选读")
for y, key, desc in [
    (561, "第 2 页", "从一个迹判据看原定理如何成为特例。"),
    (595, "第 3–4 页", "手算 16/25，再看连分式、分数平移与整数矩阵如何对应。"),
    (629, "第 5–6 页", "区分有限证书、最短长度和适用于无限族的论证。"),
    (663, "第 7–8 页", "看全区间归约，复核顶层陈述、公理依赖和计算记录。"),
]:
    put(L, y, key, "CNB", 11.8, JADE)
    put(L+89, y, desc, "CN", 11.8, TEXT, limit=CW-90)
note(696, "一般算术性仍待解决", "还要证明对每个 0 < |s/t| < 4 的非整数有理数，第一条非整数平移一定存在。仅知道群有关系词，尚未完成这一步。", 80, True)
C.showPage()

page(2, "一个迹判据如何包含原定理", "自由性")
title(149, "任取有理数域上的一对行列式为 1 的矩阵", "pa:trace")
para(177, "设 Y 的迹为 2。记 X 的迹为 T，令 d = tr(XY) − T。称有序对自由生成，是指两个形式生成元映到 X、Y 后，从二生成元自由群出发的同态为单射。")
box(L, 244, CW, 92, SOFT)
put(L+16, 269, "自由生成的充要条件", "CNB", 12.7, JADE)
formula(308, "d ≠ 0,            | T + n d | ≥ 2          (∀ n ∈ ℤ)", 17.5)
para(366, "当 d 非零时，只需检查 −T/d 两侧相邻的整数。其余整数都离数轴上的零点更远。边界取等号时允许自由生成。")
line(421)
title(456, "把 X 和 Y 换成前页的 A(q) 和 B")
formula(496, "T = 2,          d = q,          T + n d = 2 + n q")
para(534, "若 0 < |q| < 4，取 n = −1 或 1 便可落入 (−2, 2)。若 |q| ≥ 4，整个等差数列都避开该开区间。因此在有理参数下，自由生成恰好发生在 |q| ≥ 4。")
para(604, "在 q = 0 时，A(q) 为单位矩阵。带标记的二元组有关系，但像群是无限循环群。这解释了原猜想谈论抽象群非自由时排除零的原因。")
note(690, "Yaari 的有理参数变形", "令 X 的两行为 (1 + 2q, 2)、(q, 1)，Y 为下三角平移 L(2)。此时 T = 2 + 2q，d = 4。上述判据给出自由生成恰好等价于 q 是偶整数。", 86)
C.showPage()

page(3, "手算一个精确的平移证书", "示例")
title(146, "从五个整数出发")
para(174, "取 q = 16/25，以 A 开始，把列表 (25, −1, 2, −5, 5) 依次看成 A、B 的交替幂次。下面的递推只用有理数。")
formula(237, "D(−1) = 0,      D(0) = 1,      D(j) = c(j) D(j−1) + D(j−2)", 17.1)
para(270, "第 j 项的系数在 j 为奇数时等于第 j 个数字，在 j 为偶数时再乘以 q。", maxlines=1)
box(L, 295, CW, 95, SOFT)
for j, items in enumerate([["位置 j", "0", "1", "2", "3", "4", "5"],
                           ["列表", "—", "25", "−1", "2", "−5", "5"],
                           ["D(j)", "1", "25", "−15", "−5", "1", "0"]]):
    for i, item in enumerate(items):
        put(L+41+i*69, 318+j*28.5, item, "CNB" if i == 0 else "Roman",
            11.8 if i == 0 else 14, JADE if i == 0 else INK, "center")
title(433, "删去首尾后，保留精确的平移量", "ar:inner")
para(464, "最后两项依次是 1 和 0。矩阵的第二行为 (0, 1)，由行列式可知左上角也是 1。重新计算内部列表 (−1, 2, −5)，三项为 −1、−7/25、2/5。")
put(110, 555, "A²⁵ B⁻¹ A² B⁻⁵ A⁵   =", "Roman", 20, INK)
matrix(344, 547, ("1", "2/5", "0", "1"), 22, 17)
put(404, 555, "=   U(2/5)", "Roman", 18, INK)
para(609, "由于 3 × (2/5) − 1 = 1/5，取三次幂再乘 B 的逆就得到 U(1/5)。把可用的平移量再除以 5，便得到目标 U(1/25)。")
note(687, "五个音节如何计数", "同一生成元的一段非零整数幂称作一个音节。这里有五个音节，展开成带正负号的单个字母则有 38 个。两种长度不能混用。", 89)
C.showPage()

page(4, "把分数平移化为一个整数矩阵", "成员资格")
title(145, "先分清四个等价命题", "ar:lift")
para(173, "设 s 与 t 互素，s 非零，t > 1，q = s/t。记 R 为所有能写成 a/tᵏ 的有理数，其中 a 为整数，k 为非负整数。")
for i, item in enumerate([
        "存在非整数 x，使 U(x) 属于 Γ(q)。",
        "指定的 U(1/t) 属于 Γ(q)，而且每个 x ∈ R 都给出 U(x) 和 L(sx)。",
        "下面由 s、t 算出的整数矩阵 C 属于 Γ(q)。",
        "Γ(q) 恰好等于 SL₂(R) 中第一列模 sR 同余于 (1, 0) 的矩阵全体。",
]):
    y = 231+i*29
    put(L, y, str(i+1).zfill(2), "Heavy", 11, JADE)
    put(L+31, y, item, "CN", 12, TEXT, limit=CW-31)
line(345)
title(379, "目标矩阵可以直接算出", "ar:integraltarget")
para(406, "解同余式 (t − s)c ≡ t + 1 (mod t²)。因 t − s 与 t 互素，解一定存在。再置 d = (1 + sc)/t，a = (c − 1 − d)/t，二者都是整数。")
put(65, 505, "C  =", "Roman", 19, INK)
matrix(187, 498, ("1 + sa", "1 + d", "s(c − d)", "1 + sc"), 33, 16)
put(270, 505, "=  U(1/t) L(sc) U(1) L(−q)", "Roman", 17, INK)
para(562, "右边后三项总在原群内。取上页的 s = 16，t = 25，可选 c = −136，得到 d = −87，a = −2。此时 C 的两行为 (−31, −86)、(−784, −2175)，行列式为 1。")
note(645, "证明的分界", "前三项已用 Lean 证明等价。从第一项推出第四项用了 Vaserstein 与 Liehl 的结果，也可直接调用 Hao 的定理 D。", 83)
link(L, 759, "Hao，定理 D（第 5 页）", "https://arxiv.org/pdf/2607.04580v2#page=5")
put(R, 759, "Lean   /   Statement.lean   173–196", "Mono", 10.6, SLATE, "right")
C.showPage()

page(5, "六个具体参数，三种证据", "有限计算")
title(144, "目前得到的长度区间", "ru:sixbounds")
para(171, "m 是使广义切比雪夫多项式为零的最短指数列表长度，r 是取值为单位矩阵的非平凡约化词的最少音节数。下表给出上下界，区间内的精确最小值仍有待确定。")
table = [
    ("q", "m 的区间", "r 的区间"),
    ("51/13", "[31, 39]", "[52, 76]"),
    ("67/17", "[33, 47]", "[56, 92]"),
    ("74/19", "[27, 37]", "[44, 68]"),
    ("75/19", "[35, 51]", "[58, 96]"),
    ("83/21", "[37, 49]", "[62, 100]"),
    ("87/22", "[37, 49]", "[62, 100]"),
]
for i, row in enumerate(table):
    y = 234+30*i
    if i == 0 or i % 2 == 0:
        box(L, y, CW, 30, INK if not i else SOFT)
    for j, field in enumerate(row):
        put(L+CW*(j+.5)/3, y+20, field, "CNB" if not i else "Sans",
            12, "#FFFFFF" if not i else TEXT, "center")
line(444)
title(481, "分母上界决定了核查范围", "ru:finite")
para(510, "取 0 < s < 4t，且 s 与 t 互素。分母不超过 22 时共有 599 个正参数。Lean 检查了每行的零点与关系词，长度上界分别为 51 和 100。除去 1、2、3 后，其余 596 行还得到指定的 U(1/t)。")
para(594, "分母从 2 到 100 时共有 12,172 行。独立的 Python 程序逐行以整数递推验证三角矩阵证书，最长列表有 555 项。这张大表的完整性由脚本检查，算术性结论还使用主稿中的书面证明。")
note(678, "分母 13 的单独核查", "正分子不超过 49 的 46 个既约参数另有最短列表表格。Lean 核实上界，最短性还用到了有限排除算法及其完备性证明。与原表的比较限于 arXiv 第一版。", 94)
C.showPage()

page(6, "哪些结论超出了有限样本", "统一结果")
title(144, "一个完整的平方族", "ar:smilga-families")
formula(187, "q = ±(n − 1)² / n²,          |n| > 1,          U(1/n) ∈ Γ(q)", 19)
para(224, "偶数 n 先给出五音节词 U(1/(2n))，再平方即可。奇数 n 有直接的七音节词。短稿还处理了 Smilga 的其他参数族、广义 Pell 型构造和一阶关系数附近的算术参数。")
title(308, "平方族的最短长度", "ar:seven")
para(339, "最短非整数上平移在 n 为偶数或 n = 3、5 时用 5 个音节，其余一律为 7。Lean 已核查这一分类及下面的最小次数，指数大小不限。", size=11.9)
para(400, "多项式的最小次数在 n = 2 时为 2，在 n = 3、4 时为 3。剩下的偶数与 n = −3、5 取 5，其他奇数取 7。例如 n = −3 时，两种最小值分别为 7 和 5。", size=11.9)
line(463)
title(502, "任意结合含幺环上的统一关系词", "un:growth")
para(532, "令 x² = y² = 0，Z = xy + yx。对非零整系数多项式 P，所有满足 P(Z) = 0 的这类元素对共用一个非空约化关系词，当且仅当 P 的每个复根都给出有关系的二抛物矩阵对。")
para(613, "在上述条件成立且 P 不等于 ±1 时，把约束改为 P(Z)ᵐ = 0，最短统一关系词的字母数随正整数 m 线性增长。该判据与长度估计均有 Lean 证明。")
note(684, "进一步阅读", "主稿第 14 节给出非零代数参数除以适当整数后生成整个特殊线性群的条件。第 15 节用同一批代数共轭点逼近多个目标。这两部分主要采用书面证明。", 91)
C.showPage()

page(7, "只在上半区间检查一种矩阵", "全局归约")
title(146, "两个全称命题等价", "ar:reduction")
para(175, "始终把 q = s/t 写成最简分数，且 t > 1。第一个命题要求每个满足 0 < |q| < 4 的 q 都有 U(1/t) 属于 Γ(q)。")
para(233, "第二个命题只考察 2 < q < 4。令 p 为分母 t 的最小素因子，要求下方矩阵属于 Γ(q)。")
box(L, 284, CW, 88, SOFT)
put(80, 335, "U(1/p) L(q) U(−1/p)   =", "Roman", 17, INK)
matrix(383, 326, ("1 + q/p", "−q/p²", "q", "1 − q/p"), 43, 16.8)
para(403, "正向推理只要把 U(1/t) 取 t/p 次幂，再共轭 L(q)。反向推理用到其他参数的证书。")
line(450)
title(486, "如何把不同参数的证书接起来")
para(516, "固定 q，考虑 q/p²、q/p⁴ 等越来越小的参数。在每层将该参数加到 q 上或从 q 中减去，总有一种选择仍在 (2, 4) 内。约分后分母的最小素因子依旧是 p。")
para(589, "把相邻点的矩阵与原来的矩阵相除，就能得到小参数的共轭元。再从末层构造一个右下角为 p 的负整数次幂的矩阵，把这个值逐层传回，最后取得 U(1/p)。")
note(659, "已证明的是等价性", "Lean 已验证完整归约。要推出一般算术性，仍需对上半区间的每个非整数有理数证明上方矩阵属于对应的群。", 84, True)
link(L, 768, "Statement.lean   252–260", "https://github.com/wingsyuyi-satori/math-research/blob/v1.0.0/two-parabolic-groups/Statement.lean#L252-L260", "Mono", 11.1)
put(R, 768, "Audit.parabolicReduction", "Mono", 11.1, SLATE, "right")
C.showPage()

page(8, "怎样独立复核", "文件索引")
title(145, "先核对陈述，再运行证明")
para(175, "Statement.lean 只导入 Mathlib，独立写出 26 条顶层命题。Audit.lean 导入四个证明模块。检查原猜想时，先读定义和量词，再比较矩阵方向与参数归一化。")
for i, (span, item) in enumerate([
        ("19–57", "两种原猜想表述、自由群核、迹判据与 Yaari 变形"),
        ("67–109", "统一关系词、长度窗口与切比雪夫零点"),
        ("112–144", "离散性、交换子迹间隙及 599 行证书"),
        ("147–196", "群的定义、平方族、分母提升与整数目标"),
        ("199–218", "独立的有理递推、内部值和偶长列表的指定值"),
        ("220–250", "平方族的最短非整数平移、零点列表和最小次数"),
        ("252–260", "全区间的分母提升与指定抛物矩阵的成员资格"),
]):
    y = 245+22*i
    put(L, y, span, "Mono", 11.8, JADE)
    put(L+88, y, item, "CN", 11.7, TEXT, limit=CW-88)
line(393)
title(427, "在 two-parabolic-groups 目录运行", "sec:verification")
para(455, "准备 Elan 和 Python 3.10 或以上版本。项目固定 Lean 4.35.0 和 Mathlib 4.35.0，首次构建需要获取依赖。")
box(L, 504, CW, 111, SOFT)
for i, cmd in enumerate(["lake exe cache get", "lake build",
                         "lake env python verify.py --kernels",
                         "lake env python scripts/check_statements.py",
                         "python scripts/check_examples.py"]):
    put(L+17, 525+19*i, cmd, "Mono", 11.95, INK)
para(646, "公理审计覆盖 220 个声明，只允许 propext、Classical.choice 和 Quot.sound。六个检查器复核导出的证明项。运行记录与版本说明见 verification/ 和 VERIFICATION.md。", size=11.9)
link(L, 725, "Choi 等，广义切比雪夫多项式", "https://arxiv.org/html/2406.11378v1")
link(L+260, 725, "Smilga，定理 3", "https://doi.org/10.5802/crmath.230")
put(L, 763, "本预印本尚未经同行评审。形式化验证的范围以顶层陈述及审计清单为准。", "CN", 10.8, WARM)
C.showPage()
C.save()
print(OUT.relative_to(ROOT).as_posix())
