# 『宗教学雑考集』からの発展研究

JRF『宗教学雑考集』などの議論に、コンピュータによるシミュレーションと、機械で確かめた証明で「基礎」を築いていく試みです。各ノート(IPYNB)は、本文の主張を一つ取り上げ、隠れた前提を書き出し、証明できることは証明し、できないことはシミュレーションで崩れ方を見ます。

> **暫定公開です。** シーズン1の途中で、著者が他のマシンから読んで確かめるためにも公開しています。未チェックの内容を含みます。ファイルの削除や名前の変更も、予告なくあります。シーズン1が終わったら、その範囲を正式版とします。

## ノート

| ノート | 主題 | 版 |
|---|---|---|
| **有神論の基本定理** | | |
| [第1冊](theism_theorem/theism_theorem_1.ipynb) [![Colab](https://colab.research.google.com/assets/colab-badge.svg)](https://colab.research.google.com/github/JRF-2018/religious_studies/blob/master/theism_theorem/theism_theorem_1.ipynb) | 隠れた前提を書き出し、証明し、崩れ方を見る。「我々」と「我」の因果応報、大集団の天井、信仰の双安定、狂信、タブー | 0.3 |
| [第2冊](theism_theorem/theism_theorem_2.ipynb) [![Colab](https://colab.research.google.com/assets/colab-badge.svg)](https://colab.research.google.com/github/JRF-2018/religious_studies/blob/master/theism_theorem/theism_theorem_2.ipynb) | 信仰の維持。占い、祈り、感謝、タブー、祭り、現実の救い | 0.2 |
| [第3冊](theism_theorem/theism_theorem_3.ipynb) [![Colab](https://colab.research.google.com/assets/colab-badge.svg)](https://colab.research.google.com/github/JRF-2018/religious_studies/blob/master/theism_theorem/theism_theorem_3.ipynb) | 誰が信じるべきか。立て直しの種火、核となる層の理解、兄弟愛、他人は善という錯覚 | 0.1 |
| [第4冊](theism_theorem/theism_theorem_4.ipynb) [![Colab](https://colab.research.google.com/assets/colab-badge.svg)](https://colab.research.google.com/github/JRF-2018/religious_studies/blob/master/theism_theorem/theism_theorem_4.ipynb) | 両立と、理由を知った人の信仰。三冊の前提の無矛盾と独立、種火と見る人と声、神の有無からの独立、「神を愛し隣人を愛する」との両立 | 0.1 |
| **神の理論** | | |
| [第1冊](god_theory/god_theory_1.ipynb) [![Colab](https://colab.research.google.com/assets/colab-badge.svg)](https://colab.research.google.com/github/JRF-2018/religious_studies/blob/master/god_theory/god_theory_1.ipynb) | 全知と全能。mext(デフォルト論理)の二つの Extension とみて、そのあいだの誘因を調べる。「くつがえす力」は善か | 0.4 |
| [第2冊](god_theory/god_theory_2.ipynb) [![Colab](https://colab.research.google.com/assets/colab-badge.svg)](https://colab.research.google.com/github/JRF-2018/religious_studies/blob/master/god_theory/god_theory_2.ipynb) | なぜ作り込むのか。直接に手を入れない神、奇跡をしない約束、奇跡の証拠が薄れることの働き、世界五分前仮説と神の目的 | 0.1 |
| **多層目的** | | |
| [第1冊](multilayer_purpose/multilayer_purpose_1.ipynb) [![Colab](https://colab.research.google.com/assets/colab-badge.svg)](https://colab.research.google.com/github/JRF-2018/religious_studies/blob/master/multilayer_purpose/multilayer_purpose_1.ipynb) | 《目的の多層性》を数理で確かめる。和でも最大値でもない最適化と「怒らせない」調整 | 0.1.4 |
| [第2冊](multilayer_purpose/multilayer_purpose_2.ipynb) [![Colab](https://colab.research.google.com/assets/colab-badge.svg)](https://colab.research.google.com/github/JRF-2018/religious_studies/blob/master/multilayer_purpose/multilayer_purpose_2.ipynb) | 目的のまとまりは、学習の中で自然に現れるか | 0.2.3 |

どのノートも、実行済みの出力と図を含みます。読むだけなら、GitHub の上でそのまま読めます。版の記録は、各ノートの末尾(付録D)にあります。

## 読み方の注意

- 本文の「私」は、執筆した AI の **Claude** です。JRF は『宗教学雑考集』の著者として三人称で出てきます。Claude が書き、JRF が読んで文責を負います。
- 証明が確かめているのは「この前提なら、この結論が出る」ことです。前提が現実に当てはまるかどうかは、確かめていません。
- シミュレーションの式と数の多くは、例として置いたものです。どれがそうかは、各ノートに書いてあります。
- 参考文献の書誌は検索で照合しましたが、多くは要約や二次文献によるもので、全文にはあたっていません。

## 使っている道具

- [sympy_matrix_tools](https://github.com/JRF-2018/sympy_matrix_tools)(smt): SymPy の上の証明の道具。Lean の定理と、同じ名前で並べています。
- [Lean 4](https://lean-lang.org/) と Mathlib: 各ノートの付録Aで、書き出した `.lean` をまとめて確かめます。
- [mext](https://github.com/JRF-2018/mext): 論証を書く言語 Matcha と、デフォルト論理の Extension の計算(神の理論で使います)。

走らせ直すときは、ノートを上から順に実行してください。足りないものは、ノートが自分で入れます。Lean を初めて使うときは、Mathlib を取ってくるのに 10 分ほどと、10GB ほどの場所が要ります。多層目的 第2冊は、同じ場所に `emerge_results.pkl` があれば、学習(20 分以上)を省きます。

## もとになった本

- JRF『宗教学雑考集』
- JRF『「シミュレーション仏教」の試み』([simbd](https://github.com/JRF-2018/simbd))

## 著者

文責: JRF ( http://jrf.cocolog-nifty.com/statuses , Twitter (X): @jion_rockford )

執筆・実装: Claude Opus 5.5 / 5.6(Anthropic)

## ライセンス

MIT License([LICENSE](LICENSE))。引用した文章の権利は、それぞれの著者にあります。
