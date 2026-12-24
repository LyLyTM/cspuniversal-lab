# cspuniversal-lab

Thuật toán phổ quát cho CSP ở quy mô liệt kê trọn: census **mọi** quan hệ nhị
nguyên trên miền 2 và 3 phần tử theo đa hình (majority / minority / Maltsev /
semilattice), rồi đối chiếu arc-consistency (AC), singleton AC — tức
Singl(AC) — path-consistency (PC) và Singl(PC) với oracle brute-force trên
census instance trọn vẹn, cộng census hệ affine đối chiếu khử Gauss. Mọi số
đo exact (số nguyên / `Fraction`), chỉ thư viện chuẩn Python.

Cảm hứng từ abstract của *Universal algorithms for the Constraint
Satisfaction Problem* (Dmitriy Zhuk, arXiv:2612.39321, nộp 23/12/2026):
Singl(AC + AIP^k) giải mọi CSP tractable trên miền tối đa 2k+1 phần tử,
Singl(AIP^k) giải CSP Maltsev, Singl(AC + AIP-Z2) giải CSP conservative
tractable — khẳng định của tác giả, lab này **chỉ đọc abstract**, không tái
lập chứng minh hay thuật toán AIP. Với k=1, miền tối đa 3 phần tử, đúng quy
mô census trọn ở đây. Phía "affine" trong lab là proxy tự định nghĩa: hệ
phương trình tuyến tính trên Z_p giải bằng khử Gauss exact, không phải AIP.

## Mô hình

- Quan hệ nhị nguyên trên miền {0..d−1} là bitmask trên d² cặp. Instance:
  n biến, miền từng biến là bitmask, ràng buộc từng cặp là một quan hệ
  (cặp không ràng buộc = quan hệ đầy đủ).
- Thuật toán: AC; SAC = Singl(AC) (thử gán từng giá trị, AC wipeout thì loại
  giá trị, lặp tới điểm cố định); PC = (1,2)+(2,3)-consistency; SPC =
  Singl(PC). Verdict: `unsat` khi wipeout, `sat` khi mọi miền singleton,
  còn lại `undecided` — nên thước đo chính là **phát hiện unsat** và độ tỉa
  miền, vì instance sat hiếm khi bị ép về singleton.
- Đa hình của quan hệ tìm bằng backtracking trên các đầu vào tự do của phép
  toán (6 biến miền 3 cho majority/minority/Maltsev), kiểm chứng chéo bằng
  liệt kê mọi phép toán và bằng bitset song song trên không gian quan hệ.
- Hệ affine: phương trình hệ số 0/1, support ≥ 2 trên Z2/Z3, AC/SAC tổng
  quát (ràng buộc arity bất kỳ) đối chiếu khử Gauss và brute-force.

## Phát hiện chính (benchmark 7 bảng, ~81 giây)

- **Một quan hệ nhị nguyên gần như luôn có đa hình.** Miền 3: 452/512 quan
  hệ có majority, 458 có semilattice, 116 có minority; chỉ 30/512 không có
  đa hình nào trong ba loại, và chúng tập trung ở |R| ∈ {4,5,6,7}
  (6/12/6/6 quan hệ). Miền 2: cả 16/16 quan hệ có majority. Hai trùng khớp
  tập hợp exact ở cả hai miền: tập minority **bằng** tập Maltsev, tập
  majority **bằng** tập conservative-majority, và minority là tập con của
  majority — với quan hệ nhị nguyên miền ≤ 3, ba phân biệt này sụp đổ.
  Quan hệ `!=` miền 3 (tô màu đồ thị) nằm trong 30 quan hệ không đa hình;
  `<=` có majority+semilattice; `diff1`/`sum0` có cả ba.
- **SAC quyết mọi unsat của lớp majority, trượt đúng một instance ở lớp
  không đa hình.** Census d=3, n=4, một quan hệ cho mọi cạnh, mọi đồ thị
  (512×64 = 32.768 instance): lớp majority 1.203 unsat, AC trượt 486,
  SAC và PC trượt **0**; lớp semilattice-only (30 quan hệ) có 0 unsat vì
  cả 30 đều có cặp phản xạ (a,a) nên gán hằng luôn thỏa; lớp không đa hình
  31 unsat, SAC/PC trượt đúng **1** — và instance đó là K4 với quan hệ
  `!=`. Census d=2, n=3, quan hệ trộn mọi cạnh (4.096 instance): AC trượt
  4/1.699 unsat, SAC/PC/SPC trượt 0.
- **SAC và PC trùng verdict từng instance** trong census d=2 (4.096/4.096)
  và trùng số quyết định ở mọi bảng census nhị nguyên đã chạy, dù cơ chế
  khác nhau (thử singleton so với mở rộng cặp tới biến thứ ba). Nhưng cả
  hai cùng mù trước `!=` miền 3: n=5 mọi đồ thị, 66 unsat, AC/SAC/PC
  quyết 0, trong khi Singl(PC) quyết cả 66. Thang phản ví dụ: K3/C5 `!=`
  miền 2 SAC quyết; K4/K5 và bánh xe W5 `!=` miền 3 chỉ Singl(PC) quyết —
  PC thuần không thấy K4 vì một cặp mở rộng tới từng biến thứ ba riêng lẻ
  được, chỉ không mở rộng tới cả hai cùng lúc.
- **Phía affine là nơi AC/SAC gãy hẳn.** Census hệ affine: Z3 n=4 m=3
  (5.456 hệ, 1.055 unsat) AC quyết 0, SAC trượt 401 unsat; Z2 n=5 m=3
  (22.100 hệ) SAC trượt 1.060/1.660 unsat; Z3 n=4 m=4 (40.920 hệ) SAC
  trượt 2.445/17.754 unsat. Khử Gauss quyết toàn bộ. Đây là hình ảnh thu
  nhỏ của lý do thuật toán phổ quát cần cả hai phía: singleton-AC mạnh ở
  phía majority/arc-consistency, mù ở phía affine; hệ tuyến tính thì ngược
  lại. Ngược lại, quan hệ nhị nguyên affine `diff1` (b−a=1 mod 3) trên đồ
  thị lại được SAC/PC quyết mọi unsat tới n=12 trong bảng thang quy mô,
  vì mỗi ràng buộc là một song ánh nên singleton lan truyền xác định —
  độ khó affine cần ràng buộc arity ≥ 3 mới lộ.
- **Thang quy mô xác nhận phân cực theo lớp.** Đồ thị ngẫu nhiên seed cố
  định, n=4..12, mật độ 1/4 và 1/2: `!=` miền 3 AC/SAC/PC quyết 0 unsat ở
  mọi quy mô (195/200 unsat ở n=12 mật độ 1/2 vẫn undecided hết); `<=`
  không bao giờ unsat (phản xạ) và không thuật toán nào ép được về
  singleton; `diff1` SAC/PC quyết mọi unsat ở mọi quy mô, AC quyết 0.
- **Soundness tuyệt đối trong mọi census:** verdict sai 0, giá trị thuộc
  nghiệm nào đó bị tỉa 0, ở mọi thuật toán và mọi bảng. Cái giá của tỉa
  yếu nằm ở giá trị thừa còn lại: census d=2, AC để thừa 5.270 giá trị,
  SAC 5.086, PC 5.794 (PC tỉa cặp nhưng miền trả về chỉ là phần (1,2)).

## Chạy

```bash
python3 -m unittest discover -s tests   # 12 test
python3 -m benchmarks.bench             # 7 bảng census, ~81 giây
```

## Giới hạn

Chỉ đọc abstract của Zhuk; AIP, label cover và cohomological consistency
không được cài đặt — phía affine là proxy khử Gauss trên hệ tự định nghĩa.
Census trọn ở miền ≤ 3, n ≤ 5 cho instance nhị nguyên (bảng thang quy mô
n ≤ 12 là mẫu seed cố định, oracle backtracking). Kết quả "SAC quyết mọi
unsat lớp majority" là quan sát census n=4, không phải định lý. Hướng tiếp:
đọc toàn văn đối chiếu định nghĩa AIP^1, census quan hệ ba biến miền 2
(256 quan hệ) và miền 3 chọn lọc, (k,l)-consistency k=3, conservative CSP
với mọi quan hệ một biến, chi phí singleton theo độ rộng cây.

## English summary

Exact small-domain CSP census inspired by Zhuk's universal algorithms
(arXiv:2612.39321, abstract only). All 512 binary relations on a 3-element
domain are classified by majority/minority/Maltsev/semilattice
polymorphisms (only 30 have none; minority = Maltsev and majority =
conservative-majority as sets). Arc-consistency, singleton AC, path
consistency and singleton PC are compared against brute-force oracles on
complete instance censuses: SAC/PC decide every unsatisfiable instance in
the majority class and miss exactly one (K4 with `!=`) in the
no-polymorphism class, while affine systems over Z2/Z3 defeat AC entirely
and SAC often, with Gaussian elimination deciding all — a miniature of why
the universal algorithm needs both sides. Standard library only.
