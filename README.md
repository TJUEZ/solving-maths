<img src="assets/icon.svg" width="64" height="64" alt="">

# math

跟踪公开的数学难题,在合适时尝试解答,并用 Lean 4 做形式化证明。不以领奖为目的。

## 已完成

| 问题 | 文件 | 性质 |
|---|---|---|
| Erdős #834 (i):横截意义下的 3-临界 3-一致超图,最小度不可能 ≥7 | [Erdos834i.lean](erdos834/Erdos834i.lean) | 独立复证,**非首个** |
| Erdős #834 (ii):染色意义下,这样的超图存在 | [Erdos834ii.lean](erdos834/Erdos834ii.lean) | 独立复证,**非首个** |

| OEIS A001146 Hasler 猜想(**未解决**):部分结果 | [A1146Partial.lean](oeis1146/A1146Partial.lean) | 未解决;证明了解必为偶数、4∣k 或 5∣k,把猜想等价化为"解都是 2 的幂",并计算验证到 10¹⁰。详见 [notes](oeis1146/notes.md) |

#834 的数学结果属于 R. Li(arXiv:2512.24850)。更早的 Lean 证明见 plby/lean-proofs(两部分)和
formal-conjectures PR #8130(第 ii 部分)。两个文件都由 AI(Claude)编写、Lean 内核检查,
不含 `sorry`,只依赖 `propext`、`Classical.choice`、`Quot.sound`。
(i) 中自带一个 Bollobás 集合对不等式的归纳证明,可单独复用。

## 目录

- `erdos834/`:证明;`gen.py` 生成第 (ii) 部分的文件
- `oeis1146/`:未解决题的尝试:部分证明、搜索脚本、思路笔记
- `monitor/`:`python monitor/monitor.py` 同步题目状态并查重。`candidates.md` 是待做候选,`log.md` 是变化记录
- `research/bounty-sites.md`:悬赏网站调研

## 编译

Lean 4.33.1,formal-conjectures@9097e2f。在服务器 186 上:

```
cd /data/workspace/wzx/math/pkgs/formal_conjectures && . ../../env.sh
lake env lean ../../work/Erdos834i.lean    # 约 10 秒
lake env lean ../../work/Erdos834ii.lean   # 约 3 分钟
```

## 规则

- 动手前先查重:candidates.md、plby/lean-proofs、formal-conjectures 的 issue/PR、网络搜索。
- 只有编译通过、无 `sorry`、公理检查干净,才算完成。
- 对外提交、付费、公开推送,都先征得仓库主人同意。
