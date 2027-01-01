# Fly.io Hack-mas 硬赶方案与 Suran 本人清单

截止 **2027-01-02 03:00 EST**，目标 **01:00 EST 前提交完**（留 2 小时余量）。
本地骨架已完成并自测通过（见文末），剩下全是需要 Suran 本人账号/授权的步骤。

## 最小可提交方案

- **Agent**：Museum Night Patrol — Daily Case Agent（《博物馆夜巡》每日一案侦探 agent）。
  每天按日期确定性生成一桩原创 5×5 博物馆推理案（5 名访客一人一排一列、展柜格不可站、
  证人证词全真），求解器验证唯一解；demo 页手机优先点按放置，agent 给提示、判题
  （只报对了几人、不报是谁）、记连胜。
- **Connector（真用）**：GitHub Sprites connector。破案后 agent 经 connector 网关
  （Sprites 2：`http://sprite.internal/v1/gateway/github/<connection_id>`，无 Authorization 头、
  网关凭 Sprite 身份转发、token 不进 Sprite）用 GitHub Contents API 把成绩写进公开仓库
  `results/<日期>.json`。未配置时如实降级 local-only，页面和 `/api/status` 都明示，不伪造。
  选 GitHub 而非 Tavily：公开仓库本来就要用 GitHub，不新增第三方账号。
- **公开仓库放什么**：`agent.py`（生成器+求解器+判题+demo 页）、`test_agent.py`、
  `README.md`、`sprite-setup.sh`、`run.sh`、`.gitignore`，以及 agent 之后写入的 `results/`。
  **不放**：题库（根本没有预置题库，案件现生成）、未发布美术（demo 纯 CSS、无新图）、
  任何密钥、`CASE_SALT`（只设在 Sprite 上，防用公开代码预计算答案）、连胜状态（`data/` 已 gitignore）。
- **Demo 怎么呈现**：Sprite 的 `http` service（8080）设为 public 后的 URL 即公开 demo 链接；
  打开就是今日案，可直接玩；页面底部 agent log 显示生成/提示/破案/同步记录，评委能看到 agent 在干活。

## 倒排时间表（EST，2027-01-01）

| 时间 | 事项 | 谁 |
|---|---|---|
| 11:00–12:00 | 注册 Fly.io + 绑卡决策 + 建 org/Sprite（名字建议 `museum-agent`） | Suran 本人 |
| 12:00–13:00 | 建公开 GitHub 仓库 `museum-night-agent`（空仓），Rio 推代码 | Suran 建仓，Rio 推送 |
| 13:00–15:00 | 代码进 Sprite、注册 http service、设 public、手机打开 demo 实测 | Rio 操作，Suran 手机确认 |
| 15:00–16:00 | GitHub connector OAuth + Name Prefix `museum-`，设环境变量，破一案验证 `results/` 真写入仓库 | Suran 授权，Rio 验证 |
| 16:00–18:00 | 缓冲修坑、README 补 demo 链接与截图 | Rio |
| 18:00–19:00 | 发社交帖（tag @flydotio）+ 填 Google Form 提交 | Suran 本人 |
| 23:00 | 硬检查点：demo 公开可开 + connector 真写入已验证，否则降级决策 | 双方 |
| 次日 01:00 | 最迟提交完成（截止 03:00，留 2 小时余量） | Suran |

## Suran 本人步骤清单（Rio 不能代做）

1. **注册 Fly.io**（约 10 分钟）：https://fly.io 注册，建议用 GitHub 登录（与公开仓库同账号省事），
   建 organization（新 org 默认 Sprites 2）。活动页：https://fly.io/hackmas/
2. **绑卡决策**（约 5 分钟，风险明说）：**不绑卡只有 $1 welcome credit**，大概率只够极小试用；
   **绑卡后 Free plan 每月 $5 用量才开始，$5 用完自动转 Developer 付费计划，没有硬性消费上限承诺**。
   建议：先不绑卡试建 Sprite 跑 demo，额度不够再决定绑不绑；绑了的话赛后记得删 Sprite/关停并盯账单。
3. **建 Sprite**（约 5 分钟）：dashboard 里建 Sprite，名字 `museum-agent`（connector 授权要用 `museum-` 前缀）。
4. **建公开 GitHub 仓库**（约 3 分钟）：github.com 新建 public 仓库 `museum-night-agent`，
   **不要勾** Add README/.gitignore（空仓，Rio 直接推）。建好把仓库地址发 Rio。
5. **GitHub connector OAuth 授权**（约 5 分钟）：Fly dashboard → 你的 organization → **Connectors** →
   **Add connection** → 选 **GitHub** → 跳转 GitHub 同意页点 Authorize → 回 connector 详情页，
   **Name Prefix 填 `museum-`** 并保存 → 把详情页显示的 gateway URL 发给 Rio（或 Rio 在 Sprite 内
   用 `sprite-env connectors find github` 查）。
6. **批准 demo 公开**（1 分钟）：Sprite 的 http service URL 默认私有，设 public 前 Rio 会先报你确认。
7. **发社交帖**（约 5 分钟）：X / Bluesky / LinkedIn / Reddit 任一，**必须 tag @flydotio**，附 demo 链接。
   草稿（可直接用，链接替换）：
   > 🏛️ For @flydotio Hack-mas I built Museum Night Patrol: a personal agent living on a Sprite
   > that generates one solver-verified museum deduction case a day, gives hints, judges your
   > placement, tracks your streak — and commits your result to GitHub through a Sprites
   > connector (no token on the Sprite). Play today's case: <demo链接>
8. **填表投稿**（约 5 分钟）：https://docs.google.com/forms/d/e/1FAIpQLSfyfa0GMCBakU0rt54H54aFKYaVroS7R0yL96fNtbItREuRxg/viewform
   姓名、邮箱、agent 名 `Museum Night Patrol - Daily Case Agent`、一两句说明（用上面帖子文案改）、
   connector 填 `GitHub`、公开仓库链接、公开 demo 链接、社交帖链接。

## 风险与兜底

- **不绑卡额度不够**：先用 $1 试；Sprite 空闲会休眠、请求唤醒，demo 流量小，撑到评审（1 月 4–7 日公布）
  的用量应该很低，但不保证。不够就绑卡（风险见上）或接受 demo 可能下线。
- **connector 授权卡住**：先查 Name Prefix 是否与 Sprite 名匹配（`museum-` 对 `museum-agent`）、
  connector 详情页 Authorized Sprites 列表里有没有它；网关 403 多半是没授权到这个 Sprite。
- **旧项目资格**：参赛 agent 是 Hack-mas 期间新建的（生成器/判题/connector 全新写），
  只是借《博物馆夜巡》的题材与氛围，不含旧游戏代码与题库，README 已写明期间建成。
- **service 注册命令**：`sprite-setup.sh` 里的 `sprite-env service register` 旗标须在 Sprite 内
  先 `--help` 核对再跑（官方文档：https://docs.fly.io/sprites/quickstart），不盲猜。

## 本地已完成（Rio，2027-01-01）

- `agent.py`：标准库单文件，生成/求解/提示/判题/连胜/GitHub 网关同步/demo 页齐全。
- `test_agent.py`：**33/33 通过**（确定性、唯一解、判题、提示不重复、HTTP 端点、
  网关同步 create/update-sha 两条路径对本地 mock 验证、无 Authorization 头、local-only 降级）。
  注意：mock 只证明代码路径，**不是**真 GitHub 写入；真写入要等第 5 步授权后在 Sprite 上验。
- 本地起服务 curl 自测：`/healthz`、`/api/today`（今日案 6 条线索）、`/api/hint`、`/api/status` 均正常。
- demo 页 HTML 结构与 JS 语法检查通过；**截图未做**：本机无可用无头浏览器
  （Chrome 被策略拦截、无 Firefox/Playwright），390 宽视觉待 Suran 手机打开或部署后确认。
