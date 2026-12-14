# Signal Foundry

A sandbox node editor with a sci-fi look. Wire logic gates, clocks, sequencers, switches, variables, math, colours and UI nodes together into working machines, up to a small computer of your own.

## Download and play (Windows)

1. Open the [Releases](../../releases) page.
2. Download `SignalFoundry.exe` from the newest release.
3. Run it. It is a portable app, so nothing gets installed. Windows SmartScreen may warn because the file is not code-signed: choose **More info → Run anyway**.

Your boards save automatically on that computer. Use **Projects → Export / Import** to share a machine with a friend.

## Play in a browser

Open `index.html` in any modern browser. It needs `app.js` next to it.

## Build it yourself

```
npm ci
npm start        # run the desktop app
npm run dist     # build dist/SignalFoundry.exe
```

## Making a new release

On GitHub, open **Releases → Draft a new release**, type a new tag such as `v2.1.0`, and press **Publish release**. The **Build Windows game** workflow then builds `SignalFoundry.exe` and attaches it to that release within a few minutes.

Every push to `main` also builds the .exe. You can download it from the **Actions** tab: open the latest run and grab the `SignalFoundry-exe` artifact.
