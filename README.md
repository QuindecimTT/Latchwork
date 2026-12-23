# Latchwork

*Formerly called Signal Foundry. Your saved boards, settings and saves carry over when you update.*

A sandbox node editor with a sci-fi look. Wire logic gates, clocks, sequencers, switches, variables, math, colours and UI nodes together into working machines, up to a small computer of your own.

## Download and play (Windows)

1. Open the [Releases](../../releases) page.
2. Download `Latchwork-Setup.exe` from the newest release and run it. It installs Latchwork with Start menu and desktop shortcuts, and it can be pinned to the taskbar. (`Latchwork.exe` is a portable copy that runs without installing, but it can't be pinned, because it unpacks itself to a temporary folder each time.)
3. Run it. It is a portable app, so nothing gets installed. Windows SmartScreen may warn because the file is not code-signed: choose **More info → Run anyway**.

Your board saves automatically. Press **Esc** (or **☰ Menu**) for the pause menu: save the project under a name, open the save folder (`Documents\Latchwork`), check for updates, or quit. Saved `.sfproj` files can be sent to a friend, who drops them in the same folder and loads them from **Projects**.

## Updates

The game checks this repository for a newer release when it starts. Most updates install inside the game: **Esc → Check for updates → Update now** downloads the new game files, checks them, and reloads, so nobody needs a new .exe. Only releases that change the desktop app itself ask for a new .exe.

## Play in a browser

Open `index.html` in any modern browser. It needs `app.js` next to it.

## Build it yourself

```
npm ci
npm start        # run the desktop app
npm run dist     # build dist/Latchwork-Setup.exe and dist/Latchwork.exe
```

## Making a new release

On GitHub, open **Releases → Draft a new release**, type a new tag such as `v2.1.0`, and press **Publish release**. The **Build Windows game** workflow then builds `Latchwork.exe` and attaches it to that release within a few minutes.

Every push to `main` also builds the .exe. You can download it from the **Actions** tab: open the latest run and grab the `Latchwork-exe` artifact.
